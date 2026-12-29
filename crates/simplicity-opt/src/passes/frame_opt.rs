//! Pass 4B: Frame Layout Optimization (`frame_opt`).
//!
//! Three strictly cost-gated, effect-safe product-frame transformations:
//! 1. **Passthrough Output Elimination:** Detects fields returned verbatim from input in
//!    sequential `Comp(Pair(side, Comp(arg1, f1)), f2)` frames (such as `midstate: u256`
//!    or `pub_key` threaded through `array_fold` / `fold`), narrows `f1`'s output via
//!    `env_narrow::project_output` (preserving 100% of effects), and pulls the passthrough
//!    field directly from outer input `X`.
//! 2. **CSE Duplicate Leaf Deduplication:** At `Comp(l, r)` where `l` is a product tree
//!    containing two identical pure droppable leaves (`bit_width >= 16`), removes the
//!    duplicate slot from `l` and remaps all selector reads in `r` to the surviving copy.
//! 3. **Huffman Product-Tree Rebalancing:** At `Comp(l, r)` where `l` packs `4..=16` leaves
//!    and `r` accesses them strictly via `Take`/`Drop` paths, builds the optimal Huffman
//!    binary tree minimizing weighted `Take`/`Drop` depth (`sum_i w_i * depth_i`).

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};
use std::sync::Arc;

use simplicity::types::Final as FinalType;

use crate::ir::{DagIr, NodeId, Op};
use crate::passes::env_narrow::{project_output, Demand};
use crate::passes::{ir_cost as cost_of, ty_eq};

/// Sequence of `Take` (`false`) / `Drop` (`true`) steps from a root product value to a field.
type SelPath = Vec<bool>;

fn emit_sel(ir: &mut DagIr, src: &Arc<FinalType>, path: &[bool]) -> Option<NodeId> {
    if path.is_empty() {
        return Some(ir.iden(src.clone()));
    }
    let (lt, rt) = src.as_product()?;
    if !path[0] {
        let inner = emit_sel(ir, lt, &path[1..])?;
        Some(ir.take(inner, rt.clone()))
    } else {
        let inner = emit_sel(ir, rt, &path[1..])?;
        Some(ir.drop_(lt.clone(), inner))
    }
}

/// Extract a pure selector path if `id` is strictly `Iden` wrapped in `Take`/`Drop`.
fn as_sel_path(ir: &DagIr, mut id: NodeId) -> Option<SelPath> {
    let mut path = Vec::new();
    loop {
        match ir.get(id).op {
            Op::Iden => return Some(path),
            Op::Take(c) => {
                path.push(false);
                id = c;
            }
            Op::Drop(c) => {
                path.push(true);
                id = c;
            }
            _ => return None,
        }
    }
}

/// Tree mapping output product slots of `f : A -> B` to exact input selector paths in `A`.
#[derive(Clone, Debug, PartialEq, Eq)]
enum PassthroughTree {
    None,
    Pass(SelPath),
    Prod(Box<PassthroughTree>, Box<PassthroughTree>),
}

impl PassthroughTree {
    fn has_any(&self) -> bool {
        match self {
            Self::None => false,
            Self::Pass(_) => true,
            Self::Prod(l, r) => l.has_any() || r.has_any(),
        }
    }

    fn prepend(&self, step: bool) -> Self {
        match self {
            Self::None => Self::None,
            Self::Pass(p) => {
                let mut np = Vec::with_capacity(p.len() + 1);
                np.push(step);
                np.extend_from_slice(p);
                Self::Pass(np)
            }
            Self::Prod(l, r) => Self::Prod(Box::new(l.prepend(step)), Box::new(r.prepend(step))),
        }
    }

    fn meet(a: &Self, b: &Self) -> Self {
        match (a, b) {
            (Self::Pass(p1), Self::Pass(p2)) if p1 == p2 => Self::Pass(p1.clone()),
            (Self::Prod(l1, r1), Self::Prod(l2, r2)) => {
                let ml = Self::meet(l1, l2);
                let mr = Self::meet(r1, r2);
                if !ml.has_any() && !mr.has_any() {
                    Self::None
                } else {
                    Self::Prod(Box::new(ml), Box::new(mr))
                }
            }
            _ => Self::None,
        }
    }

    fn select(&self, path: &[bool]) -> Self {
        if path.is_empty() {
            return self.clone();
        }
        match self {
            Self::None => Self::None,
            Self::Pass(p) => {
                let mut np = p.clone();
                np.extend_from_slice(path);
                Self::Pass(np)
            }
            Self::Prod(l, r) => {
                if !path[0] {
                    l.select(&path[1..])
                } else {
                    r.select(&path[1..])
                }
            }
        }
    }

    fn compose(&self, l_tree: &Self) -> Self {
        match self {
            Self::None => Self::None,
            Self::Pass(p) => l_tree.select(p),
            Self::Prod(a, b) => {
                let ma = a.compose(l_tree);
                let mb = b.compose(l_tree);
                if !ma.has_any() && !mb.has_any() {
                    Self::None
                } else {
                    Self::Prod(Box::new(ma), Box::new(mb))
                }
            }
        }
    }

    /// Filter to `Drop`-prefixed paths only (safe to intersect across `Case` arms).
    fn only_drop_prefixed(&self) -> Self {
        match self {
            Self::None => Self::None,
            Self::Pass(p) if p.first() == Some(&true) => Self::Pass(p.clone()),
            Self::Pass(_) => Self::None,
            Self::Prod(l, r) => {
                let ml = l.only_drop_prefixed();
                let mr = r.only_drop_prefixed();
                if !ml.has_any() && !mr.has_any() {
                    Self::None
                } else {
                    Self::Prod(Box::new(ml), Box::new(mr))
                }
            }
        }
    }
}

fn compute_passthrough(ir: &DagIr, root: NodeId) -> HashMap<NodeId, PassthroughTree> {
    let order = ir.post_order(root);
    let mut map: HashMap<NodeId, PassthroughTree> = HashMap::with_capacity(order.len());
    for id in order {
        let pt = match ir.get(id).op {
            Op::Iden => PassthroughTree::Pass(Vec::new()),
            Op::Take(c) => map.get(&c).unwrap_or(&PassthroughTree::None).prepend(false),
            Op::Drop(c) => map.get(&c).unwrap_or(&PassthroughTree::None).prepend(true),
            Op::Pair(l, r) => {
                let pl = map.get(&l).cloned().unwrap_or(PassthroughTree::None);
                let pr = map.get(&r).cloned().unwrap_or(PassthroughTree::None);
                if !pl.has_any() && !pr.has_any() {
                    PassthroughTree::None
                } else {
                    PassthroughTree::Prod(Box::new(pl), Box::new(pr))
                }
            }
            Op::Comp(l, r) => {
                let pl = map.get(&l).unwrap_or(&PassthroughTree::None);
                let pr = map.get(&r).unwrap_or(&PassthroughTree::None);
                pr.compose(pl)
            }
            Op::Case(l, r) => {
                let pl = map.get(&l).unwrap_or(&PassthroughTree::None).only_drop_prefixed();
                let pr = map.get(&r).unwrap_or(&PassthroughTree::None).only_drop_prefixed();
                PassthroughTree::meet(&pl, &pr)
            }
            Op::AssertL(l, _) => map.get(&l).unwrap_or(&PassthroughTree::None).only_drop_prefixed(),
            Op::AssertR(_, r) => map.get(&r).unwrap_or(&PassthroughTree::None).only_drop_prefixed(),
            _ => PassthroughTree::None,
        };
        map.insert(id, pt);
    }
    map
}

/// Build a demand keeping only NON-passthrough slots of `f1`, and record `(orig_path, outer_sel)`.
/// Uses the composed passthrough tree `eff_pt = pt.compose(&arg1_pt)` so multi-field `Prod`
/// passthroughs packed by `arg1` are preserved and decoupled cleanly.
fn build_slim_demand_pt(
    ty: &Arc<FinalType>,
    eff_pt: &PassthroughTree,
    cur_path: &mut SelPath,
    dropped: &mut Vec<(SelPath, SelPath)>,
) -> Demand {
    match eff_pt {
        PassthroughTree::Pass(outer_sel) if ty.bit_width() >= 32 => {
            dropped.push((cur_path.clone(), outer_sel.clone()));
            Demand::None
        }
        PassthroughTree::Prod(pl, pr) => {
            if let Some((lt, rt)) = ty.as_product() {
                cur_path.push(false);
                let dl = build_slim_demand_pt(lt, pl, cur_path, dropped);
                cur_path.pop();
                cur_path.push(true);
                let dr = build_slim_demand_pt(rt, pr, cur_path, dropped);
                cur_path.pop();
                Demand::prod(dl, dr)
            } else {
                Demand::All
            }
        }
        _ => Demand::All,
    }
}

/// Count how many non-unit `All` slots exist in `demand`.
fn count_kept_slots(demand: &Demand, ty: &FinalType) -> usize {
    match demand {
        Demand::All => if ty.is_unit() { 0 } else { 1 },
        Demand::None => 0,
        Demand::Prod(l, r) => match ty.as_product() {
            Some((lt, rt)) => count_kept_slots(l, lt) + count_kept_slots(r, rt),
            None => 0,
        },
    }
}

/// Case 1 (0 or 1 non-passthrough slot): emit `f1_rebuilt` directly over `outer_src`,
/// placing `slim_call` in the single kept slot and reconstructing each passthrough slot
/// (including composed `Prod` trees) directly from `outer_src`.
fn emit_direct_over_outer(
    ir: &mut DagIr,
    ty: &Arc<FinalType>,
    demand: &Demand,
    eff_pt: &PassthroughTree,
    slim_call: NodeId,
    outer_src: &Arc<FinalType>,
) -> Option<NodeId> {
    match demand {
        Demand::All => {
            if ty.is_unit() {
                Some(ir.unit(outer_src.clone()))
            } else {
                Some(slim_call)
            }
        }
        Demand::None => match eff_pt {
            PassthroughTree::Pass(outer_sel) => emit_sel(ir, outer_src, outer_sel),
            PassthroughTree::Prod(ptl, ptr) => {
                let (lt, rt) = ty.as_product()?;
                let ln = emit_direct_over_outer(ir, lt, &Demand::None, ptl, slim_call, outer_src)?;
                let rn = emit_direct_over_outer(ir, rt, &Demand::None, ptr, slim_call, outer_src)?;
                Some(ir.pair(ln, rn))
            }
            _ if ty.is_unit() => Some(ir.unit(outer_src.clone())),
            _ => None,
        },
        Demand::Prod(dl, dr) => {
            let (lt, rt) = ty.as_product()?;
            let (ptl, ptr) = match eff_pt {
                PassthroughTree::Prod(a, b) => (a.as_ref().clone(), b.as_ref().clone()),
                PassthroughTree::Pass(outer_sel) => {
                    let mut lp = outer_sel.clone();
                    lp.push(false);
                    let mut rp = outer_sel.clone();
                    rp.push(true);
                    (PassthroughTree::Pass(lp), PassthroughTree::Pass(rp))
                }
                _ => return None,
            };
            let ln = emit_direct_over_outer(ir, lt, dl, &ptl, slim_call, outer_src)?;
            let rn = emit_direct_over_outer(ir, rt, dr, &ptr, slim_call, outer_src)?;
            Some(ir.pair(ln, rn))
        }
    }
}

/// Case 2 (multiple non-passthrough slots): reconstruct `ty` from `(slim_val, dropped_pack)`
struct ReconstructCtx<'a> {
    slim_src: &'a Arc<FinalType>,
    dropped_src: &'a Arc<FinalType>,
    drop_idx: usize,
    drop_count: usize,
}

/// where `dropped_pack` holds ONLY the dropped passthrough fields (NOT the entire `outer_src`!).
fn emit_reconstruct_compact(
    ir: &mut DagIr,
    ty: &Arc<FinalType>,
    demand: &Demand,
    slim_path: &[bool],
    ctx: &mut ReconstructCtx<'_>,
) -> Option<NodeId> {
    match demand {
        Demand::All => {
            if ty.is_unit() {
                Some(ir.unit(FinalType::product(ctx.slim_src.clone(), ctx.dropped_src.clone())))
            } else {
                let sel = emit_sel(ir, ctx.slim_src, slim_path)?;
                Some(ir.take(sel, ctx.dropped_src.clone()))
            }
        }
        Demand::None => {
            if ty.is_unit() {
                Some(ir.unit(FinalType::product(ctx.slim_src.clone(), ctx.dropped_src.clone())))
            } else {
                let idx = ctx.drop_idx;
                ctx.drop_idx += 1;
                // Right-associated tuple of `drop_count` fields: element `i` is `i` Drops + (1 Take if i < drop_count - 1).
                let mut dpath = vec![true; idx];
                if idx + 1 < ctx.drop_count {
                    dpath.push(false);
                }
                let sel = emit_sel(ir, ctx.dropped_src, &dpath)?;
                Some(ir.drop_(ctx.slim_src.clone(), sel))
            }
        }
        Demand::Prod(dl, dr) => {
            let (lt, rt) = ty.as_product()?;
            let lc_none = matches!(**dl, Demand::None) || lt.is_unit();
            let rc_none = matches!(**dr, Demand::None) || rt.is_unit();
            let (lp, rp) = if !lc_none && !rc_none {
                let mut lpath = slim_path.to_vec();
                lpath.push(false);
                let mut rpath = slim_path.to_vec();
                rpath.push(true);
                (lpath, rpath)
            } else {
                (slim_path.to_vec(), slim_path.to_vec())
            };
            let ln = emit_reconstruct_compact(ir, lt, dl, &lp, ctx)?;
            let rn = emit_reconstruct_compact(ir, rt, dr, &rp, ctx)?;
            Some(ir.pair(ln, rn))
        }
    }
}

/// O(1) composition of a pure selector (`Iden`/`Take`/`Drop`) with `r`, hoisting
/// `Take`/`Drop` outward to eliminate `Comp(sel, r)` and wide `Iden` frames.
fn comp_with_sel(ir: &mut DagIr, sel: NodeId, r: NodeId) -> NodeId {
    match ir.get(sel).op {
        Op::Iden => r,
        Op::Take(c) => {
            let (_, rt) = ir.get(sel).src.as_product().unwrap();
            let rt = rt.clone();
            let inner = comp_with_sel(ir, c, r);
            ir.take(inner, rt)
        }
        Op::Drop(c) => {
            let (lt, _) = ir.get(sel).src.as_product().unwrap();
            let lt = lt.clone();
            let inner = comp_with_sel(ir, c, r);
            ir.drop_(lt, inner)
        }
        _ => ir.comp(sel, r),
    }
}

/// Wrap a zero-bit `Unit` guard `guard_u : A -> 1` in parallel with `body : A -> C`.
/// Mirrors `Rules.passthrough_unit_guard_sound` and `passthrough_unit_guard_unit_sound`.
fn wrap_unit_guard(ir: &mut DagIr, guard_u: NodeId, body: NodeId) -> NodeId {
    let p = ir.pair(guard_u, body);
    if ir.get(body).tgt.is_unit() {
        let u = ir.unit(ir.get(p).tgt.clone());
        ir.comp(p, u)
    } else {
        let id_c = ir.iden(ir.get(body).tgt.clone());
        let dr = ir.drop_(ir.get(guard_u).tgt.clone(), id_c);
        ir.comp(p, dr)
    }
}

/// Try Passthrough Output Elimination on `Comp(l, r)` (both `Pair(side, call1)` Shape A
/// and direct `Comp(l, r)` Shape B for zero-slot `Unit`-guard decoupling).
fn try_passthrough_elim(
    ir: &mut DagIr,
    l: NodeId,
    r: NodeId,
    pt_map: &HashMap<NodeId, PassthroughTree>,
) -> Option<NodeId> {
    let orig = ir.comp(l, r);
    let orig_src = ir.get(orig).src.clone();
    let orig_tgt = ir.get(orig).tgt.clone();
    let orig_cost = cost_of(ir, orig);
    let outer_src = ir.get(l).src.clone();

    // Shape A: `Comp(Pair(side, call1), r)` (or swapped).
    if let Op::Pair(pl, pr) = ir.get(l).op {
        for f1_on_right in [true, false] {
            let (side, call1) = if f1_on_right { (pl, pr) } else { (pr, pl) };
            let mut candidates: Vec<(Option<NodeId>, NodeId, PassthroughTree)> = Vec::new();
            if let Op::Comp(arg1, f1) = ir.get(call1).op {
                if let (Some(a_pt), Some(f_pt)) = (pt_map.get(&arg1), pt_map.get(&f1)) {
                    if a_pt.has_any() && f_pt.has_any() {
                        candidates.push((Some(arg1), f1, a_pt.clone()));
                    }
                }
            }
            if let Some(c_pt) = pt_map.get(&call1) {
                if c_pt.has_any() {
                    candidates.push((None, call1, PassthroughTree::Pass(Vec::new())));
                }
            }

            for (arg1_opt, f1, arg1_pt) in candidates {
                let Some(pt) = pt_map.get(&f1) else {
                    continue;
                };
                let eff_pt = pt.compose(&arg1_pt);
                if !eff_pt.has_any() {
                    continue;
                }
                let f1_tgt = ir.get(f1).tgt.clone();
                let mut cur_path = Vec::new();
                let mut dropped = Vec::new();
                let keep_d = build_slim_demand_pt(&f1_tgt, &eff_pt, &mut cur_path, &mut dropped);
                if dropped.is_empty() {
                    continue;
                }
                let mut proj_memo = HashMap::new();
                let Some(f1_slim) = project_output(ir, f1, &keep_d, &mut proj_memo) else {
                    continue;
                };
                let slim_ty = ir.get(f1_slim).tgt.clone();
                if slim_ty.bit_width() >= f1_tgt.bit_width() {
                    continue;
                }
                let slim_call_raw = match arg1_opt {
                    Some(arg1) => ir.comp(arg1, f1_slim),
                    None => f1_slim,
                };
                let slim_call = if ir.post_order(slim_call_raw).len() <= 512 {
                    crate::passes::algebraic::run_algebraic_once(ir, slim_call_raw).0
                } else {
                    slim_call_raw
                };
                let kept_slots = count_kept_slots(&keep_d, &f1_tgt);

                if (kept_slots == 1
                    || (kept_slots == 0 && ir.get(slim_call).effects.is_droppable()))
                    && !ir.get(slim_call).effects.has_witness
                {
                    // Case 1: ZERO `Iden(outer_src)` copy and ZERO extra `Comp` frame!
                    let Some(f1_rebuilt) = emit_direct_over_outer(
                        ir,
                        &f1_tgt,
                        &keep_d,
                        &eff_pt,
                        slim_call,
                        &outer_src,
                    ) else {
                        continue;
                    };
                    let new_pair = if f1_on_right {
                        ir.pair(side, f1_rebuilt)
                    } else {
                        ir.pair(f1_rebuilt, side)
                    };
                    let cand = ir.comp(new_pair, r);
                    if ty_eq(&ir.get(cand).src, &orig_src)
                        && ty_eq(&ir.get(cand).tgt, &orig_tgt)
                        && cost_of(ir, cand) < orig_cost
                    {
                        return Some(cand);
                    }
                    continue;
                }

                if kept_slots == 0 && ir.get(slim_call).tgt.is_unit() {
                    // Case 1b: zero-slot `may_fail` decoupling via a 0-bit `Unit` guard.
                    let Some(f1_pass) = emit_direct_over_outer(
                        ir,
                        &f1_tgt,
                        &keep_d,
                        &eff_pt,
                        slim_call,
                        &outer_src,
                    ) else {
                        continue;
                    };
                    let body_pair = if f1_on_right {
                        ir.pair(side, f1_pass)
                    } else {
                        ir.pair(f1_pass, side)
                    };
                    let body = ir.comp(body_pair, r);
                    if ir.get(slim_call).effects.has_witness && ir.get(body).effects.has_witness {
                        continue;
                    }
                    let cand = wrap_unit_guard(ir, slim_call, body);
                    if ty_eq(&ir.get(cand).src, &orig_src)
                        && ty_eq(&ir.get(cand).tgt, &orig_tgt)
                        && cost_of(ir, cand) < orig_cost
                    {
                        return Some(cand);
                    }
                    continue;
                }

                // Case 2: Pack ONLY the dropped passthrough fields (never all of `outer_src`!).
                let mut drop_nodes = Vec::with_capacity(dropped.len());
                let mut ok = true;
                for (_, outer_sel) in &dropped {
                    if let Some(sn) = emit_sel(ir, &outer_src, outer_sel) {
                        drop_nodes.push(sn);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if !ok || drop_nodes.is_empty() {
                    continue;
                }
                let drop_count = drop_nodes.len();
                let mut drop_pack = *drop_nodes.last().unwrap();
                for &dn in drop_nodes.iter().rev().skip(1) {
                    drop_pack = ir.pair(dn, drop_pack);
                }
                let dropped_ty = ir.get(drop_pack).tgt.clone();
                let slim_and_drop = ir.pair(slim_call, drop_pack);
                let mut rctx = ReconstructCtx {
                    slim_src: &slim_ty,
                    dropped_src: &dropped_ty,
                    drop_idx: 0,
                    drop_count,
                };
                let Some(recon_f1) = emit_reconstruct_compact(ir, &f1_tgt, &keep_d, &[], &mut rctx) else {
                    continue;
                };
                if rctx.drop_idx != drop_count {
                    continue;
                }
                let f1_rebuilt = ir.comp(slim_and_drop, recon_f1);
                let new_pair = if f1_on_right {
                    ir.pair(side, f1_rebuilt)
                } else {
                    ir.pair(f1_rebuilt, side)
                };
                let mut cand = ir.comp(new_pair, r);
                if kept_slots > 1 && ir.post_order(cand).len() <= 512 {
                    // Local 1-round fusion so Case-2 `recon_f1` merges into `r` before cost gating.
                    cand = crate::passes::algebraic::run_algebraic_once(ir, cand).0;
                    cand = crate::passes::wiring_inline::run_wiring_inline(ir, cand).0;
                    cand = crate::passes::env_narrow::run_env_narrow(ir, cand).0;
                }
                if ty_eq(&ir.get(cand).src, &orig_src)
                    && ty_eq(&ir.get(cand).tgt, &orig_tgt)
                    && cost_of(ir, cand) < orig_cost
                {
                    return Some(cand);
                }
            }
        }
    }

    // Shape B: direct `Comp(l, r)` zero-slot `Unit`-guard decoupling.
    let pt = pt_map.get(&l)?;
    if pt.has_any() {
        let l_tgt = ir.get(l).tgt.clone();
        let mut cur_path = Vec::new();
        let mut dropped = Vec::new();
        let keep_d = build_slim_demand_pt(&l_tgt, pt, &mut cur_path, &mut dropped);
        if !dropped.is_empty() && count_kept_slots(&keep_d, &l_tgt) == 0 {
            let mut proj_memo = HashMap::new();
            if let Some(l_slim) = project_output(ir, l, &keep_d, &mut proj_memo) {
                if ir.get(l_slim).tgt.is_unit()
                    && ir.get(l_slim).tgt.bit_width() < l_tgt.bit_width()
                {
                    if let Some(l_pass) = emit_direct_over_outer(
                        ir,
                        &l_tgt,
                        &keep_d,
                        pt,
                        l_slim,
                        &outer_src,
                    ) {
                        let body = comp_with_sel(ir, l_pass, r);
                        if !ir.get(l_slim).effects.has_witness || !ir.get(body).effects.has_witness {
                            let cand = wrap_unit_guard(ir, l_slim, body);
                            if ty_eq(&ir.get(cand).src, &orig_src)
                                && ty_eq(&ir.get(cand).tgt, &orig_tgt)
                                && cost_of(ir, cand) < orig_cost
                            {
                                return Some(cand);
                            }
                        }
                    }
                }
            }
        }
    }

    None
}

// ---------------------------------------------------------------------------
// Leaf-tree extraction & remapping (shared by CSE dedup & Huffman rebalancing)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct LeafInfo {
    orig_path: SelPath,
    node: NodeId,
    ty: Arc<FinalType>,
}

fn collect_pair_leaves(ir: &DagIr, id: NodeId, max_leaves: usize, cur_path: &mut SelPath, out: &mut Vec<LeafInfo>) -> bool {
    if out.len() >= max_leaves {
        return false;
    }
    match ir.get(id).op {
        Op::Pair(l, r) => {
            cur_path.push(false);
            let ok_l = collect_pair_leaves(ir, l, max_leaves, cur_path, out);
            cur_path.pop();
            if !ok_l {
                return false;
            }
            cur_path.push(true);
            let ok_r = collect_pair_leaves(ir, r, max_leaves, cur_path, out);
            cur_path.pop();
            ok_r
        }
        _ => {
            out.push(LeafInfo {
                orig_path: cur_path.clone(),
                node: id,
                ty: ir.get(id).tgt.clone(),
            });
            true
        }
    }
}

/// Replace the product subtree at `path` inside `ty` with `replacement`.
fn replace_type_at(
    ty: &Arc<FinalType>,
    path: &[bool],
    replacement: &Arc<FinalType>,
) -> Option<Arc<FinalType>> {
    if path.is_empty() {
        return Some(replacement.clone());
    }
    let (lt, rt) = ty.as_product()?;
    if path[0] {
        let nr = replace_type_at(rt, &path[1..], replacement)?;
        Some(FinalType::product(lt.clone(), nr))
    } else {
        let nl = replace_type_at(lt, &path[1..], replacement)?;
        Some(FinalType::product(nl, rt.clone()))
    }
}

/// True if `node` is an exact pure selector matching `target_path` (empty path = `Iden`).
fn is_exact_sel_path(ir: &DagIr, node: NodeId, target_path: &[bool]) -> bool {
    as_sel_path(ir, node).as_deref() == Some(target_path)
}

/// True if `node` is `Comp(Pair(a, b), r)` passing the embedded frame at `frame_pos` through
/// verbatim on either side of `Pair(a, b)`. Returns `(other_side, sel_node, next_frame_pos, sel_on_right)`.
fn match_frame_pass_pair(
    ir: &DagIr,
    il: NodeId,
    frame_pos: &[bool],
) -> Option<(NodeId, NodeId, bool)> {
    let Op::Pair(a, b) = ir.get(il).op else {
        return None;
    };
    if is_exact_sel_path(ir, b, frame_pos) {
        Some((a, b, true))
    } else if is_exact_sel_path(ir, a, frame_pos) {
        Some((b, a, false))
    } else {
        None
    }
}

/// Analyze `node` to confirm every access to the embedded frame `F` (located at `frame_pos`
/// inside `node`'s input type) decomposes strictly into leaf paths from `path_to_idx`, and
/// return dense per-leaf critical-path access weights.
///
/// Handles `Comp(Pair(v, sel_F), body)`, `Case(cl, cr)`, `AssertL`, and `AssertR` so
/// SimplicityHL `let`-chains and `match` arms can be rebalanced cleanly.
/// Returns `None` if any node consumes an unsplit non-leaf prefix or frame.
#[allow(clippy::too_many_arguments)]
fn analyze_leaf_uses(
    ir: &DagIr,
    node: NodeId,
    frame_pos: &[bool],
    prefix: &mut SelPath,
    path_to_idx: &HashMap<SelPath, usize>,
    num_leaves: usize,
    memo: &mut HashMap<(NodeId, SelPath, SelPath), Option<Vec<u64>>>,
    depth: usize,
) -> Option<Vec<u64>> {
    if depth > 64 {
        return None;
    }
    // Check if we are directly inside `F` and current prefix lands on an exact leaf!
    if frame_pos.is_empty() {
        if let Some(&idx) = path_to_idx.get(prefix) {
            let mut w = vec![0u64; num_leaves];
            w[idx] = 1;
            return Some(w);
        }
    }
    let key = (node, frame_pos.to_vec(), prefix.clone());
    if let Some(cached) = memo.get(&key) {
        return cached.clone();
    }
    let add_w = |a: &mut [u64], b: &[u64]| {
        for (x, y) in a.iter_mut().zip(b.iter()) {
            *x = x.saturating_add(*y);
        }
    };
    let max_w = |a: &mut [u64], b: &[u64]| {
        for (x, y) in a.iter_mut().zip(b.iter()) {
            *x = (*x).max(*y);
        }
    };
    let res: Option<Vec<u64>> = match ir.get(node).op {
        Op::Unit | Op::Word(_) | Op::Witness { .. } | Op::Fail(_) => Some(vec![0u64; num_leaves]),
        Op::Take(c) => {
            if frame_pos.is_empty() {
                prefix.push(false);
                let out = analyze_leaf_uses(ir, c, frame_pos, prefix, path_to_idx, num_leaves, memo, depth + 1);
                prefix.pop();
                out
            } else if !frame_pos[0] {
                analyze_leaf_uses(ir, c, &frame_pos[1..], prefix, path_to_idx, num_leaves, memo, depth + 1)
            } else {
                // Frame is in the dropped right side; `c` does not read `F`.
                Some(vec![0u64; num_leaves])
            }
        }
        Op::Drop(c) => {
            if frame_pos.is_empty() {
                prefix.push(true);
                let out = analyze_leaf_uses(ir, c, frame_pos, prefix, path_to_idx, num_leaves, memo, depth + 1);
                prefix.pop();
                out
            } else if frame_pos[0] {
                analyze_leaf_uses(ir, c, &frame_pos[1..], prefix, path_to_idx, num_leaves, memo, depth + 1)
            } else {
                // Frame is in the dropped left side; `c` does not read `F`.
                Some(vec![0u64; num_leaves])
            }
        }
        Op::Pair(l, r) => {
            let mut wl = analyze_leaf_uses(ir, l, frame_pos, prefix, path_to_idx, num_leaves, memo, depth + 1)?;
            let wr = analyze_leaf_uses(ir, r, frame_pos, prefix, path_to_idx, num_leaves, memo, depth + 1)?;
            add_w(&mut wl, &wr);
            Some(wl)
        }
        Op::InjL(c) | Op::InjR(c) => {
            analyze_leaf_uses(ir, c, frame_pos, prefix, path_to_idx, num_leaves, memo, depth + 1)
        }
        Op::Case(cl, cr) if frame_pos == [true] && prefix.is_empty() => {
            let mut wl = analyze_leaf_uses(ir, cl, &[true], prefix, path_to_idx, num_leaves, memo, depth + 1)?;
            let wr = analyze_leaf_uses(ir, cr, &[true], prefix, path_to_idx, num_leaves, memo, depth + 1)?;
            max_w(&mut wl, &wr);
            Some(wl)
        }
        Op::AssertL(cl, _) | Op::AssertR(_, cl) if frame_pos == [true] && prefix.is_empty() => {
            analyze_leaf_uses(ir, cl, &[true], prefix, path_to_idx, num_leaves, memo, depth + 1)
        }
        Op::Comp(il, ir_r) => {
            if !prefix.is_empty() {
                // Only `il` reads the internal prefix inside `F`.
                analyze_leaf_uses(ir, il, frame_pos, prefix, path_to_idx, num_leaves, memo, depth + 1)
            } else if is_exact_sel_path(ir, il, frame_pos) {
                // `il` forwards `F` verbatim into `ir_r`.
                analyze_leaf_uses(ir, ir_r, &[], prefix, path_to_idx, num_leaves, memo, depth + 1)
            } else if let Some((other, _sel, sel_on_right)) = match_frame_pass_pair(ir, il, frame_pos) {
                let mut wa = analyze_leaf_uses(ir, other, frame_pos, prefix, path_to_idx, num_leaves, memo, depth + 1)?;
                let next_fp: [bool; 1] = [sel_on_right];
                if let Some(wr) = analyze_leaf_uses(ir, ir_r, &next_fp, prefix, path_to_idx, num_leaves, memo, depth + 1) {
                    add_w(&mut wa, &wr);
                }
                Some(wa)
            } else {
                // Only `il` reads `F`; `ir_r` sees `il`'s output unchanged.
                analyze_leaf_uses(ir, il, frame_pos, prefix, path_to_idx, num_leaves, memo, depth + 1)
            }
        }
        _ => None,
    };
    if memo.len() < 40_000 {
        memo.insert(key, res.clone());
    }
    res
}

/// Rebuild `node` with the embedded frame at `frame_pos` replaced by `new_f_ty`,
/// remapping every leaf selector path via `remap`.
#[allow(clippy::too_many_arguments)]
fn remap_leaf_paths(
    ir: &mut DagIr,
    node: NodeId,
    frame_pos: &[bool],
    prefix: &[bool],
    new_f_ty: &Arc<FinalType>,
    remap: &HashMap<SelPath, SelPath>,
    memo: &mut HashMap<(NodeId, SelPath, SelPath), Option<NodeId>>,
    depth: usize,
) -> Option<NodeId> {
    if depth > 64 {
        return None;
    }
    if frame_pos.is_empty() {
        if let Some(new_path) = remap.get(prefix) {
            let sel = emit_sel(ir, new_f_ty, new_path)?;
            return if matches!(ir.get(node).op, Op::Iden) {
                Some(sel)
            } else {
                Some(ir.comp(sel, node))
            };
        }
    }
    let key = (node, frame_pos.to_vec(), prefix.to_vec());
    if let Some(cached) = memo.get(&key) {
        return *cached;
    }
    let info = ir.get(node).clone();
    let new_src = replace_type_at(&info.src, frame_pos, new_f_ty)?;
    let out = match info.op {
        Op::Unit => Some(ir.unit(new_src.clone())),
        Op::Word(w) => Some(ir.const_word(new_src.clone(), w)),
        Op::Witness { id, name, value } => {
            Some(ir.witness_with_id_named(id, new_src.clone(), info.tgt.clone(), name, value))
        }
        Op::Fail(e) => Some(ir.fail(new_src.clone(), info.tgt.clone(), e)),
        Op::Take(c) => {
            if frame_pos.is_empty() {
                let mut p = prefix.to_vec();
                p.push(false);
                remap_leaf_paths(ir, c, frame_pos, &p, new_f_ty, remap, memo, depth + 1)
            } else if !frame_pos[0] {
                let nc = remap_leaf_paths(ir, c, &frame_pos[1..], prefix, new_f_ty, remap, memo, depth + 1)?;
                let (_, rt) = info.src.as_product()?;
                Some(ir.take(nc, rt.clone()))
            } else {
                let (_, rt) = info.src.as_product()?;
                let new_rt = replace_type_at(rt, &frame_pos[1..], new_f_ty)?;
                Some(ir.take(c, new_rt))
            }
        }
        Op::Drop(c) => {
            if frame_pos.is_empty() {
                let mut p = prefix.to_vec();
                p.push(true);
                remap_leaf_paths(ir, c, frame_pos, &p, new_f_ty, remap, memo, depth + 1)
            } else if frame_pos[0] {
                let nc = remap_leaf_paths(ir, c, &frame_pos[1..], prefix, new_f_ty, remap, memo, depth + 1)?;
                let (lt, _) = info.src.as_product()?;
                Some(ir.drop_(lt.clone(), nc))
            } else {
                let (lt, _) = info.src.as_product()?;
                let new_lt = replace_type_at(lt, &frame_pos[1..], new_f_ty)?;
                Some(ir.drop_(new_lt, c))
            }
        }
        Op::Pair(l, r) => {
            let nl = remap_leaf_paths(ir, l, frame_pos, prefix, new_f_ty, remap, memo, depth + 1)?;
            let nr = remap_leaf_paths(ir, r, frame_pos, prefix, new_f_ty, remap, memo, depth + 1)?;
            Some(ir.pair(nl, nr))
        }
        Op::InjL(c) => {
            let (_, rt) = info.tgt.as_sum()?;
            let nc = remap_leaf_paths(ir, c, frame_pos, prefix, new_f_ty, remap, memo, depth + 1)?;
            Some(ir.injl(nc, rt.clone()))
        }
        Op::InjR(c) => {
            let (lt, _) = info.tgt.as_sum()?;
            let nc = remap_leaf_paths(ir, c, frame_pos, prefix, new_f_ty, remap, memo, depth + 1)?;
            Some(ir.injr(lt.clone(), nc))
        }
        Op::Case(cl, cr) if frame_pos == [true] && prefix.is_empty() => {
            let ncl = remap_leaf_paths(ir, cl, &[true], prefix, new_f_ty, remap, memo, depth + 1)?;
            let ncr = remap_leaf_paths(ir, cr, &[true], prefix, new_f_ty, remap, memo, depth + 1)?;
            Some(ir.case(ncl, ncr))
        }
        Op::AssertL(cl, cmr) if frame_pos == [true] && prefix.is_empty() => {
            let (ab, _) = info.src.as_product()?;
            let (_, b_ty) = ab.as_sum()?;
            let ncl = remap_leaf_paths(ir, cl, &[true], prefix, new_f_ty, remap, memo, depth + 1)?;
            Some(ir.assertl(ncl, b_ty.clone(), cmr))
        }
        Op::AssertR(cmr, cr) if frame_pos == [true] && prefix.is_empty() => {
            let (ab, _) = info.src.as_product()?;
            let (a_ty, _) = ab.as_sum()?;
            let ncr = remap_leaf_paths(ir, cr, &[true], prefix, new_f_ty, remap, memo, depth + 1)?;
            Some(ir.assertr(a_ty.clone(), cmr, ncr))
        }
        Op::Comp(il, ir_r) => {
            if !prefix.is_empty() {
                let nl = remap_leaf_paths(ir, il, frame_pos, prefix, new_f_ty, remap, memo, depth + 1)?;
                if ty_eq(&ir.get(nl).tgt, &ir.get(ir_r).src) {
                    Some(ir.comp(nl, ir_r))
                } else {
                    None
                }
            } else if is_exact_sel_path(ir, il, frame_pos) {
                let new_il = emit_sel(ir, &new_src, frame_pos)?;
                let new_r = remap_leaf_paths(ir, ir_r, &[], prefix, new_f_ty, remap, memo, depth + 1)?;
                if ty_eq(&ir.get(new_il).tgt, &ir.get(new_r).src) {
                    Some(ir.comp(new_il, new_r))
                } else {
                    None
                }
            } else if let Some((other, _sel, sel_on_right)) = match_frame_pass_pair(ir, il, frame_pos) {
                let n_other = remap_leaf_paths(ir, other, frame_pos, prefix, new_f_ty, remap, memo, depth + 1)?;
                let next_fp: [bool; 1] = [sel_on_right];
                if let Some(new_r) = remap_leaf_paths(ir, ir_r, &next_fp, prefix, new_f_ty, remap, memo, depth + 1) {
                    let n_sel = emit_sel(ir, &new_src, frame_pos)?;
                    let new_il = if sel_on_right {
                        ir.pair(n_other, n_sel)
                    } else {
                        ir.pair(n_sel, n_other)
                    };
                    if ty_eq(&ir.get(new_il).tgt, &ir.get(new_r).src) {
                        Some(ir.comp(new_il, new_r))
                    } else {
                        None
                    }
                } else {
                    // Fallback: `ir_r` does not touch `F` cleanly; only valid if `new_F == old_F` (not in general).
                    None
                }
            } else {
                let nl = remap_leaf_paths(ir, il, frame_pos, prefix, new_f_ty, remap, memo, depth + 1)?;
                if ty_eq(&ir.get(nl).tgt, &ir.get(ir_r).src) {
                    Some(ir.comp(nl, ir_r))
                } else {
                    None
                }
            }
        }
        _ => None,
    };
    let checked = out.filter(|&id| ty_eq(&ir.get(id).src, &new_src) && ty_eq(&ir.get(id).tgt, &info.tgt));
    memo.insert(key, checked);
    checked
}

enum HTree {
    Leaf(usize),
    Node(Box<HTree>, Box<HTree>),
}

fn build_huffman_tree(weights: &[u64]) -> HTree {
    let mut heap: BinaryHeap<Reverse<(u64, usize)>> = BinaryHeap::new();
    let mut nodes: Vec<Option<HTree>> = Vec::with_capacity(weights.len() * 2);
    for (i, &w) in weights.iter().enumerate() {
        let id = nodes.len();
        nodes.push(Some(HTree::Leaf(i)));
        heap.push(Reverse((w.max(1), id)));
    }
    while heap.len() > 1 {
        let Reverse((w1, i1)) = heap.pop().unwrap();
        let Reverse((w2, i2)) = heap.pop().unwrap();
        let t1 = nodes[i1].take().unwrap();
        let t2 = nodes[i2].take().unwrap();
        let id = nodes.len();
        nodes.push(Some(HTree::Node(Box::new(t1), Box::new(t2))));
        heap.push(Reverse((w1.saturating_add(w2), id)));
    }
    let Reverse((_, root_id)) = heap.pop().unwrap();
    nodes[root_id].take().unwrap()
}

fn emit_htree(
    ir: &mut DagIr,
    tree: &HTree,
    leaves: &[LeafInfo],
    cur_path: &mut SelPath,
    new_paths: &mut HashMap<SelPath, SelPath>,
) -> NodeId {
    match tree {
        HTree::Leaf(idx) => {
            new_paths.insert(leaves[*idx].orig_path.clone(), cur_path.clone());
            leaves[*idx].node
        }
        HTree::Node(l, r) => {
            cur_path.push(false);
            let ln = emit_htree(ir, l, leaves, cur_path, new_paths);
            cur_path.pop();
            cur_path.push(true);
            let rn = emit_htree(ir, r, leaves, cur_path, new_paths);
            cur_path.pop();
            ir.pair(ln, rn)
        }
    }
}

/// Try CSE duplicate leaf elimination and Huffman product-tree rebalancing on `Comp(l, r)`.
/// Handles both:
/// - flat frames `Comp(frame_pair, r)` (`frame_pos = []`), and
/// - `match`/`assert` frames `Comp(Pair(tag, frame_pair), Case|AssertL|AssertR)` (`frame_pos = [true]`).
fn try_cse_or_huffman(ir: &mut DagIr, l: NodeId, r: NodeId) -> Option<NodeId> {
    let orig = ir.comp(l, r);
    let orig_cost = cost_of(ir, orig);
    let mut best = orig;
    let mut best_cost = orig_cost;

    // Direct frame rebalancing when `l` is a `Pair` frame.
    if let Some((cand, cc)) = try_rebalance_frame(ir, l, r, None, orig_cost) {
        if cc < best_cost {
            best = cand;
            best_cost = cc;
        }
    }

    // Rebalance the right context frame of `Comp(Pair(tag, frame_pair), Case|AssertL|AssertR)`.
    if matches!(ir.get(r).op, Op::Case(_, _) | Op::AssertL(_, _) | Op::AssertR(_, _)) {
        if let Op::Pair(tag, f) = ir.get(l).op {
            if let Some((cand, cc)) = try_rebalance_frame(ir, f, r, Some(tag), best_cost) {
                if cc < best_cost {
                    best = cand;
                }
            }
        }
    }

    if best != orig {
        Some(best)
    } else {
        None
    }
}

fn try_rebalance_frame(
    ir: &mut DagIr,
    frame: NodeId,
    r: NodeId,
    case_tag: Option<NodeId>,
    mut best_cost: u32,
) -> Option<(NodeId, u32)> {
    if !matches!(ir.get(frame).op, Op::Pair(_, _)) || ir.get(frame).effects.has_witness {
        return None;
    }
    let init_fp: &[bool] = if case_tag.is_some() { &[true] } else { &[] };
    let mut leaves = Vec::new();
    let mut p = Vec::new();
    if !collect_pair_leaves(ir, frame, 24, &mut p, &mut leaves) || leaves.len() < 2 {
        return None;
    }
    let path_to_idx: HashMap<SelPath, usize> = leaves
        .iter()
        .enumerate()
        .map(|(i, li)| (li.orig_path.clone(), i))
        .collect();
    let mut analyze_memo = HashMap::new();
    let mut prefix = Vec::new();
    let weights = analyze_leaf_uses(
        ir,
        r,
        init_fp,
        &mut prefix,
        &path_to_idx,
        leaves.len(),
        &mut analyze_memo,
        0,
    )?;

    let orig_l = match case_tag {
        Some(tag) => ir.pair(tag, frame),
        None => frame,
    };
    let orig_src = ir.get(orig_l).src.clone();
    let orig_tgt = ir.get(r).tgt.clone();
    let mut best: Option<(NodeId, u32)> = None;

    let try_build = |ir: &mut DagIr,
                     new_frame: NodeId,
                     new_paths: &HashMap<SelPath, SelPath>,
                     cur_best: u32|
     -> Option<(NodeId, u32)> {
        let new_f_ty = ir.get(new_frame).tgt.clone();
        let mut r_memo = HashMap::new();
        let new_r = remap_leaf_paths(ir, r, init_fp, &[], &new_f_ty, new_paths, &mut r_memo, 0)?;
        let new_l = match case_tag {
            Some(tag) => ir.pair(tag, new_frame),
            None => new_frame,
        };
        if !ty_eq(&ir.get(new_l).tgt, &ir.get(new_r).src) {
            return None;
        }
        let cand = ir.comp(new_l, new_r);
        let cc = cost_of(ir, cand);
        if ty_eq(&ir.get(cand).src, &orig_src)
            && ty_eq(&ir.get(cand).tgt, &orig_tgt)
            && cc < cur_best
        {
            Some((cand, cc))
        } else {
            None
        }
    };

    // 1. CSE duplicate pure droppable leaf dedup (bit_width >= 8)
    let mut first_seen: HashMap<NodeId, usize> = HashMap::new();
    let mut unique_indices: Vec<usize> = Vec::new();
    let mut dup_to_canon: HashMap<usize, usize> = HashMap::new();
    for (i, li) in leaves.iter().enumerate() {
        if li.ty.bit_width() >= 8 && ir.get(li.node).effects.is_droppable() {
            if let Some(&canon) = first_seen.get(&li.node) {
                dup_to_canon.insert(i, canon);
                continue;
            }
            first_seen.insert(li.node, i);
        }
        unique_indices.push(i);
    }

    if !dup_to_canon.is_empty() && !unique_indices.is_empty() {
        let mut combined_w: Vec<u64> = unique_indices.iter().map(|&i| weights[i]).collect();
        let canon_to_u: HashMap<usize, usize> = unique_indices
            .iter()
            .enumerate()
            .map(|(ui, &i)| (i, ui))
            .collect();
        for (&dup, &canon) in &dup_to_canon {
            let ui = canon_to_u[&canon];
            combined_w[ui] = combined_w[ui].saturating_add(weights[dup]);
        }
        let u_leaves: Vec<LeafInfo> = unique_indices.iter().map(|&i| leaves[i].clone()).collect();
        let htree = build_huffman_tree(&combined_w);
        let mut cp = Vec::new();
        let mut new_paths = HashMap::new();
        let new_f = emit_htree(ir, &htree, &u_leaves, &mut cp, &mut new_paths);
        for (&dup, &canon) in &dup_to_canon {
            let target = new_paths[&leaves[canon].orig_path].clone();
            new_paths.insert(leaves[dup].orig_path.clone(), target);
        }
        if let Some((cand, cc)) = try_build(ir, new_f, &new_paths, best_cost) {
            best = Some((cand, cc));
            best_cost = cc;
        }
    }

    // 2. Huffman product-tree rebalancing (`3 <= K <= 24`)
    if leaves.len() >= 3 {
        let htree = build_huffman_tree(&weights);
        let mut cp = Vec::new();
        let mut new_paths = HashMap::new();
        let new_f = emit_htree(ir, &htree, &leaves, &mut cp, &mut new_paths);
        if let Some((cand, cc)) = try_build(ir, new_f, &new_paths, best_cost) {
            best = Some((cand, cc));
        }
    }

    best
}

/// Run Pass 4B (`frame_opt`) bottom-up over `root`.
pub fn run_frame_opt(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
    let pt_map = compute_passthrough(ir, root);
    let mut memo: HashMap<NodeId, NodeId> = HashMap::new();
    let mut changes = 0usize;
    let order = ir.post_order(root);

    for id in order {
        let info = ir.get(id).clone();
        let rebuilt = match info.op {
            Op::Comp(l, r) => {
                let l2 = *memo.get(&l).unwrap_or(&l);
                let r2 = *memo.get(&r).unwrap_or(&r);
                let orig = ir.comp(l2, r2);
                if let Some(pe) = try_passthrough_elim(ir, l2, r2, &pt_map) {
                    changes += 1;
                    pe
                } else if let Some(ch) = try_cse_or_huffman(ir, l2, r2) {
                    changes += 1;
                    ch
                } else {
                    orig
                }
            }
            _ => ir.rebuild_node(id, &memo),
        };
        memo.insert(id, rebuilt);
    }

    (*memo.get(&root).unwrap_or(&root), changes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use simplicity::bit_machine::BitMachine;
    use simplicity::jet::Elements;
    use simplicity::Value;

    fn eval(ir: &DagIr, root: NodeId, inp: &Value) -> Result<Value, String> {
        let redeem = ir.to_redeem(root)?;
        let env = simplicityhl::dummy_env::dummy();
        let mut mac = BitMachine::for_program(&redeem).map_err(|e| e.to_string())?;
        mac.input(inp).map_err(|e| e.to_string())?;
        mac.exec(&redeem, &env).map_err(|e| e.to_string())
    }

    #[test]
    fn cse_dedup_removes_duplicate_leaf_and_preserves_semantics() {
        let u32_ty = FinalType::two_two_n(5).unwrap();
        let mut ir = DagIr::new();
        let x = ir.iden(u32_ty.clone());
        let p_in = ir.pair(x, x);
        let add_j: Elements = "add_32".parse().unwrap();
        let add_n = ir.jet(add_j);
        let body = ir.comp(p_in, add_n); // (a, b) -> a + b
        let _ = body;

        // Build `comp (pair x x) (comp (pair take(iden) drop(iden)) add_32)`
        let id_u = ir.iden(u32_ty.clone());
        let tk = ir.take(id_u, u32_ty.clone());
        let dr = ir.drop_(u32_ty.clone(), id_u);
        let l = ir.pair(x, x);
        let r_in = ir.pair(tk, dr);
        let r = ir.comp(r_in, add_n);
        let orig = ir.comp(l, r);

        let (opt, ch) = run_frame_opt(&mut ir, orig);
        assert!(ch > 0, "expected CSE dedup to fire");
        assert!(cost_of(&ir, opt) < cost_of(&ir, orig));
        for xv in [0u32, 1, 42, 0x1234_5678, u32::MAX] {
            let inp = Value::u32(xv);
            assert_eq!(eval(&ir, orig, &inp).unwrap(), eval(&ir, opt, &inp).unwrap());
        }
    }

    #[test]
    fn huffman_rebalance_shortens_hot_leaf_depth() {
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let mut ir = DagIr::new();
        // Pack 4 leaves in a skewed chain: ((((a, b), c), d)) where `d` is read 6 times!
        let src = FinalType::product(
            FinalType::product(u8_ty.clone(), u8_ty.clone()),
            FinalType::product(u8_ty.clone(), u8_ty.clone()),
        );
        let id_u8 = ir.iden(u8_ty.clone());
        let p_u8_u8 = FinalType::product(u8_ty.clone(), u8_ty.clone());
        let tk_u8 = ir.take(id_u8, u8_ty.clone());
        let dr_u8 = ir.drop_(u8_ty.clone(), id_u8);
        let a = ir.take(tk_u8, p_u8_u8.clone());
        let b = ir.take(dr_u8, p_u8_u8.clone());
        let c = ir.drop_(p_u8_u8.clone(), tk_u8);
        let d = ir.drop_(p_u8_u8, dr_u8);
        // Skewed pack: `(((a, b), c), d)` -> d at depth 1, a at depth 3; read `a` 6 times!
        let ab = ir.pair(a, b);
        let abc = ir.pair(ab, c);
        let l = ir.pair(abc, d);
        let _ = src;

        let id_u8_2 = ir.iden(u8_ty.clone());
        let p_ab = FinalType::product(u8_ty.clone(), u8_ty.clone());
        let p_abc = FinalType::product(p_ab.clone(), u8_ty.clone());
        let tk1 = ir.take(id_u8_2, u8_ty.clone());
        let tk2 = ir.take(tk1, u8_ty.clone());
        let ra = ir.take(tk2, u8_ty.clone());
        let rd = ir.drop_(p_abc, id_u8_2);
        let add_j: Elements = "add_8".parse().unwrap();
        let add_n = ir.jet(add_j);
        let dr_carry = ir.drop_(FinalType::two_two_n(0).unwrap(), id_u8_2);
        let mut acc = ra;
        for _ in 0..4 {
            let p = ir.pair(acc, ra);
            let s = ir.comp(p, add_n);
            acc = ir.comp(s, dr_carry);
        }
        let pd = ir.pair(acc, rd);
        let sd = ir.comp(pd, add_n);
        let r = ir.comp(sd, dr_carry);
        let orig = ir.comp(l, r);

        let (opt, ch) = run_frame_opt(&mut ir, orig);
        assert!(ch > 0, "expected Huffman rebalancing to fire");
        assert!(cost_of(&ir, opt) < cost_of(&ir, orig));
        let inp = Value::product(
            Value::product(Value::u8(3), Value::u8(5)),
            Value::product(Value::u8(7), Value::u8(11)),
        );
        assert_eq!(eval(&ir, orig, &inp).unwrap(), eval(&ir, opt, &inp).unwrap());
    }

    #[test]
    fn passthrough_elim_preserves_semantics() {
        let u32_ty = FinalType::two_two_n(5).unwrap();
        let u64_ty = FinalType::two_two_n(6).unwrap();
        let mut ir = DagIr::new();
        // `f1: (acc: u32, inv: u64) -> (inc(acc), inv)` wrapped inside a `Comp` frame
        // (matching `shrincs_get_root_from_path_iter` passing `midstate` across `Comp`!).
        let id_u32 = ir.iden(u32_ty.clone());
        let id_u64 = ir.iden(u64_ty.clone());
        let tk_acc = ir.take(id_u32, u64_ty.clone());
        let inc_j: Elements = "increment_32".parse().unwrap();
        let inc_n = ir.jet(inc_j);
        let acc_inc = ir.comp(tk_acc, inc_n);
        let dr_carry = ir.drop_(FinalType::two_two_n(0).unwrap(), id_u32);
        let acc_next = ir.comp(acc_inc, dr_carry);
        let dr_inv = ir.drop_(u32_ty.clone(), id_u64);
        let f1_inner = ir.pair(acc_next, dr_inv); // (u32, u64) -> (u32, u64)
        let f1_id = ir.iden(FinalType::product(u32_ty.clone(), u64_ty.clone()));
        // Extra `Comp` boundary carrying `(acc, inv)` — narrowing `f1` shrinks this `mid` by 64 bits!
        let f1 = ir.comp(f1_inner, f1_id);

        let p_el = FinalType::product(u32_ty.clone(), u32_ty.clone());
        let p_acc = FinalType::product(u32_ty.clone(), u64_ty.clone());
        let tk_u32 = ir.take(id_u32, u32_ty.clone());
        let dr_u32 = ir.drop_(u32_ty.clone(), id_u32);
        let el1_s = ir.take(tk_u32, p_acc.clone());
        let el2_s = ir.take(dr_u32, p_acc.clone());
        let id_acc = ir.iden(p_acc.clone());
        let acc_s = ir.drop_(p_el.clone(), id_acc);
        let arg1_s = ir.pair(el1_s, acc_s);
        let dr_el = ir.drop_(u32_ty.clone(), id_acc);
        let f1_step = ir.comp(dr_el, f1);
        let call1 = ir.comp(arg1_s, f1_step);
        let l = ir.pair(el2_s, call1);
        let add_j: Elements = "add_64".parse().unwrap();
        let add_n = ir.jet(add_j);
        let z32 = ir.const_word(p_acc.clone(), Value::u32(0).to_word().unwrap());
        let acc64 = ir.pair(z32, tk_acc);
        let p_add = ir.pair(acc64, dr_inv);
        let r_inner = ir.comp(p_add, add_n);
        let f2 = ir.drop_(u32_ty.clone(), r_inner);
        let orig = ir.comp(l, f2);

        let (opt, ch) = run_frame_opt(&mut ir, orig);
        assert!(ch > 0, "expected f_array_fold passthrough elimination to fire");
        assert!(cost_of(&ir, opt) < cost_of(&ir, orig));
        for (a, b) in [(0u32, 10u64), (41, 100), (u32::MAX, 5)] {
            let inp = Value::product(
                Value::product(Value::u32(1), Value::u32(2)),
                Value::product(Value::u32(a), Value::u64(b)),
            );
            assert_eq!(eval(&ir, orig, &inp).unwrap(), eval(&ir, opt, &inp).unwrap());
        }
    }

    #[test]
    fn passthrough_elim_never_drops_may_fail_when_kept_slots_zero() {
        let u_ty = FinalType::unit();
        let bit_ty = FinalType::two_two_n(0).unwrap();
        let u32_ty = FinalType::two_two_n(5).unwrap();
        let arg1_ty = FinalType::product(bit_ty.clone(), u32_ty.clone());
        let outer_ty = FinalType::product(u32_ty.clone(), arg1_ty.clone());

        let mut ir = DagIr::new();
        let id_u32 = ir.iden(u32_ty.clone());
        let side = ir.take(id_u32, arg1_ty.clone());
        let id_arg1 = ir.iden(arg1_ty.clone());
        let arg1 = ir.drop_(u32_ty.clone(), id_arg1);

        // `f1 = AssertL(Drop(Iden(u32)), Cmr::unit())`: returns `val_u32` (passthrough!)
        // while failing if `tag = InjR(())`. Here `kept_slots == 0` AND `may_fail == true`.
        let inner_drop = ir.drop_(u_ty.clone(), id_u32);
        let f1 = ir.assertl(inner_drop, u_ty.clone(), simplicity::Cmr::unit());
        let call1 = ir.comp(arg1, f1);
        let l = ir.pair(side, call1);
        let add_j: Elements = "add_32".parse().unwrap();
        let r = ir.jet(add_j);
        let orig = ir.comp(l, r);

        let (opt, _ch) = run_frame_opt(&mut ir, orig);

        // Valid input (`tag = InjL(())`): exact equivalence
        let ok_inp = Value::product(
            Value::u32(7),
            Value::product(Value::left(Value::unit(), u_ty.clone()), Value::u32(35)),
        );
        assert_eq!(eval(&ir, orig, &ok_inp).unwrap(), eval(&ir, opt, &ok_inp).unwrap());

        // Invalid input (`tag = InjR(())`): MUST still fail!
        let bad_inp = Value::product(
            Value::u32(7),
            Value::product(Value::right(u_ty, Value::unit()), Value::u32(35)),
        );
        assert!(eval(&ir, orig, &bad_inp).is_err());
        assert!(
            eval(&ir, opt, &bad_inp).is_err(),
            "frame_opt dropped AssertL may_fail guard when kept_slots == 0!"
        );
        let _ = outer_ty;
    }

    #[test]
    fn passthrough_elim_never_drops_arg1_may_fail_when_kept_slots_zero() {
        let u_ty = FinalType::unit();
        let bit_ty = FinalType::two_two_n(0).unwrap();
        let u32_ty = FinalType::two_two_n(5).unwrap();
        let arg1_ty = FinalType::product(bit_ty, u32_ty.clone());

        let mut ir = DagIr::new();
        let id_u32 = ir.iden(u32_ty.clone());
        let side = ir.take(id_u32, arg1_ty.clone());
        let id_arg1 = ir.iden(arg1_ty);
        let drop_to_arg1 = ir.drop_(u32_ty.clone(), id_arg1);

        // `arg1 = Comp(Drop(Iden), AssertL(Drop(Iden(u32)), Cmr::unit()))`: `may_fail == true`,
        // while `f1 = Iden(u32)` is pure & droppable with `kept_slots == 0`.
        let inner_drop = ir.drop_(u_ty.clone(), id_u32);
        let assert_l = ir.assertl(inner_drop, u_ty.clone(), simplicity::Cmr::unit());
        let arg1 = ir.comp(drop_to_arg1, assert_l);
        let f1 = id_u32;
        let call1 = ir.comp(arg1, f1);
        let l = ir.pair(side, call1);
        let add_j: Elements = "add_32".parse().unwrap();
        let r = ir.jet(add_j);
        let orig = ir.comp(l, r);

        let (opt, _ch) = run_frame_opt(&mut ir, orig);

        let ok_inp = Value::product(
            Value::u32(7),
            Value::product(Value::left(Value::unit(), u_ty.clone()), Value::u32(35)),
        );
        assert_eq!(eval(&ir, orig, &ok_inp).unwrap(), eval(&ir, opt, &ok_inp).unwrap());

        let bad_inp = Value::product(
            Value::u32(7),
            Value::product(Value::right(u_ty, Value::unit()), Value::u32(35)),
        );
        assert!(eval(&ir, orig, &bad_inp).is_err());
        assert!(
            eval(&ir, opt, &bad_inp).is_err(),
            "frame_opt dropped arg1 AssertL may_fail guard when kept_slots == 0!"
        );
    }

    #[test]
    fn passthrough_unit_guard_eliminates_wide_may_fail_frame() {
        let u_ty = FinalType::unit();
        let u256_ty = FinalType::two_two_n(8).unwrap();
        let arg1_ty = FinalType::product(u_ty.clone(), u256_ty.clone());
        let bit_u256_ty = FinalType::product(
            FinalType::two_two_n(0).unwrap(),
            u256_ty.clone(),
        );

        let mut ir = DagIr::new();
        let id_u256 = ir.iden(u256_ty.clone());
        let id_arg1 = ir.iden(bit_u256_ty.clone());
        let _ = arg1_ty;

        // `f1 = AssertL(Drop(Iden(u256)), Cmr::unit())`: passes through `u256` verbatim
        // while failing if `tag = InjR(())`.
        let inner_drop = ir.drop_(u_ty.clone(), id_u256);
        let f1 = ir.assertl(inner_drop, u_ty.clone(), simplicity::Cmr::unit());
        let expected_w = ir.const_word(u256_ty.clone(), Value::u256([0x11; 32]).to_word().unwrap());
        let eq_p = ir.pair(id_u256, expected_w);
        let eq_j: Elements = "eq_256".parse().unwrap();
        let eq_n = ir.jet(eq_j);
        let eq_res = ir.comp(eq_p, eq_n);
        let ver_j: Elements = "verify".parse().unwrap();
        let ver_n = ir.jet(ver_j);
        let f2 = ir.comp(eq_res, ver_n);
        let orig = ir.comp(f1, f2);
        let _ = id_arg1;

        let orig_cost = cost_of(&ir, orig);
        let (opt, ch) = run_frame_opt(&mut ir, orig);
        assert!(ch > 0, "expected Shape B unit-guard passthrough elimination to fire");
        assert!(
            cost_of(&ir, opt) < orig_cost,
            "expected cost drop: {orig_cost} -> {}",
            cost_of(&ir, opt)
        );

        let ok_inp = Value::product(Value::left(Value::unit(), u_ty.clone()), Value::u256([0x11; 32]));
        let wrong_val = Value::product(Value::left(Value::unit(), u_ty.clone()), Value::u256([0x22; 32]));
        let bad_tag = Value::product(Value::right(u_ty, Value::unit()), Value::u256([0x11; 32]));
        assert_eq!(eval(&ir, orig, &ok_inp).unwrap(), eval(&ir, opt, &ok_inp).unwrap());
        assert!(eval(&ir, orig, &wrong_val).is_err());
        assert!(eval(&ir, opt, &wrong_val).is_err());
        assert!(eval(&ir, orig, &bad_tag).is_err());
        assert!(eval(&ir, opt, &bad_tag).is_err());
    }

    #[test]
    fn passthrough_elim_resolves_composed_prod_arg_passthrough() {
        // Outer input: `((u256_a, u256_b), u256_c)`
        let u_ty = FinalType::unit();
        let u256_ty = FinalType::two_two_n(8).unwrap();
        let pair_ty = FinalType::product(u256_ty.clone(), u256_ty.clone());
        let outer_ty = FinalType::product(pair_ty.clone(), u256_ty.clone());
        let mut ir = DagIr::new();

        let id_u256 = ir.iden(u256_ty.clone());
        let tk_a = ir.take(id_u256, u256_ty.clone());
        let sel_a = ir.take(tk_a, u256_ty.clone());
        let dr_b = ir.drop_(u256_ty.clone(), id_u256);
        let sel_b = ir.take(dr_b, u256_ty.clone());
        let sel_c = ir.drop_(pair_ty.clone(), id_u256);

        // `arg1 = Pair(sel_a, Pair(sel_b, sel_c))` -> `arg1_pt.select([true]) = Prod(b, c)`!
        let bc = ir.pair(sel_b, sel_c);
        let arg1 = ir.pair(sel_a, bc);

        // `f1 = Comp(Pair(guard_a, Drop(Iden(u256*u256))), Drop(Iden(u256*u256)))`
        let f1_src = FinalType::product(u256_ty.clone(), pair_ty.clone());
        let id_pair = ir.iden(pair_ty.clone());
        let f1_a = ir.take(id_u256, pair_ty.clone());
        let zero = ir.const_word(f1_src.clone(), Value::u256([0; 32]).to_word().unwrap());
        let eq_p = ir.pair(f1_a, zero);
        let eq_j: Elements = "eq_256".parse().unwrap();
        let eq_n = ir.jet(eq_j);
        let eq_res = ir.comp(eq_p, eq_n);
        let ver_j: Elements = "verify".parse().unwrap();
        let ver_n = ir.jet(ver_j);
        let guard_a = ir.comp(eq_res, ver_n);
        let dr_bc = ir.drop_(u256_ty.clone(), id_pair);
        let f1_p = ir.pair(guard_a, dr_bc);
        let f1_dr = ir.drop_(u_ty, id_pair);
        let f1 = ir.comp(f1_p, f1_dr);

        let call1 = ir.comp(arg1, f1);
        let side = ir.take(id_u256, u256_ty.clone());
        let side_o = ir.take(side, u256_ty.clone());
        let outer_p = ir.pair(side_o, call1);

        // `r` checks `u256_b == u256_c` after receiving `(u256_a, (u256_b, u256_c))`.
        let r_bc = ir.drop_(u256_ty.clone(), id_pair);
        let r_eq = ir.comp(r_bc, eq_n);
        let r = ir.comp(r_eq, ver_n);
        let orig = ir.comp(outer_p, r);
        let _ = outer_ty;

        let orig_cost = cost_of(&ir, orig);
        let (opt, ch) = run_frame_opt(&mut ir, orig);
        assert!(ch > 0, "expected eff_pt = pt.compose(&arg1_pt) to decouple Prod passthrough");
        assert!(
            cost_of(&ir, opt) < orig_cost,
            "expected cost drop: {orig_cost} -> {}",
            cost_of(&ir, opt)
        );

        let z = Value::u256([0; 32]);
        let one = Value::u256([1; 32]);
        let ok = Value::product(Value::product(z.clone(), one.clone()), one.clone());
        let bad_a = Value::product(Value::product(one.clone(), one.clone()), one.clone());
        let bad_bc = Value::product(Value::product(z.clone(), one), z);
        assert_eq!(eval(&ir, orig, &ok).unwrap(), eval(&ir, opt, &ok).unwrap());
        assert!(eval(&ir, orig, &bad_a).is_err());
        assert!(eval(&ir, opt, &bad_a).is_err());
        assert!(eval(&ir, orig, &bad_bc).is_err());
        assert!(eval(&ir, opt, &bad_bc).is_err());
    }

    #[test]
    fn huffman_rebalance_across_case_and_let_chain() {
        // Skewed 5-leaf frame: `((((a, b), c), d), e)` where `a` (deepest, depth 4) is accessed
        // repeatedly inside a `Case` arm and `let`-chain while `b, c, d, e` are accessed once each.
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let u1_ty = FinalType::two_two_n(0).unwrap();
        let u_ty = FinalType::unit();
        let ab_ty = FinalType::product(u8_ty.clone(), u8_ty.clone());
        let abc_ty = FinalType::product(ab_ty.clone(), u8_ty.clone());
        let abcd_ty = FinalType::product(abc_ty.clone(), u8_ty.clone());
        let f_ty = FinalType::product(abcd_ty.clone(), u8_ty.clone());
        let mut ir = DagIr::new();

        let id8 = ir.iden(u8_ty.clone());
        let id1 = ir.iden(u1_ty.clone());
        let id_f = ir.iden(f_ty.clone());

        let sa = emit_sel(&mut ir, &f_ty, &[false, false, false, false]).unwrap();
        let sb = emit_sel(&mut ir, &f_ty, &[false, false, false, true]).unwrap();
        let sc = emit_sel(&mut ir, &f_ty, &[false, false, true]).unwrap();
        let sd = emit_sel(&mut ir, &f_ty, &[false, true]).unwrap();
        let se = emit_sel(&mut ir, &f_ty, &[true]).unwrap();

        // Build skewed pair tree `((((a, b), c), d), e)` from outer input `(u1, F)`.
        let f_in = FinalType::product(u1_ty.clone(), f_ty.clone());
        let frame_build = {
            let ea = emit_sel(&mut ir, &f_in, &[true, false, false, false, false]).unwrap();
            let eb = emit_sel(&mut ir, &f_in, &[true, false, false, false, true]).unwrap();
            let ec = emit_sel(&mut ir, &f_in, &[true, false, false, true]).unwrap();
            let ed = emit_sel(&mut ir, &f_in, &[true, false, true]).unwrap();
            let ee = emit_sel(&mut ir, &f_in, &[true, true]).unwrap();
            let p1 = ir.pair(ea, eb);
            let p2 = ir.pair(p1, ec);
            let p3 = ir.pair(p2, ed);
            ir.pair(p3, ee)
        };
        let cond = ir.take(id1, f_ty.clone());
        let tag_and_f = ir.pair(cond, frame_build);

        // Inside Case arm: `let v = add_8(a, a); add_8(add_8(a, a), add_8(v, a))`
        // Accesses `a` 5 times inside a `let`-chain + Case arm, and `b, c, d, e` once in right arm.
        let add8: Elements = "add_8".parse().unwrap();
        let add8_n = ir.jet(add8);
        let drop_carry = ir.drop_(u1_ty.clone(), id8);
        let add8_wrap = |ir: &mut DagIr, x: NodeId, y: NodeId| {
            let p = ir.pair(x, y);
            let s = ir.comp(p, add8_n);
            ir.comp(s, drop_carry)
        };
        let drop_u = |ir: &mut DagIr, x: NodeId| ir.drop_(u_ty.clone(), x);
        let sa_u = drop_u(&mut ir, sa);
        let aa = add8_wrap(&mut ir, sa_u, sa_u);
        let carry_f = ir.drop_(u_ty.clone(), id_f);
        let let_p = ir.pair(aa, carry_f);
        let body_l = {
            let v_s = ir.take(id8, f_ty.clone());
            let a1 = ir.drop_(u8_ty.clone(), sa);
            let s1 = add8_wrap(&mut ir, v_s, a1);
            let s2 = add8_wrap(&mut ir, s1, a1);
            add8_wrap(&mut ir, s2, a1)
        };
        let arm_l = ir.comp(let_p, body_l);

        let arm_r = {
            let sb_u = drop_u(&mut ir, sb);
            let sc_u = drop_u(&mut ir, sc);
            let sd_u = drop_u(&mut ir, sd);
            let se_u = drop_u(&mut ir, se);
            let s1 = add8_wrap(&mut ir, sb_u, sc_u);
            let s2 = add8_wrap(&mut ir, sd_u, se_u);
            add8_wrap(&mut ir, s1, s2)
        };
        let case_n = ir.case(arm_l, arm_r);
        let orig = ir.comp(tag_and_f, case_n);
        let _ = (id1, id_f, ab_ty, abc_ty, abcd_ty);

        let orig_cost = cost_of(&ir, orig);
        let (opt, ch) = run_frame_opt(&mut ir, orig);
        assert!(ch > 0, "expected cross-Case/let Huffman rebalancing to fire");
        assert!(
            cost_of(&ir, opt) < orig_cost,
            "expected cost drop: {orig_cost} -> {}",
            cost_of(&ir, opt)
        );

        let mk_f = |a, b, c, d, e| {
            Value::product(
                Value::product(
                    Value::product(
                        Value::product(Value::u8(a), Value::u8(b)),
                        Value::u8(c),
                    ),
                    Value::u8(d),
                ),
                Value::u8(e),
            )
        };
        for tag in [0u8, 1u8] {
            let inp = Value::product(Value::u1(tag), mk_f(7, 1, 2, 3, 4));
            assert_eq!(eval(&ir, orig, &inp).unwrap(), eval(&ir, opt, &inp).unwrap());
        }
    }

    #[test]
    fn huffman_rebalance_preserves_assertl_failure() {
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let u_ty = FinalType::unit();
        let ab_ty = FinalType::product(u8_ty.clone(), u8_ty.clone());
        let f_ty = FinalType::product(ab_ty.clone(), u8_ty.clone());
        let mut ir = DagIr::new();

        let id1 = ir.iden(FinalType::two_two_n(0).unwrap());
        let f_in = FinalType::product(FinalType::two_two_n(0).unwrap(), f_ty.clone());
        let ea = emit_sel(&mut ir, &f_in, &[true, false, false]).unwrap();
        let eb = emit_sel(&mut ir, &f_in, &[true, false, true]).unwrap();
        let ec = emit_sel(&mut ir, &f_in, &[true, true]).unwrap();
        let p_ab = ir.pair(ea, eb);
        let frame_build = ir.pair(p_ab, ec);
        let cond = ir.take(id1, f_ty.clone());
        let tag_and_f = ir.pair(cond, frame_build);

        let sa = emit_sel(&mut ir, &f_ty, &[false, false]).unwrap();
        let sa_u = ir.drop_(u_ty.clone(), sa);
        let add8: Elements = "add_8".parse().unwrap();
        let add8_n = ir.jet(add8);
        let p1 = ir.pair(sa_u, sa_u);
        let s1 = ir.comp(p1, add8_n);
        let p2 = ir.pair(s1, sa_u);
        let s2 = ir.comp(p2, add8_n);
        let p3 = ir.pair(s2, sa_u);
        let arm_l = ir.comp(p3, add8_n);
        let al = ir.assertl(arm_l, u_ty, simplicity::Cmr::unit());
        let orig = ir.comp(tag_and_f, al);

        let (opt, _ch) = run_frame_opt(&mut ir, orig);
        let mk_f = |a, b, c| Value::product(Value::product(Value::u8(a), Value::u8(b)), Value::u8(c));
        let ok = Value::product(Value::u1(0), mk_f(5, 1, 2));
        let bad = Value::product(Value::u1(1), mk_f(5, 1, 2));
        assert_eq!(eval(&ir, orig, &ok).unwrap(), eval(&ir, opt, &ok).unwrap());
        assert!(eval(&ir, orig, &bad).is_err());
        assert!(eval(&ir, opt, &bad).is_err());
    }
}
