//! Pass 1: Product-Tree Liveness, Environment Narrowing & Unit-Guard Chain Collapse.
//!
//! Directly eliminates `SimplicityHL`'s dominant `comp (pair expr iden) rest` bloat:
//! - Backward demand propagation computes the exact binary-tree mask of live bits.
//! - At every `Comp(f, g)`, dead product subtrees are stripped from `f : A -> B` (keeping
//!   0-bit `Unit` guards for any `may_fail` or `has_witness` subtree!) and `g : B -> C`
//!   is remapped directly to `B'`, eliminating BOTH frame-copy bits AND dead `take`/`drop` steps!
//! - Unit-guard chain collapse merges sequential `s1; s2; ...; r` assertions so `r` is
//!   copied at most ONCE instead of `k` times.
//!
//! Soundness proven in `lean/SimplicityOpt/Rules.lean` (`env_narrow_sound`,
//! `unit_guard_collapse`, `unit_guard_tail_unit`).

use std::collections::HashMap;
use std::sync::Arc;

use simplicity::types::Final as FinalType;

use crate::ir::{DagIr, NodeId, Op};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Demand {
    None,
    All,
    Prod(Box<Demand>, Box<Demand>),
}

impl Demand {
    pub fn prod(l: Demand, r: Demand) -> Demand {
        match (l, r) {
            (Demand::None, Demand::None) => Demand::None,
            (Demand::All, Demand::All) => Demand::All,
            (a, b) => Demand::Prod(Box::new(a), Box::new(b)),
        }
    }

    pub fn join(&self, other: &Demand) -> Demand {
        match (self, other) {
            (Demand::None, x) | (x, Demand::None) => x.clone(),
            (Demand::All, _) | (_, Demand::All) => Demand::All,
            (Demand::Prod(l1, r1), Demand::Prod(l2, r2)) => {
                Demand::prod(l1.join(l2), r1.join(r2))
            }
        }
    }

    /// True if `self` is a proper subset of `All` (i.e. at least one non-trivial field is dead).
    pub fn has_dead(&self, ty: &FinalType) -> bool {
        match self {
            Demand::All => false,
            Demand::None => ty.bit_width() > 0 || !ty.is_unit(),
            Demand::Prod(l, r) => match ty.as_product() {
                Some((lt, rt)) => l.has_dead(lt) || r.has_dead(rt),
                None => false,
            },
        }
    }

    /// Split a demand on `A * B` into `(demand_A, demand_B)`.
    pub fn split_prod(&self) -> (Demand, Demand) {
        match self {
            Demand::None => (Demand::None, Demand::None),
            Demand::All => (Demand::All, Demand::All),
            Demand::Prod(l, r) => ((**l).clone(), (**r).clone()),
        }
    }

    /// Normalize `Demand` against type (if type is `Unit`, collapse to `None`).
    pub fn normalize(self, ty: &FinalType) -> Demand {
        if ty.is_unit() {
            return Demand::None;
        }
        match self {
            Demand::Prod(l, r) => match ty.as_product() {
                Some((lt, rt)) => Demand::prod(l.normalize(lt), r.normalize(rt)),
                None => Demand::All,
            },
            other => other,
        }
    }
}

/// Compute the compacted type obtained by dropping `None`-demanded product subtrees.
pub fn compact_ty(ty: &Arc<FinalType>, d: &Demand) -> Arc<FinalType> {
    match d {
        Demand::All => ty.clone(),
        Demand::None => FinalType::unit(),
        Demand::Prod(l, r) => {
            if let Some((lt, rt)) = ty.as_product() {
                let lc_none = matches!(**l, Demand::None) || lt.is_unit();
                let rc_none = matches!(**r, Demand::None) || rt.is_unit();
                match (lc_none, rc_none) {
                    (true, true) => FinalType::unit(),
                    (false, true) => compact_ty(lt, l),
                    (true, false) => compact_ty(rt, r),
                    (false, false) => FinalType::product(compact_ty(lt, l), compact_ty(rt, r)),
                }
            } else {
                ty.clone()
            }
        }
    }
}

/// Check if `ty` has any `None`-demanded product subtree that saves bits or spine depth.
pub fn saves_anything(ty: &Arc<FinalType>, d: &Demand) -> bool {
    let ct = compact_ty(ty, d);
    ct.bit_width() < ty.bit_width()
        || (ct.is_unit() && !ty.is_unit())
        || !ty_eq(&ct, ty)
}

/// Backward demand propagation (memoized on `(NodeId, Demand)`).
#[derive(Default)]
pub struct DemandCtx {
    memo: HashMap<(NodeId, Demand), Demand>,
}

impl DemandCtx {
    pub fn new() -> Self {
        Self {
            memo: HashMap::new(),
        }
    }

    pub fn demand(&mut self, ir: &DagIr, id: NodeId, out: &Demand) -> Demand {
        let info = ir.get(id);
        let out_norm = out.clone().normalize(&info.tgt);
        let key = (id, out_norm.clone());
        if let Some(res) = self.memo.get(&key) {
            return res.clone();
        }
        // Guard against unbounded memo blowup on massive DAGs: cap depth via Demand::All.
        if self.memo.len() > 250_000 {
            return Demand::All;
        }
        let res = match &info.op {
            Op::Unit | Op::Word(_) | Op::Witness { .. } | Op::Fail(_) => Demand::None,
            Op::Iden => out_norm,
            Op::Jet(_) => {
                if matches!(out_norm, Demand::None) && info.effects.is_droppable() {
                    Demand::None
                } else {
                    Demand::All
                }
            }
            Op::Take(c) => {
                let c = *c;
                let dc = self.demand(ir, c, &out_norm);
                Demand::prod(dc, Demand::None)
            }
            Op::Drop(c) => {
                let c = *c;
                let dc = self.demand(ir, c, &out_norm);
                Demand::prod(Demand::None, dc)
            }
            Op::Pair(l, r) => {
                let (l, r) = (*l, *r);
                let (dl_out, dr_out) = out_norm.split_prod();
                let dl = self.demand(ir, l, &dl_out);
                let dr = self.demand(ir, r, &dr_out);
                dl.join(&dr)
            }
            Op::Comp(l, r) => {
                let (l, r) = (*l, *r);
                let mid = self.demand(ir, r, &out_norm);
                self.demand(ir, l, &mid)
            }
            Op::InjL(c) => {
                let c = *c;
                if matches!(out_norm, Demand::None) && info.effects.is_droppable() {
                    Demand::None
                } else {
                    self.demand(ir, c, &Demand::All)
                }
            }
            Op::InjR(c) => {
                let c = *c;
                if matches!(out_norm, Demand::None) && info.effects.is_droppable() {
                    Demand::None
                } else {
                    self.demand(ir, c, &Demand::All)
                }
            }
            Op::Case(l, r) => {
                let (l, r) = (*l, *r);
                let dl = self.demand(ir, l, &out_norm);
                let dr = self.demand(ir, r, &out_norm);
                let (_la, lc) = dl.split_prod();
                let (_rb, rc) = dr.split_prod();
                // Always keep the sum tag (left side of `(A + B) * C`)!
                Demand::prod(Demand::All, lc.join(&rc))
            }
            Op::AssertL(l, _) => {
                let l = *l;
                let dl = self.demand(ir, l, &out_norm);
                let (_la, lc) = dl.split_prod();
                Demand::prod(Demand::All, lc)
            }
            Op::AssertR(_, r) => {
                let r = *r;
                let dr = self.demand(ir, r, &out_norm);
                let (_rb, rc) = dr.split_prod();
                Demand::prod(Demand::All, rc)
            }
            Op::Disconnect(_, _) => Demand::All,
        };
        let res = res.normalize(&ir.get(id).src);
        self.memo.insert(key, res.clone());
        res
    }
}

/// Build a pure projection selector `ty -> compact(ty, d)` using zero `Comp` frames.
fn emit_proj(ir: &mut DagIr, ty: &Arc<FinalType>, d: &Demand) -> NodeId {
    match d {
        Demand::All => ir.iden(ty.clone()),
        Demand::None => ir.unit(ty.clone()),
        Demand::Prod(l, r) => {
            if let Some((lt, rt)) = ty.as_product() {
                let lc_none = matches!(**l, Demand::None) || lt.is_unit();
                let rc_none = matches!(**r, Demand::None) || rt.is_unit();
                match (lc_none, rc_none) {
                    (true, true) => ir.unit(ty.clone()),
                    (false, true) => {
                        let pl = emit_proj(ir, lt, l);
                        ir.take(pl, rt.clone())
                    }
                    (true, false) => {
                        let pr = emit_proj(ir, rt, r);
                        ir.drop_(lt.clone(), pr)
                    }
                    (false, false) => {
                        let pl = emit_proj(ir, lt, l);
                        let tl = ir.take(pl, rt.clone());
                        let pr = emit_proj(ir, rt, r);
                        let dr = ir.drop_(lt.clone(), pr);
                        ir.pair(tl, dr)
                    }
                }
            } else {
                ir.iden(ty.clone())
            }
        }
    }
}

use crate::passes::{ir_cost as cost_of, ty_eq};

/// Project `node : A -> B` to `node' : A -> compact(B, d)` preserving all failure/witness effects.
/// Returns `None` if projection cannot be constructed cleanly without changing semantics.
pub(crate) fn project_output(
    ir: &mut DagIr,
    node: NodeId,
    d: &Demand,
    memo: &mut HashMap<(NodeId, Demand), Option<NodeId>>,
) -> Option<NodeId> {
    let tgt = ir.get(node).tgt.clone();
    let d_norm = d.clone().normalize(&tgt);
    if !saves_anything(&tgt, &d_norm) {
        return Some(node);
    }
    let key = (node, d_norm.clone());
    if let Some(cached) = memo.get(&key) {
        return *cached;
    }
    // Insert cycle-guard sentinel before recursing so mutually-reachable Comp chains never overflow stack.
    memo.insert(key.clone(), None);
    let info = ir.get(node).clone();
    let expected_tgt = compact_ty(&tgt, &d_norm);
    let out: Option<NodeId> = match d_norm {
        Demand::All => Some(node),
        Demand::None => {
            if info.effects.is_droppable() {
                Some(ir.unit(info.src.clone()))
            } else if info.tgt.is_unit() {
                Some(node)
            } else {
                match info.op {
                    Op::Pair(l, r) => {
                        let le = ir.get(l).effects;
                        let re = ir.get(r).effects;
                        if le.is_droppable() {
                            project_output(ir, r, &Demand::None, memo)
                        } else if re.is_droppable() {
                            project_output(ir, l, &Demand::None, memo)
                        } else {
                            let lp = project_output(ir, l, &Demand::None, memo)?;
                            let rp = project_output(ir, r, &Demand::None, memo)?;
                            let p = ir.pair(lp, rp);
                            let u = ir.unit(ir.get(p).tgt.clone());
                            Some(ir.comp(p, u))
                        }
                    }
                    Op::Take(c) => {
                        let (_, rt) = info.src.as_product().unwrap();
                        let cp = project_output(ir, c, &Demand::None, memo)?;
                        Some(ir.take(cp, rt.clone()))
                    }
                    Op::Drop(c) => {
                        let (lt, _) = info.src.as_product().unwrap();
                        let cp = project_output(ir, c, &Demand::None, memo)?;
                        Some(ir.drop_(lt.clone(), cp))
                    }
                    Op::InjL(c) | Op::InjR(c) => project_output(ir, c, &Demand::None, memo),
                    Op::Comp(l, r) => {
                        if ir.get(r).effects.is_droppable() {
                            project_output(ir, l, &Demand::None, memo)
                        } else {
                            let rp = project_output(ir, r, &Demand::None, memo)?;
                            if ty_eq(&ir.get(l).tgt, &ir.get(rp).src) {
                                Some(ir.comp(l, rp))
                            } else {
                                None
                            }
                        }
                    }
                    Op::Case(l, r) => {
                        let lp = project_output(ir, l, &Demand::None, memo)?;
                        let rp = project_output(ir, r, &Demand::None, memo)?;
                        if ty_eq(&ir.get(lp).tgt, &ir.get(rp).tgt) {
                            Some(ir.case(lp, rp))
                        } else {
                            None
                        }
                    }
                    Op::AssertL(l, cmr) => {
                        let (ab, _) = info.src.as_product().unwrap();
                        let (_, b) = ab.as_sum().unwrap();
                        let lp = project_output(ir, l, &Demand::None, memo)?;
                        Some(ir.assertl(lp, b.clone(), cmr))
                    }
                    Op::AssertR(cmr, r) => {
                        let (ab, _) = info.src.as_product().unwrap();
                        let (a, _) = ab.as_sum().unwrap();
                        let rp = project_output(ir, r, &Demand::None, memo)?;
                        Some(ir.assertr(a.clone(), cmr, rp))
                    }
                    _ => {
                        let u = ir.unit(info.tgt);
                        Some(ir.comp(node, u))
                    }
                }
            }
        }
        Demand::Prod(ref dl, ref dr) => match info.op {
            Op::Pair(l, r) => {
                let (lt, rt) = info.tgt.as_product().unwrap();
                let lc_none = matches!(**dl, Demand::None) || lt.is_unit();
                let rc_none = matches!(**dr, Demand::None) || rt.is_unit();
                match (lc_none, rc_none) {
                    (true, true) => {
                        let le = ir.get(l).effects;
                        let re = ir.get(r).effects;
                        if le.is_droppable() && re.is_droppable() {
                            Some(ir.unit(info.src.clone()))
                        } else if le.is_droppable() {
                            project_output(ir, r, &Demand::None, memo)
                        } else if re.is_droppable() {
                            project_output(ir, l, &Demand::None, memo)
                        } else {
                            let lp = project_output(ir, l, &Demand::None, memo)?;
                            let rp = project_output(ir, r, &Demand::None, memo)?;
                            let p = ir.pair(lp, rp);
                            let u = ir.unit(ir.get(p).tgt.clone());
                            Some(ir.comp(p, u))
                        }
                    }
                    (false, true) => {
                        let lp = project_output(ir, l, dl, memo)?;
                        if ir.get(r).effects.is_droppable() {
                            Some(lp)
                        } else {
                            let rp = project_output(ir, r, &Demand::None, memo)?;
                            let p = ir.pair(lp, rp);
                            let lpt = ir.get(lp).tgt.clone();
                            let id = ir.iden(lpt);
                            let tk = ir.take(id, ir.get(rp).tgt.clone());
                            Some(ir.comp(p, tk))
                        }
                    }
                    (true, false) => {
                        let rp = project_output(ir, r, dr, memo)?;
                        if ir.get(l).effects.is_droppable() {
                            Some(rp)
                        } else {
                            let lp = project_output(ir, l, &Demand::None, memo)?;
                            let p = ir.pair(lp, rp);
                            let rpt = ir.get(rp).tgt.clone();
                            let id = ir.iden(rpt);
                            let drp = ir.drop_(ir.get(lp).tgt.clone(), id);
                            Some(ir.comp(p, drp))
                        }
                    }
                    (false, false) => {
                        let lp = project_output(ir, l, dl, memo)?;
                        let rp = project_output(ir, r, dr, memo)?;
                        Some(ir.pair(lp, rp))
                    }
                }
            }
            Op::Iden => Some(emit_proj(ir, &info.src, &d_norm)),
            Op::Take(c) => {
                let (_, rt) = info.src.as_product().unwrap();
                let cp = project_output(ir, c, &d_norm, memo)?;
                Some(ir.take(cp, rt.clone()))
            }
            Op::Drop(c) => {
                let (lt, _) = info.src.as_product().unwrap();
                let cp = project_output(ir, c, &d_norm, memo)?;
                Some(ir.drop_(lt.clone(), cp))
            }
            Op::Comp(l, r) => {
                let rp = project_output(ir, r, &d_norm, memo)?;
                if ty_eq(&ir.get(l).tgt, &ir.get(rp).src) {
                    Some(ir.comp(l, rp))
                } else {
                    None
                }
            }
            Op::Case(l, r) => {
                let lp = project_output(ir, l, &d_norm, memo)?;
                let rp = project_output(ir, r, &d_norm, memo)?;
                if ty_eq(&ir.get(lp).tgt, &ir.get(rp).tgt) {
                    Some(ir.case(lp, rp))
                } else {
                    None
                }
            }
            Op::AssertL(l, cmr) => {
                let (ab, _) = info.src.as_product().unwrap();
                let (_, b) = ab.as_sum().unwrap();
                let lp = project_output(ir, l, &d_norm, memo)?;
                Some(ir.assertl(lp, b.clone(), cmr))
            }
            Op::AssertR(cmr, r) => {
                let (ab, _) = info.src.as_product().unwrap();
                let (a, _) = ab.as_sum().unwrap();
                let rp = project_output(ir, r, &d_norm, memo)?;
                Some(ir.assertr(a.clone(), cmr, rp))
            }
            _ => {
                let p = emit_proj(ir, &info.tgt, &d_norm);
                Some(ir.comp(node, p))
            }
        },
    };
    let checked = out.filter(|&id| ty_eq(&ir.get(id).src, &info.src) && ty_eq(&ir.get(id).tgt, &expected_tgt));
    memo.insert(key, checked);
    checked
}

/// Remap `node : A -> C` to `node' : compact(A, d) -> C` given `demand(node, All) ⊆ d`.
/// Strictly checks `src == compact(A, d)` and `tgt == C` at every step; returns `None` to bail out cleanly.
pub(crate) fn remap_input(
    ir: &mut DagIr,
    node: NodeId,
    d: &Demand,
    memo: &mut HashMap<(NodeId, Demand), Option<NodeId>>,
    arm_memo: &mut HashMap<(NodeId, Demand), Option<NodeId>>,
) -> Option<NodeId> {
    let src = ir.get(node).src.clone();
    let orig_tgt = ir.get(node).tgt.clone();
    let d_norm = d.clone().normalize(&src);
    if !saves_anything(&src, &d_norm) {
        return Some(node);
    }
    let key = (node, d_norm.clone());
    if let Some(cached) = memo.get(&key) {
        return *cached;
    }
    // Insert cycle-guard sentinel before recursing so mutually-reachable Comp chains never overflow stack.
    memo.insert(key.clone(), None);
    let info = ir.get(node).clone();
    let new_src = compact_ty(&src, &d_norm);
    let out: Option<NodeId> = match info.op {
        Op::Unit => Some(ir.unit(new_src.clone())),
        Op::Witness { id, name, value } => {
            Some(ir.witness_with_id_named(id, new_src.clone(), info.tgt.clone(), name, value))
        }
        Op::Fail(e) => Some(ir.fail(new_src.clone(), info.tgt, e)),
        Op::Iden => {
            // Only valid if target also matches new_src (never silently change output type!).
            if ty_eq(&new_src, &orig_tgt) {
                Some(ir.iden(new_src.clone()))
            } else {
                None
            }
        }
        Op::Word(w) => {
            if new_src.is_unit() {
                Some(ir.word(w))
            } else {
                None
            }
        }
        Op::Take(c) => {
            let (lt, rt) = src.as_product().unwrap();
            let (dl, dr) = d_norm.split_prod();
            let dl_n = dl.normalize(lt);
            let dr_n = dr.normalize(rt);
            let cp = remap_input(ir, c, &dl_n, memo, arm_memo)?;
            if matches!(dr_n, Demand::None) || rt.is_unit() {
                Some(cp)
            } else {
                let r_compact = compact_ty(rt, &dr_n);
                Some(ir.take(cp, r_compact))
            }
        }
        Op::Drop(c) => {
            let (lt, rt) = src.as_product().unwrap();
            let (dl, dr) = d_norm.split_prod();
            let dl_n = dl.normalize(lt);
            let dr_n = dr.normalize(rt);
            let cp = remap_input(ir, c, &dr_n, memo, arm_memo)?;
            if matches!(dl_n, Demand::None) || lt.is_unit() {
                Some(cp)
            } else {
                let l_compact = compact_ty(lt, &dl_n);
                Some(ir.drop_(l_compact, cp))
            }
        }
        Op::Pair(l, r) => {
            let lp = remap_input(ir, l, &d_norm, memo, arm_memo)?;
            let rp = remap_input(ir, r, &d_norm, memo, arm_memo)?;
            if ty_eq(&ir.get(lp).src, &ir.get(rp).src) {
                Some(ir.pair(lp, rp))
            } else {
                None
            }
        }
        Op::Comp(l, r) => {
            // Standard case: remap `l` directly.
            if let Some(lp) = remap_input(ir, l, &d_norm, memo, arm_memo) {
                if ty_eq(&ir.get(lp).tgt, &ir.get(r).src) {
                    let res = Some(ir.comp(lp, r)).filter(|&id| {
                        ty_eq(&ir.get(id).src, &new_src) && ty_eq(&ir.get(id).tgt, &orig_tgt)
                    });
                    if res.is_some() {
                        memo.insert(key, res);
                        return res;
                    }
                }
            }
            // Key unlock for SimplicityHL `let`/`match` frames (`comp (pair expr iden) rest`):
            // Push narrowed `d_norm` through `l`'s live output projection `mid_d = demand(r, All)`.
            let mut local_dctx = DemandCtx::new();
            let mid_d = local_dctx.demand(ir, r, &Demand::All);
            let mid_ty = ir.get(l).tgt.clone();
            if saves_anything(&mid_ty, &mid_d)
                && !matches!(ir.get(r).op, Op::Unit)
                && !matches!(ir.get(l).op, Op::Unit)
            {
                let mut p_memo = HashMap::new();
                if let (Some(l_p), Some(r_p)) = (
                    project_output(ir, l, &mid_d, &mut p_memo),
                    remap_input(ir, r, &mid_d, memo, arm_memo),
                ) {
                    if l_p != l {
                        if let Some(lp2) = remap_input(ir, l_p, &d_norm, memo, arm_memo) {
                            if ty_eq(&ir.get(lp2).tgt, &ir.get(r_p).src) {
                                let res = Some(ir.comp(lp2, r_p)).filter(|&id| {
                                    ty_eq(&ir.get(id).src, &new_src)
                                        && ty_eq(&ir.get(id).tgt, &orig_tgt)
                                });
                                if res.is_some() {
                                    memo.insert(key, res);
                                    return res;
                                }
                            }
                        }
                    }
                }
            }
            if matches!(ir.get(r).op, Op::Unit) && ir.get(l).tgt.bit_width() > 0 {
                let mut p_memo = HashMap::new();
                if let Some(l_p) = project_output(ir, l, &Demand::None, &mut p_memo) {
                    if l_p != node && ir.get(l_p).tgt.is_unit() {
                        if let Some(lp2) = remap_input(ir, l_p, &d_norm, memo, arm_memo) {
                            let res = Some(lp2).filter(|&id| {
                                ty_eq(&ir.get(id).src, &new_src)
                                    && ty_eq(&ir.get(id).tgt, &orig_tgt)
                            });
                            if res.is_some() {
                                memo.insert(key, res);
                                return res;
                            }
                        }
                    }
                }
            }
            None
        }
        Op::InjL(c) => {
            let (_, rt) = info.tgt.as_sum().unwrap();
            let cp = remap_input(ir, c, &d_norm, memo, arm_memo)?;
            Some(ir.injl(cp, rt.clone()))
        }
        Op::InjR(c) => {
            let (lt, _) = info.tgt.as_sum().unwrap();
            let cp = remap_input(ir, c, &d_norm, memo, arm_memo)?;
            Some(ir.injr(lt.clone(), cp))
        }
        Op::Case(l, r) => {
            let (ab, c_ty) = src.as_product().unwrap();
            let (a_ty, b_ty) = ab.as_sum().unwrap();
            let (_dab, dc) = d_norm.split_prod();
            let dc_n = dc.normalize(c_ty);
            let lp = remap_case_arm(ir, l, a_ty, c_ty, &dc_n, memo, arm_memo)?;
            let rp = remap_case_arm(ir, r, b_ty, c_ty, &dc_n, memo, arm_memo)?;
            let (la, lc) = ir.get(lp).src.as_product()?;
            let (rb, rc) = ir.get(rp).src.as_product()?;
            if ty_eq(la, a_ty) && ty_eq(rb, b_ty) && ty_eq(lc, rc) {
                let c_node = ir.case(lp, rp);
                if matches!(dc_n, Demand::None) && !c_ty.is_unit() {
                    let id_ab = ir.iden(ab.clone());
                    let u_ab = ir.unit(ab.clone());
                    let p = ir.pair(id_ab, u_ab);
                    Some(ir.comp(p, c_node))
                } else {
                    Some(c_node)
                }
            } else {
                None
            }
        }
        Op::AssertL(l, cmr) => {
            let (ab, c_ty) = src.as_product().unwrap();
            let (a_ty, b_ty) = ab.as_sum().unwrap();
            let (_dab, dc) = d_norm.split_prod();
            let dc_n = dc.normalize(c_ty);
            let lp = remap_case_arm(ir, l, a_ty, c_ty, &dc_n, memo, arm_memo)?;
            let (la, _) = ir.get(lp).src.as_product()?;
            if ty_eq(la, a_ty) {
                let a_node = ir.assertl(lp, b_ty.clone(), cmr);
                if matches!(dc_n, Demand::None) && !c_ty.is_unit() {
                    let id_ab = ir.iden(ab.clone());
                    let u_ab = ir.unit(ab.clone());
                    let p = ir.pair(id_ab, u_ab);
                    Some(ir.comp(p, a_node))
                } else {
                    Some(a_node)
                }
            } else {
                None
            }
        }
        Op::AssertR(cmr, r) => {
            let (ab, c_ty) = src.as_product().unwrap();
            let (a_ty, b_ty) = ab.as_sum().unwrap();
            let (_dab, dc) = d_norm.split_prod();
            let dc_n = dc.normalize(c_ty);
            let rp = remap_case_arm(ir, r, b_ty, c_ty, &dc_n, memo, arm_memo)?;
            let (rb, _) = ir.get(rp).src.as_product()?;
            if ty_eq(rb, b_ty) {
                let a_node = ir.assertr(a_ty.clone(), cmr, rp);
                if matches!(dc_n, Demand::None) && !c_ty.is_unit() {
                    let id_ab = ir.iden(ab.clone());
                    let u_ab = ir.unit(ab.clone());
                    let p = ir.pair(id_ab, u_ab);
                    Some(ir.comp(p, a_node))
                } else {
                    Some(a_node)
                }
            } else {
                None
            }
        }
        Op::Jet(_) | Op::Disconnect(_, _) => None,
    };
    let checked = out.filter(|&id| ty_eq(&ir.get(id).src, &new_src) && ty_eq(&ir.get(id).tgt, &orig_tgt));
    memo.insert(key, checked);
    checked
}

/// Remap a `Case` / `AssertL` / `AssertR` arm `arm : A * C -> D` to
/// `arm' : A * compact(C, dc) -> D`, strictly preserving the left slot `A` even when `A = Unit`.
fn remap_case_arm(
    ir: &mut DagIr,
    arm: NodeId,
    a_ty: &Arc<FinalType>,
    c_ty: &Arc<FinalType>,
    dc: &Demand,
    memo: &mut HashMap<(NodeId, Demand), Option<NodeId>>,
    arm_memo: &mut HashMap<(NodeId, Demand), Option<NodeId>>,
) -> Option<NodeId> {
    let dc_n = dc.clone().normalize(c_ty);
    if !saves_anything(c_ty, &dc_n) {
        return Some(arm);
    }
    let key = (arm, dc_n.clone());
    if let Some(cached) = arm_memo.get(&key) {
        return *cached;
    }
    arm_memo.insert(key.clone(), None);

    let info = ir.get(arm).clone();
    let c_compact = compact_ty(c_ty, &dc_n);
    let expected_src = FinalType::product(a_ty.clone(), c_compact.clone());
    let out = match info.op {
        Op::Unit => Some(ir.unit(expected_src.clone())),
        Op::Witness { id, name, value } => {
            Some(ir.witness_with_id_named(id, expected_src.clone(), info.tgt.clone(), name, value))
        }
        Op::Fail(e) => Some(ir.fail(expected_src.clone(), info.tgt.clone(), e)),
        Op::Iden => None,
        Op::Word(_) => None,
        Op::Take(c) => {
            // Left slot `A` is preserved verbatim!
            Some(ir.take(c, c_compact.clone()))
        }
        Op::Drop(c) => {
            // Right slot `C` is narrowed via `remap_input`!
            let cp = remap_input(ir, c, &dc_n, memo, arm_memo)?;
            if ty_eq(&ir.get(cp).src, &c_compact) {
                Some(ir.drop_(a_ty.clone(), cp))
            } else {
                None
            }
        }
        Op::Pair(l, r) => {
            let lp = remap_case_arm(ir, l, a_ty, c_ty, &dc_n, memo, arm_memo)?;
            let rp = remap_case_arm(ir, r, a_ty, c_ty, &dc_n, memo, arm_memo)?;
            if ty_eq(&ir.get(lp).src, &ir.get(rp).src) {
                Some(ir.pair(lp, rp))
            } else {
                None
            }
        }
        Op::Comp(l, r) => {
            if let Some(lp) = remap_case_arm(ir, l, a_ty, c_ty, &dc_n, memo, arm_memo) {
                if ty_eq(&ir.get(lp).tgt, &ir.get(r).src) {
                    let res = Some(ir.comp(lp, r)).filter(|&id| {
                        ty_eq(&ir.get(id).src, &expected_src) && ty_eq(&ir.get(id).tgt, &info.tgt)
                    });
                    if res.is_some() {
                        arm_memo.insert(key, res);
                        return res;
                    }
                }
            }
            let mut local_dctx = DemandCtx::new();
            let mid_d = local_dctx.demand(ir, r, &Demand::All);
            let mid_ty = ir.get(l).tgt.clone();
            if saves_anything(&mid_ty, &mid_d)
                && !matches!(ir.get(r).op, Op::Unit)
                && !matches!(ir.get(l).op, Op::Unit)
            {
                let mut p_memo = HashMap::new();
                if let (Some(l_p), Some(r_p)) = (
                    project_output(ir, l, &mid_d, &mut p_memo),
                    remap_input(ir, r, &mid_d, memo, arm_memo),
                ) {
                    if l_p != l {
                        if let Some(lp2) = remap_case_arm(ir, l_p, a_ty, c_ty, &dc_n, memo, arm_memo) {
                            if ty_eq(&ir.get(lp2).tgt, &ir.get(r_p).src) {
                                let res = Some(ir.comp(lp2, r_p)).filter(|&id| {
                                    ty_eq(&ir.get(id).src, &expected_src)
                                        && ty_eq(&ir.get(id).tgt, &info.tgt)
                                });
                                if res.is_some() {
                                    arm_memo.insert(key, res);
                                    return res;
                                }
                            }
                        }
                    }
                }
            }
            if matches!(ir.get(r).op, Op::Unit) && ir.get(l).tgt.bit_width() > 0 {
                let mut p_memo = HashMap::new();
                if let Some(l_p) = project_output(ir, l, &Demand::None, &mut p_memo) {
                    if l_p != arm && ir.get(l_p).tgt.is_unit() {
                        if let Some(lp2) =
                            remap_case_arm(ir, l_p, a_ty, c_ty, &dc_n, memo, arm_memo)
                        {
                            let res = Some(lp2).filter(|&id| {
                                ty_eq(&ir.get(id).src, &expected_src)
                                    && ty_eq(&ir.get(id).tgt, &info.tgt)
                            });
                            if res.is_some() {
                                arm_memo.insert(key, res);
                                return res;
                            }
                        }
                    }
                }
            }
            None
        }
        Op::InjL(c) => {
            let (_, rt) = info.tgt.as_sum().unwrap();
            let cp = remap_case_arm(ir, c, a_ty, c_ty, &dc_n, memo, arm_memo)?;
            Some(ir.injl(cp, rt.clone()))
        }
        Op::InjR(c) => {
            let (lt, _) = info.tgt.as_sum().unwrap();
            let cp = remap_case_arm(ir, c, a_ty, c_ty, &dc_n, memo, arm_memo)?;
            Some(ir.injr(lt.clone(), cp))
        }
        Op::Case(ll, lr) => {
            let (a1, a2) = a_ty.as_sum()?;
            let lp = remap_case_arm(ir, ll, a1, c_ty, &dc_n, memo, arm_memo)?;
            let rp = remap_case_arm(ir, lr, a2, c_ty, &dc_n, memo, arm_memo)?;
            let (la, lc) = ir.get(lp).src.as_product()?;
            let (rb, rc) = ir.get(rp).src.as_product()?;
            if ty_eq(la, a1) && ty_eq(rb, a2) && ty_eq(lc, rc) {
                Some(ir.case(lp, rp))
            } else {
                None
            }
        }
        Op::AssertL(ll, cmr) => {
            let (a1, a2) = a_ty.as_sum()?;
            let lp = remap_case_arm(ir, ll, a1, c_ty, &dc_n, memo, arm_memo)?;
            let (la, _) = ir.get(lp).src.as_product()?;
            if ty_eq(la, a1) {
                Some(ir.assertl(lp, a2.clone(), cmr))
            } else {
                None
            }
        }
        Op::AssertR(cmr, lr) => {
            let (a1, a2) = a_ty.as_sum()?;
            let rp = remap_case_arm(ir, lr, a2, c_ty, &dc_n, memo, arm_memo)?;
            let (rb, _) = ir.get(rp).src.as_product()?;
            if ty_eq(rb, a2) {
                Some(ir.assertr(a1.clone(), cmr, rp))
            } else {
                None
            }
        }
        _ => None,
    };
    let checked = out.filter(|&id| ty_eq(&ir.get(id).src, &expected_src) && ty_eq(&ir.get(id).tgt, &info.tgt));
    arm_memo.insert(key, checked);
    checked
}

/// Top-down environment narrowing pass + unit-guard chain collapse.
pub fn run_env_narrow(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
    let mut dctx = DemandCtx::new();
    let mut proj_memo: HashMap<(NodeId, Demand), Option<NodeId>> = HashMap::new();
    let mut remap_memo: HashMap<(NodeId, Demand), Option<NodeId>> = HashMap::new();
    let mut arm_memo: HashMap<(NodeId, Demand), Option<NodeId>> = HashMap::new();
    let mut narrow_memo: HashMap<NodeId, NodeId> = HashMap::new();
    let mut changes = 0usize;

    let order = ir.post_order(root);
    for id in order {
        let info = ir.get(id).clone();
        let rebuilt = match info.op {
            Op::Comp(l, r) => {
                let l = *narrow_memo.get(&l).unwrap_or(&l);
                let r = *narrow_memo.get(&r).unwrap_or(&r);

                // First: Unit-guard chain collapse
                if let Some(collapsed) = try_collapse_unit_guard(ir, l, r) {
                    changes += 1;
                    collapsed
                } else {
                    // Second: exact comp-boundary demand narrowing (also preserving Unit*C Case tags!)
                    let mid_d = dctx.demand(ir, r, &Demand::All);
                    let mid_ty = ir.get(l).tgt.clone();
                    let narrowed_case = try_narrow_case_boundary(ir, l, r, &mut dctx, &mut proj_memo, &mut remap_memo, &mut arm_memo);
                    if let Some(nc) = narrowed_case {
                        let orig_node = ir.comp(l, r);
                        if cost_of(ir, nc) < cost_of(ir, orig_node) {
                            changes += 1;
                            nc
                        } else {
                            orig_node
                        }
                    } else if matches!(ir.get(r).op, Op::Unit) && ir.get(l).tgt.bit_width() > 0 {
                        let orig_node = ir.comp(l, r);
                        if let Some(l_p) = project_output(ir, l, &Demand::None, &mut proj_memo) {
                            if ty_eq(&ir.get(l_p).src, &ir.get(orig_node).src)
                                && ir.get(l_p).tgt.is_unit()
                                && cost_of(ir, l_p) < cost_of(ir, orig_node)
                            {
                                changes += 1;
                                l_p
                            } else {
                                orig_node
                            }
                        } else {
                            orig_node
                        }
                    } else if saves_anything(&mid_ty, &mid_d)
                        && !matches!(ir.get(r).op, Op::Unit)
                        && !matches!(ir.get(l).op, Op::Unit)
                    {
                        let orig_node = ir.comp(l, r);
                        if let (Some(l_p), Some(r_p)) = (
                            project_output(ir, l, &mid_d, &mut proj_memo),
                            remap_input(ir, r, &mid_d, &mut remap_memo, &mut arm_memo),
                        ) {
                            if ty_eq(&ir.get(l_p).tgt, &ir.get(r_p).src) {
                                let cand = ir.comp(l_p, r_p);
                                if cost_of(ir, cand) <= cost_of(ir, orig_node)
                                    && (cost_of(ir, cand) < cost_of(ir, orig_node)
                                        || ir.get(l_p).tgt.bit_width() < mid_ty.bit_width())
                                {
                                    changes += 1;
                                    cand
                                } else {
                                    orig_node
                                }
                            } else {
                                orig_node
                            }
                        } else {
                            orig_node
                        }
                    } else {
                        ir.comp(l, r)
                    }
                }
            }
            Op::Pair(l, r) => {
                let l = *narrow_memo.get(&l).unwrap_or(&l);
                let r = *narrow_memo.get(&r).unwrap_or(&r);
                ir.pair(l, r)
            }
            Op::Case(l, r) => {
                let l = *narrow_memo.get(&l).unwrap_or(&l);
                let r = *narrow_memo.get(&r).unwrap_or(&r);
                ir.case(l, r)
            }
            Op::InjL(c) => {
                let c = *narrow_memo.get(&c).unwrap_or(&c);
                let (_, rt) = info.tgt.as_sum().unwrap();
                ir.injl(c, rt.clone())
            }
            Op::InjR(c) => {
                let c = *narrow_memo.get(&c).unwrap_or(&c);
                let (lt, _) = info.tgt.as_sum().unwrap();
                ir.injr(lt.clone(), c)
            }
            Op::Take(c) => {
                let c = *narrow_memo.get(&c).unwrap_or(&c);
                let (_, rt) = info.src.as_product().unwrap();
                ir.take(c, rt.clone())
            }
            Op::Drop(c) => {
                let c = *narrow_memo.get(&c).unwrap_or(&c);
                let (lt, _) = info.src.as_product().unwrap();
                ir.drop_(lt.clone(), c)
            }
            Op::AssertL(l, cmr) => {
                let l = *narrow_memo.get(&l).unwrap_or(&l);
                let (ab, _) = info.src.as_product().unwrap();
                let (_, b) = ab.as_sum().unwrap();
                ir.assertl(l, b.clone(), cmr)
            }
            Op::AssertR(cmr, r) => {
                let r = *narrow_memo.get(&r).unwrap_or(&r);
                let (ab, _) = info.src.as_product().unwrap();
                let (a, _) = ab.as_sum().unwrap();
                ir.assertr(a.clone(), cmr, r)
            }
            Op::Disconnect(l, r) => {
                let l = *narrow_memo.get(&l).unwrap_or(&l);
                let r = *narrow_memo.get(&r).unwrap_or(&r);
                ir.disconnect(l, r)
            }
            _ => id,
        };
        narrow_memo.insert(id, rebuilt);
    }

    (*narrow_memo.get(&root).unwrap_or(&root), changes)
}

fn try_narrow_case_boundary(
    ir: &mut DagIr,
    l: NodeId,
    r: NodeId,
    dctx: &mut DemandCtx,
    proj_memo: &mut HashMap<(NodeId, Demand), Option<NodeId>>,
    remap_memo: &mut HashMap<(NodeId, Demand), Option<NodeId>>,
    arm_memo: &mut HashMap<(NodeId, Demand), Option<NodeId>>,
) -> Option<NodeId> {
    let mid_ty = ir.get(l).tgt.clone();
    let (ab_ty, c_ty) = mid_ty.as_product()?;
    let (a_ty, b_ty) = ab_ty.as_sum()?;
    let r_op = ir.get(r).op.clone();
    let dc = match r_op {
        Op::Case(cl, cr) => {
            let dl = dctx.demand(ir, cl, &Demand::All);
            let dr = dctx.demand(ir, cr, &Demand::All);
            let (_, lc) = dl.split_prod();
            let (_, rc) = dr.split_prod();
            lc.join(&rc).normalize(c_ty)
        }
        Op::AssertL(cl, _) => {
            let dl = dctx.demand(ir, cl, &Demand::All);
            let (_, lc) = dl.split_prod();
            lc.normalize(c_ty)
        }
        Op::AssertR(_, cr) => {
            let dr = dctx.demand(ir, cr, &Demand::All);
            let (_, rc) = dr.split_prod();
            rc.normalize(c_ty)
        }
        _ => return None,
    };
    if !saves_anything(c_ty, &dc) {
        return None;
    }
    let c_compact = compact_ty(c_ty, &dc);
    let new_l_d = Demand::prod(Demand::All, dc.clone());
    // Project `l : X -> (A + B) * C` onto `X -> (A + B) * c_compact`.
    let l_p = match ir.get(l).op.clone() {
        Op::Pair(ls, lc_node) => {
            let lc_p = project_output(ir, lc_node, &dc, proj_memo)?;
            let pair_p = ir.pair(ls, lc_p);
            if ty_eq(&ir.get(pair_p).tgt, &FinalType::product(ab_ty.clone(), c_compact.clone())) {
                pair_p
            } else {
                return None;
            }
        }
        _ => {
            let p = emit_proj(ir, &mid_ty, &new_l_d);
            ir.comp(l, p)
        }
    };
    let r_p = match r_op {
        Op::Case(cl, cr) => {
            let cl_p = remap_case_arm(ir, cl, a_ty, c_ty, &dc, remap_memo, arm_memo)?;
            let cr_p = remap_case_arm(ir, cr, b_ty, c_ty, &dc, remap_memo, arm_memo)?;
            let (la, lc2) = ir.get(cl_p).src.as_product()?;
            let (rb, rc2) = ir.get(cr_p).src.as_product()?;
            if !ty_eq(la, a_ty) || !ty_eq(rb, b_ty) || !ty_eq(lc2, rc2) || !ty_eq(lc2, &c_compact) {
                return None;
            }
            ir.case(cl_p, cr_p)
        }
        Op::AssertL(cl, cmr) => {
            let cl_p = remap_case_arm(ir, cl, a_ty, c_ty, &dc, remap_memo, arm_memo)?;
            let (la, lc2) = ir.get(cl_p).src.as_product()?;
            if !ty_eq(la, a_ty) || !ty_eq(lc2, &c_compact) {
                return None;
            }
            ir.assertl(cl_p, b_ty.clone(), cmr)
        }
        Op::AssertR(cmr, cr) => {
            let cr_p = remap_case_arm(ir, cr, b_ty, c_ty, &dc, remap_memo, arm_memo)?;
            let (rb, rc2) = ir.get(cr_p).src.as_product()?;
            if !ty_eq(rb, b_ty) || !ty_eq(rc2, &c_compact) {
                return None;
            }
            ir.assertr(a_ty.clone(), cmr, cr_p)
        }
        _ => return None,
    };
    if !ty_eq(&ir.get(l_p).tgt, &ir.get(r_p).src) {
        return None;
    }
    Some(ir.comp(l_p, r_p))
}

fn try_collapse_unit_guard(ir: &mut DagIr, l: NodeId, r: NodeId) -> Option<NodeId> {
    // Flatten nested `Unit`-guard pair trees: `comp (pair (comp p1 unit) b) unit` and symmetric.
    if matches!(ir.get(r).op, Op::Unit) {
        if let Op::Pair(a, b) = ir.get(l).op {
            if let Op::Comp(p1, u) = ir.get(a).op {
                if matches!(ir.get(u).op, Op::Unit) && ir.get(p1).tgt.bit_width() == 0 {
                    let p = ir.pair(p1, b);
                    let u_new = ir.unit(ir.get(p).tgt.clone());
                    return Some(ir.comp(p, u_new));
                }
            }
            if let Op::Comp(p2, u) = ir.get(b).op {
                if matches!(ir.get(u).op, Op::Unit) && ir.get(p2).tgt.bit_width() == 0 {
                    let p = ir.pair(a, p2);
                    let u_new = ir.unit(ir.get(p).tgt.clone());
                    return Some(ir.comp(p, u_new));
                }
            }
        }
        return None;
    }
    // Pattern: comp (pair e1 inner) (drop iden)
    let Op::Drop(dr_c) = ir.get(r).op else {
        return None;
    };
    if !matches!(ir.get(dr_c).op, Op::Iden) {
        return None;
    }
    let Op::Pair(e1, inner) = ir.get(l).op else {
        return None;
    };
    if ir.get(e1).tgt.bit_width() > 0 {
        return None;
    }
    // Nested left guard stripping: `comp (pair (comp p1 unit) inner) (drop iden)`.
    if let Op::Comp(p1, u) = ir.get(e1).op {
        if matches!(ir.get(u).op, Op::Unit) && ir.get(p1).tgt.bit_width() == 0 {
            let p = ir.pair(p1, inner);
            let id_r = ir.iden(ir.get(inner).tgt.clone());
            let dr_new = ir.drop_(ir.get(p1).tgt.clone(), id_r);
            return Some(ir.comp(p, dr_new));
        }
    }
    // Tail case: inner : A -> 1 => comp (pair e1 inner) unit
    if ir.get(inner).tgt.is_unit() {
        // Only if r isn't already unit (here r is drop iden, so replacing with unit saves 100 mWU!).
        let u = ir.unit(ir.get(l).tgt.clone());
        return Some(ir.comp(l, u));
    }
    // Chain case: inner = comp (pair e2 rest) (drop iden) where e2 has 0-bit target
    if let Op::Comp(in_l, in_r) = ir.get(inner).op {
        if let Op::Drop(in_dr_c) = ir.get(in_r).op {
            if matches!(ir.get(in_dr_c).op, Op::Iden) {
                if let Op::Pair(e2, rest) = ir.get(in_l).op {
                    if ir.get(e2).tgt.bit_width() == 0 {
                        let e12 = ir.pair(e1, e2);
                        let p = ir.pair(e12, rest);
                        let rest_ty = ir.get(rest).tgt.clone();
                        let id_r = ir.iden(rest_ty);
                        let dr_new = ir.drop_(ir.get(e12).tgt.clone(), id_r);
                        return Some(ir.comp(p, dr_new));
                    }
                }
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use simplicity::bit_machine::BitMachine;
    use simplicity::Value;

    fn eval(ir: &DagIr, root: NodeId, inp: &Value) -> Result<Value, String> {
        let redeem = ir.to_redeem(root)?;
        let env = simplicityhl::dummy_env::dummy();
        let mut mac = BitMachine::for_program(&redeem).map_err(|e| e.to_string())?;
        mac.input(inp).map_err(|e| e.to_string())?;
        mac.exec(&redeem, &env).map_err(|e| e.to_string())
    }

    #[test]
    fn env_narrow_remaps_bool_case_dropping_wide_dead_slot() {
        let u_ty = FinalType::unit();
        let bit_ty = FinalType::two_two_n(0).unwrap();
        let u256_ty = FinalType::two_two_n(8).unwrap();
        let u32_ty = FinalType::two_two_n(5).unwrap();
        let c_ty = FinalType::product(u256_ty.clone(), u32_ty.clone());
        let src_ty = FinalType::product(bit_ty.clone(), c_ty.clone());

        let mut ir = DagIr::new();
        let id_u32 = ir.iden(u32_ty.clone());
        let dr_u32 = ir.drop_(u256_ty.clone(), id_u32);
        let val_u32 = ir.drop_(u_ty.clone(), dr_u32);
        let arm_src = FinalType::product(u_ty.clone(), c_ty.clone());
        let u_arm = ir.unit(arm_src.clone());
        let false_bit = ir.injl(u_arm, u_ty.clone());
        let l_arm = ir.pair(false_bit, val_u32);
        let c_one = ir.const_word(arm_src, Value::u32(1).to_word().unwrap());
        let add_p = ir.pair(val_u32, c_one);
        let add_j: simplicity::jet::Elements = "add_32".parse().unwrap();
        let add_n = ir.jet(add_j);
        let r_arm = ir.comp(add_p, add_n);
        let case_n = ir.case(l_arm, r_arm);

        let id_bit = ir.iden(bit_ty.clone());
        let tk_bit = ir.take(id_bit, c_ty.clone());
        let id_c = ir.iden(c_ty.clone());
        let dr_c = ir.drop_(bit_ty, id_c);
        let p_in = ir.pair(tk_bit, dr_c);
        let orig = ir.comp(p_in, case_n);
        let _ = src_ty;

        let orig_cost = cost_of(&ir, orig);
        let (opt, ch) = run_env_narrow(&mut ir, orig);
        assert!(ch > 0, "expected env_narrow to drop wide u256 inside bool Case");
        assert!(
            cost_of(&ir, opt) < orig_cost,
            "expected cost drop: {orig_cost} -> {}",
            cost_of(&ir, opt)
        );

        let f_inp = Value::product(
            Value::left(Value::unit(), u_ty.clone()),
            Value::product(Value::u256([0xaa; 32]), Value::u32(41)),
        );
        let t_inp = Value::product(
            Value::right(u_ty, Value::unit()),
            Value::product(Value::u256([0xbb; 32]), Value::u32(41)),
        );
        assert_eq!(eval(&ir, orig, &f_inp).unwrap(), eval(&ir, opt, &f_inp).unwrap());
        assert_eq!(eval(&ir, orig, &t_inp).unwrap(), eval(&ir, opt, &t_inp).unwrap());
        assert_eq!(
            eval(&ir, opt, &t_inp).unwrap(),
            Value::product(Value::left(Value::unit(), FinalType::unit()), Value::u32(42))
        );
    }

    #[test]
    fn env_narrow_comp_unit_strips_wide_passthrough_guard_chain() {
        let u256_ty = FinalType::two_two_n(8).unwrap();
        let bit_ty = FinalType::two_two_n(0).unwrap();
        let mut ir = DagIr::new();
        let id_u256 = ir.iden(u256_ty.clone());
        let zero_u256 = ir.const_word(u256_ty.clone(), Value::u256([0; 32]).to_word().unwrap());
        let eq_p = ir.pair(id_u256, zero_u256);
        let eq_n = ir.jet("eq_256".parse().unwrap());
        let cond = ir.comp(eq_p, eq_n);
        let verify_n = ir.jet("verify".parse().unwrap());
        let guard = ir.comp(cond, verify_n);

        // `Comp(Comp(Pair(guard, id_u256), Drop(id_u256)), Unit)`
        let p = ir.pair(guard, id_u256);
        let dr = ir.drop_(FinalType::unit(), id_u256);
        let inner = ir.comp(p, dr);
        let top_u = ir.unit(u256_ty.clone());
        let orig = ir.comp(inner, top_u);
        let _ = bit_ty;

        let orig_cost = cost_of(&ir, orig);
        let (opt, ch) = run_env_narrow(&mut ir, orig);
        assert!(ch > 0, "expected env_narrow to strip wide passthrough under Comp(_, Unit)");
        assert!(
            cost_of(&ir, opt) < orig_cost,
            "expected cost drop: {orig_cost} -> {}",
            cost_of(&ir, opt)
        );
        let ok_v = Value::u256([0; 32]);
        let bad_v = Value::u256([1; 32]);
        assert_eq!(eval(&ir, orig, &ok_v).unwrap(), Value::unit());
        assert_eq!(eval(&ir, opt, &ok_v).unwrap(), Value::unit());
        assert!(eval(&ir, orig, &bad_v).is_err());
        assert!(eval(&ir, opt, &bad_v).is_err());
    }

    #[test]
    fn env_narrow_flattens_nested_unit_guard_pair_tree() {
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let mut ir = DagIr::new();
        let verify_n = ir.jet("verify".parse().unwrap());
        let mk_guard = |ir: &mut DagIr, val: u8| {
            let id = ir.iden(u8_ty.clone());
            let c = ir.const_word(u8_ty.clone(), Value::u8(val).to_word().unwrap());
            let p = ir.pair(id, c);
            let eq = ir.jet("eq_8".parse().unwrap());
            let cond = ir.comp(p, eq);
            ir.comp(cond, verify_n)
        };
        let g1 = mk_guard(&mut ir, 0x11);
        let g2 = mk_guard(&mut ir, 0x11);
        let g3 = mk_guard(&mut ir, 0x11);
        let p12 = ir.pair(g1, g2);
        let u12 = ir.unit(ir.get(p12).tgt.clone());
        let inner = ir.comp(p12, u12);
        let p_all = ir.pair(inner, g3);
        let u_all = ir.unit(ir.get(p_all).tgt.clone());
        let orig = ir.comp(p_all, u_all);

        let orig_cost = cost_of(&ir, orig);
        let (opt, ch) = run_env_narrow(&mut ir, orig);
        assert!(ch > 0, "expected env_narrow to flatten nested Unit-guard pair tree");
        assert!(
            cost_of(&ir, opt) < orig_cost,
            "expected cost drop: {orig_cost} -> {}",
            cost_of(&ir, opt)
        );
        let ok_v = Value::u8(0x11);
        let bad_v = Value::u8(0x22);
        assert_eq!(eval(&ir, orig, &ok_v).unwrap(), Value::unit());
        assert_eq!(eval(&ir, opt, &ok_v).unwrap(), Value::unit());
        assert!(eval(&ir, orig, &bad_v).is_err());
        assert!(eval(&ir, opt, &bad_v).is_err());
    }
}
