//! Structural outlining pass:
//! - Phase 1 (`fold_symmetric_pair_trees`): bottom-up disjoint support-prefix rebasing
//!   to share identical subtrees (`F_2 -> F_4 -> ... -> F_256`) and cross-tree bodies.
//! - Phase 2 (`outline_const_param_groups`): constant-parameter anti-unification using
//!   `DagIr` hash-consing over `(ParamTy * SrcTy) -> TgtTy` templates with `>= 3` instances.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use simplicity::types::Final as FinalType;

use crate::ir::{DagIr, NodeId, Op};
use crate::passes::ty_eq;

const MAX_SUPPORT_PATHS: usize = 6;
const MAX_REBASE_PATHS: usize = 4;

type Support = Vec<Vec<bool>>;

/// Merge two support path sets, eliminating subsumed paths and collapsing sibling
/// `(p ++ [false], p ++ [true])` pairs into `p`. Returns `None` if > `MAX_SUPPORT_PATHS`.
fn normalize_support(mut paths: Support) -> Option<Support> {
    if paths.is_empty() {
        return Some(paths);
    }
    paths.sort();
    paths.dedup();

    loop {
        let mut changed = false;
        // Remove any path that already has a strict prefix in `paths`.
        let mut pruned: Support = Vec::with_capacity(paths.len());
        for p in &paths {
            if pruned.iter().any(|pref| p.starts_with(pref)) {
                changed = true;
            } else {
                pruned.push(p.clone());
            }
        }
        paths = pruned;

        // Collapse sibling pairs `p ++ [false]` and `p ++ [true]` into `p`.
        let set: HashSet<Vec<bool>> = paths.iter().cloned().collect();
        let mut merged: Support = Vec::with_capacity(paths.len());
        let mut skip: HashSet<Vec<bool>> = HashSet::new();
        for p in &paths {
            if skip.contains(p) {
                continue;
            }
            if let Some((&false, pref)) = p.split_last() {
                let mut sib = pref.to_vec();
                sib.push(true);
                if set.contains(&sib) {
                    skip.insert(sib);
                    merged.push(pref.to_vec());
                    changed = true;
                    continue;
                }
            }
            merged.push(p.clone());
        }
        merged.sort();
        merged.dedup();
        paths = merged;

        if !changed {
            break;
        }
    }

    if paths.len() <= MAX_SUPPORT_PATHS {
        Some(paths)
    } else {
        None
    }
}

fn prepend_bit(bit: bool, sup: &Support) -> Support {
    sup.iter()
        .map(|p| {
            let mut np = Vec::with_capacity(p.len() + 1);
            np.push(bit);
            np.extend_from_slice(p);
            np
        })
        .collect()
}

fn union_support(a: Option<&Support>, b: Option<&Support>) -> Option<Support> {
    let mut combined = a?.clone();
    combined.extend_from_slice(b?);
    normalize_support(combined)
}

fn compute_supports(ir: &DagIr, order: &[NodeId]) -> HashMap<NodeId, Option<Support>> {
    let mut map: HashMap<NodeId, Option<Support>> = HashMap::with_capacity(order.len());
    for &id in order {
        let info = ir.get(id);
        if info.effects.has_witness {
            map.insert(id, None);
            continue;
        }
        let sup = match info.op {
            Op::Unit | Op::Word(_) => Some(Vec::new()),
            Op::Jet(_) if info.src.bit_width() == 0 => Some(Vec::new()),
            Op::Iden | Op::Jet(_) | Op::Fail(_) => Some(vec![Vec::new()]),
            Op::Witness { .. } | Op::Disconnect(_, _) => None,
            Op::Take(c) => map
                .get(&c)
                .and_then(|s| s.as_ref())
                .and_then(|s| normalize_support(prepend_bit(false, s))),
            Op::Drop(c) => map
                .get(&c)
                .and_then(|s| s.as_ref())
                .and_then(|s| normalize_support(prepend_bit(true, s))),
            Op::InjL(c) | Op::InjR(c) => map.get(&c).cloned().flatten(),
            Op::Comp(l, _r) => {
                if matches!(ir.get(l).op, Op::Unit | Op::Word(_)) {
                    Some(Vec::new())
                } else {
                    map.get(&l).cloned().flatten()
                }
            }
            Op::Pair(l, r) => {
                union_support(map.get(&l).and_then(|x| x.as_ref()), map.get(&r).and_then(|x| x.as_ref()))
            }
            Op::Case(_, _) | Op::AssertL(_, _) | Op::AssertR(_, _) => Some(vec![Vec::new()]),
        };
        map.insert(id, sup);
    }
    map
}

fn type_at_path(mut ty: Arc<FinalType>, path: &[bool]) -> Option<Arc<FinalType>> {
    for &b in path {
        let (lt, rt) = ty.as_product()?;
        ty = if b { rt.clone() } else { lt.clone() };
    }
    Some(ty)
}

fn build_selector_at(ir: &mut DagIr, src: &Arc<FinalType>, path: &[bool]) -> Option<NodeId> {
    if path.is_empty() {
        return Some(ir.iden(src.clone()));
    }
    let (lt, rt) = src.as_product()?;
    if path[0] {
        let inner = build_selector_at(ir, rt, &path[1..])?;
        Some(ir.drop_(lt.clone(), inner))
    } else {
        let inner = build_selector_at(ir, lt, &path[1..])?;
        Some(ir.take(inner, rt.clone()))
    }
}

/// Build `(pack, packed_ty)` where `pack : src -> packed_ty` extracts `paths[0..n]`
/// as a right-associated product.
fn build_support_pack(
    ir: &mut DagIr,
    src: &Arc<FinalType>,
    paths: &[Vec<bool>],
) -> Option<(NodeId, Arc<FinalType>)> {
    if paths.is_empty() || paths.len() > MAX_REBASE_PATHS {
        return None;
    }
    let mut sels = Vec::with_capacity(paths.len());
    let mut tys = Vec::with_capacity(paths.len());
    for p in paths {
        sels.push(build_selector_at(ir, src, p)?);
        tys.push(type_at_path(src.clone(), p)?);
    }
    let mut cur_sel = *sels.last()?;
    let mut cur_ty = tys.last()?.clone();
    for i in (0..sels.len() - 1).rev() {
        cur_sel = ir.pair(sels[i], cur_sel);
        cur_ty = FinalType::product(tys[i].clone(), cur_ty);
    }
    Some((cur_sel, cur_ty))
}

fn slot_selector_in_pack(
    ir: &mut DagIr,
    pack_ty: &Arc<FinalType>,
    idx: usize,
    total: usize,
) -> Option<NodeId> {
    if total == 1 {
        return Some(ir.iden(pack_ty.clone()));
    }
    let (lt, rt) = pack_ty.as_product()?;
    if idx == 0 {
        let id_l = ir.iden(lt.clone());
        Some(ir.take(id_l, rt.clone()))
    } else {
        let inner = slot_selector_in_pack(ir, rt, idx - 1, total - 1)?;
        Some(ir.drop_(lt.clone(), inner))
    }
}

/// Rebase `id` (whose input cursor currently sits at `cur_path` inside the original `src`)
/// to read from `pack_ty` (containing the sorted disjoint `paths`).
fn rebase_node(
    ir: &mut DagIr,
    id: NodeId,
    cur_path: &[bool],
    paths: &[Vec<bool>],
    pack_ty: &Arc<FinalType>,
    memo: &mut HashMap<(NodeId, Vec<bool>), NodeId>,
) -> Option<NodeId> {
    if let Some(&cached) = memo.get(&(id, cur_path.to_vec())) {
        return Some(cached);
    }
    let info = ir.get(id).clone();
    if info.effects.has_witness {
        return None;
    }

    // Check if `cur_path` equals or lies strictly under one of the support slots.
    for (idx, p) in paths.iter().enumerate() {
        if cur_path == p.as_slice() {
            let slot_sel = slot_selector_in_pack(ir, pack_ty, idx, paths.len())?;
            let res = if matches!(info.op, Op::Iden) {
                slot_sel
            } else {
                ir.comp(slot_sel, id)
            };
            memo.insert((id, cur_path.to_vec()), res);
            return Some(res);
        }
        if cur_path.starts_with(p.as_slice()) {
            let slot_sel = slot_selector_in_pack(ir, pack_ty, idx, paths.len())?;
            let slot_ty = type_at_path(pack_ty.clone(), &slot_path(idx, paths.len()))?;
            let sub_sel = build_selector_at(ir, &slot_ty, &cur_path[p.len()..])?;
            let full_sel = ir.comp(slot_sel, sub_sel);
            let res = if matches!(info.op, Op::Iden) {
                full_sel
            } else {
                ir.comp(full_sel, id)
            };
            memo.insert((id, cur_path.to_vec()), res);
            return Some(res);
        }
    }

    // Input-independent constants can be retargeted straight to `pack_ty`.
    let res = match info.op {
        Op::Unit => ir.unit(pack_ty.clone()),
        Op::Word(w) => ir.const_word(pack_ty.clone(), w),
        Op::Jet(_) if info.src.bit_width() == 0 => {
            let u = ir.unit(pack_ty.clone());
            ir.comp(u, id)
        }
        Op::Comp(l, r) if matches!(ir.get(l).op, Op::Unit) => {
            let u = ir.unit(pack_ty.clone());
            ir.comp(u, r)
        }
        Op::Take(c) => {
            let mut next = cur_path.to_vec();
            next.push(false);
            rebase_node(ir, c, &next, paths, pack_ty, memo)?
        }
        Op::Drop(c) => {
            let mut next = cur_path.to_vec();
            next.push(true);
            rebase_node(ir, c, &next, paths, pack_ty, memo)?
        }
        Op::Pair(l, r) => {
            let nl = rebase_node(ir, l, cur_path, paths, pack_ty, memo)?;
            let nr = rebase_node(ir, r, cur_path, paths, pack_ty, memo)?;
            ir.pair(nl, nr)
        }
        Op::InjL(c) => {
            let nc = rebase_node(ir, c, cur_path, paths, pack_ty, memo)?;
            let (_, rt) = info.tgt.as_sum()?;
            ir.injl(nc, rt.clone())
        }
        Op::InjR(c) => {
            let nc = rebase_node(ir, c, cur_path, paths, pack_ty, memo)?;
            let (lt, _) = info.tgt.as_sum()?;
            ir.injr(lt.clone(), nc)
        }
        Op::Comp(l, r) => {
            let nl = rebase_node(ir, l, cur_path, paths, pack_ty, memo)?;
            ir.comp(nl, r)
        }
        _ => return None,
    };

    if !ty_eq(&ir.get(res).src, pack_ty) || !ty_eq(&ir.get(res).tgt, &info.tgt) {
        return None;
    }
    memo.insert((id, cur_path.to_vec()), res);
    Some(res)
}

fn slot_path(idx: usize, total: usize) -> Vec<bool> {
    if total == 1 {
        return Vec::new();
    }
    let mut p = vec![true; idx];
    if idx + 1 < total {
        p.push(false);
    }
    p
}

fn try_rebase_to_support(
    ir: &mut DagIr,
    id: NodeId,
    sup: &Support,
) -> Option<(NodeId, NodeId)> {
    let src = ir.get(id).src.clone();
    let tgt = ir.get(id).tgt.clone();
    if sup.is_empty() || sup.len() > MAX_REBASE_PATHS {
        return None;
    }
    let total_bits: usize = sup
        .iter()
        .map(|p| type_at_path(src.clone(), p).map(|t| t.bit_width()).unwrap_or(usize::MAX))
        .try_fold(0usize, |acc, b| acc.checked_add(b))?;
    if total_bits >= src.bit_width() {
        return None;
    }
    let (pack, pack_ty) = build_support_pack(ir, &src, sup)?;
    let mut memo = HashMap::new();
    let body = rebase_node(ir, id, &[], sup, &pack_ty, &mut memo)?;
    if ty_eq(&ir.get(pack).src, &src)
        && ty_eq(&ir.get(body).src, &pack_ty)
        && ty_eq(&ir.get(body).tgt, &tgt)
    {
        Some((pack, body))
    } else {
        None
    }
}

fn unwrap_zero_bit_leaf(ir: &DagIr, id: NodeId) -> Option<NodeId> {
    let info = ir.get(id);
    if info.effects.has_witness || info.tgt.bit_width() != 0 {
        return None;
    }
    if let Op::Comp(inner, tail) = info.op {
        let tinfo = ir.get(tail);
        let is_zero_tail = matches!(tinfo.op, Op::Unit)
            || matches!(tinfo.op, Op::Drop(d) if matches!(ir.get(d).op, Op::Iden))
            || matches!(tinfo.op, Op::Take(t) if matches!(ir.get(t).op, Op::Iden));
        if is_zero_tail && tinfo.tgt.bit_width() == 0 && ir.get(inner).tgt.bit_width() == 0 {
            return Some(inner);
        }
    }
    None
}

fn collect_zero_bit_pair_leaves(ir: &DagIr, mut id: NodeId, out: &mut Vec<NodeId>, limit: usize) -> bool {
    if out.len() > limit {
        return false;
    }
    while let Some(inner) = unwrap_zero_bit_leaf(ir, id) {
        if matches!(ir.get(inner).op, Op::Pair(_, _)) {
            id = inner;
        } else {
            break;
        }
    }
    let info = ir.get(id);
    if info.effects.has_witness || info.tgt.bit_width() != 0 {
        return false;
    }
    if let Op::Pair(l, r) = info.op {
        collect_zero_bit_pair_leaves(ir, l, out, limit)
            && collect_zero_bit_pair_leaves(ir, r, out, limit)
    } else {
        out.push(id);
        out.len() <= limit
    }
}

fn build_balanced_unit_pair(ir: &mut DagIr, leaves: &[NodeId]) -> Option<NodeId> {
    match leaves.len() {
        0 => None,
        1 => Some(leaves[0]),
        n => {
            let mid = n / 2;
            let l = build_balanced_unit_pair(ir, &leaves[..mid])?;
            let r = build_balanced_unit_pair(ir, &leaves[mid..])?;
            Some(ir.pair(l, r))
        }
    }
}

fn unique_node_count(ir: &DagIr, id: NodeId, cache: &mut HashMap<NodeId, usize>) -> usize {
    if let Some(&n) = cache.get(&id) {
        return n;
    }
    let n = ir.post_order(id).len();
    cache.insert(id, n);
    n
}

/// Phase 1 (single pass): bottom-up disjoint support-rebasing and cross-tree sharing.
fn fold_symmetric_pair_trees_once(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
    let order = ir.post_order(root);
    let supports = compute_supports(ir, &order);
    let mut size_cache: HashMap<NodeId, usize> = HashMap::new();

    // Map each node to `(pack, body)` if it successfully rebased onto a strict support subset.
    let mut rebased: HashMap<NodeId, (NodeId, NodeId)> = HashMap::new();
    let mut global_groups: HashMap<NodeId, Vec<(NodeId, NodeId)>> = HashMap::new();
    let mut memo: HashMap<NodeId, NodeId> = HashMap::new();
    let mut changes = 0usize;

    // First pre-compute rebased `(pack, body)` on original DAG nodes and collect global body groups.
    for &id in &order {
        let info = ir.get(id);
        if info.effects.has_witness || matches!(info.op, Op::Unit | Op::Word(_) | Op::Iden | Op::Jet(_)) {
            continue;
        }
        if let Some(Some(sup)) = supports.get(&id) {
            if let Some((pack, body)) = try_rebase_to_support(ir, id, sup) {
                rebased.insert(id, (pack, body));
                global_groups.entry(body).or_default().push((id, pack));
            }
        }
    }

    // Decide which global bodies are profitable to outline (`>= 3` sites, body >= 8 unique nodes).
    let mut global_replace: HashMap<NodeId, NodeId> = HashMap::new();
    for (body, instances) in global_groups {
        if instances.len() < 3 {
            continue;
        }
        let body_sz = unique_node_count(ir, body, &mut size_cache);
        if body_sz < 8 {
            continue;
        }
        let mut seen = HashSet::new();
        let mut group_entries: Vec<(NodeId, NodeId)> = Vec::new();
        let mut any_pack_smaller = false;
        for (orig, pack) in instances {
            if !seen.insert(orig) {
                continue;
            }
            if unique_node_count(ir, pack, &mut size_cache)
                < unique_node_count(ir, orig, &mut size_cache)
            {
                any_pack_smaller = true;
            }
            group_entries.push((orig, pack));
        }
        if !any_pack_smaller || group_entries.len() < 3 {
            continue;
        }
        for (orig, pack) in group_entries {
            let comp = ir.comp(pack, body);
            if ty_eq(&ir.get(comp).src, &ir.get(orig).src)
                && ty_eq(&ir.get(comp).tgt, &ir.get(orig).tgt)
            {
                global_replace.insert(orig, comp);
            }
        }
    }

    // Reconstruct bottom-up, applying direct pair-sibling sharing (`F_2 -> ... -> F_256`)
    // and cross-tree global body replacements.
    for id in order {
        if let Some(&rep) = global_replace.get(&id) {
            memo.insert(id, rep);
            changes += 1;
            continue;
        }
        let info = ir.get(id).clone();
        let rebuilt = match info.op {
            Op::Pair(l_orig, r_orig) => {
                let l = *memo.get(&l_orig).unwrap_or(&l_orig);
                let r = *memo.get(&r_orig).unwrap_or(&r_orig);
                let mut picked = ir.pair(l, r);

                // Sibling symmetry sharing: if both sides rebase to the exact same `body`!
                if let (Some(&(pl, bl)), Some(&(pr, br))) = (rebased.get(&l_orig), rebased.get(&r_orig)) {
                    if bl == br && unique_node_count(ir, bl, &mut size_cache) >= 4 {
                        let cl = ir.comp(pl, bl);
                        let cr = ir.comp(pr, bl);
                        let cand = ir.pair(cl, cr);
                        if cand != picked
                            && ty_eq(&ir.get(cand).src, &info.src)
                            && ty_eq(&ir.get(cand).tgt, &info.tgt)
                        {
                            picked = cand;
                            changes += 1;
                        }
                    }
                }
                picked
            }
            _ => ir.rebuild_node(id, &memo),
        };
        memo.insert(id, rebuilt);
    }

    (*memo.get(&root).unwrap_or(&root), changes)
}

#[derive(Clone)]
struct ParamSlot {
    ty: Arc<FinalType>,
    const_node: NodeId,
}

/// Extract up to 2 forward-flowing constant `Word` / `Comp(Unit, Word)` slots from `id`
/// and build a canonical skeleton body over `(ParamTy * SrcTy) -> TgtTy`.
fn collect_const_slots(
    ir: &DagIr,
    id: NodeId,
    slots: &mut Vec<ParamSlot>,
    max_slots: usize,
) {
    if slots.len() >= max_slots {
        return;
    }
    let info = ir.get(id);
    if info.effects.has_witness {
        return;
    }
    match info.op {
        Op::Word(_) => {
            if !slots.iter().any(|s| s.const_node == id) {
                slots.push(ParamSlot {
                    ty: info.tgt.clone(),
                    const_node: id,
                });
            }
        }
        Op::Comp(l, r) if matches!(ir.get(l).op, Op::Unit) && matches!(ir.get(r).op, Op::Word(_)) => {
            if !slots.iter().any(|s| s.const_node == r) {
                slots.push(ParamSlot {
                    ty: ir.get(r).tgt.clone(),
                    const_node: r,
                });
            }
        }
        Op::Pair(l, r) => {
            collect_const_slots(ir, l, slots, max_slots);
            collect_const_slots(ir, r, slots, max_slots);
        }
        Op::Comp(l, _r) => {
            collect_const_slots(ir, l, slots, max_slots);
        }
        Op::InjL(c) | Op::InjR(c) | Op::Take(c) | Op::Drop(c) => {
            collect_const_slots(ir, c, slots, max_slots);
        }
        _ => {}
    }
}

fn build_param_body(
    ir: &mut DagIr,
    id: NodeId,
    slots: &[ParamSlot],
    param_ty: &Arc<FinalType>,
    orig_src: &Arc<FinalType>,
) -> Option<(NodeId, bool)> {
    let info = ir.get(id).clone();
    if info.effects.has_witness {
        return None;
    }
    let pair_src = FinalType::product(param_ty.clone(), orig_src.clone());

    // Exact match against a parameter slot.
    let const_key = match info.op {
        Op::Word(_) => Some(id),
        Op::Comp(l, r) if matches!(ir.get(l).op, Op::Unit) && matches!(ir.get(r).op, Op::Word(_)) => {
            Some(r)
        }
        _ => None,
    };
    if let Some(ck) = const_key {
        if let Some(idx) = slots.iter().position(|s| s.const_node == ck) {
            let sel = slot_selector_in_pack(ir, param_ty, idx, slots.len())?;
            let read_param = ir.take(sel, orig_src.clone());
            return Some((read_param, true));
        }
    }

    match info.op {
        Op::Pair(l, r) => {
            let (bl, hl) = build_param_body(ir, l, slots, param_ty, orig_src)?;
            let (br, hr) = build_param_body(ir, r, slots, param_ty, orig_src)?;
            if hl || hr {
                Some((ir.pair(bl, br), true))
            } else {
                let id_src = ir.iden(orig_src.clone());
                let dr = ir.drop_(param_ty.clone(), id_src);
                Some((ir.comp(dr, id), false))
            }
        }
        Op::Comp(l, r) => {
            let (bl, hl) = build_param_body(ir, l, slots, param_ty, orig_src)?;
            if hl {
                Some((ir.comp(bl, r), true))
            } else {
                let id_src = ir.iden(orig_src.clone());
                let dr = ir.drop_(param_ty.clone(), id_src);
                Some((ir.comp(dr, id), false))
            }
        }
        Op::InjL(c) => {
            let (bc, hc) = build_param_body(ir, c, slots, param_ty, orig_src)?;
            if hc {
                let (_, rt) = info.tgt.as_sum()?;
                Some((ir.injl(bc, rt.clone()), true))
            } else {
                let id_src = ir.iden(orig_src.clone());
                let dr = ir.drop_(param_ty.clone(), id_src);
                Some((ir.comp(dr, id), false))
            }
        }
        Op::InjR(c) => {
            let (bc, hc) = build_param_body(ir, c, slots, param_ty, orig_src)?;
            if hc {
                let (lt, _) = info.tgt.as_sum()?;
                Some((ir.injr(lt.clone(), bc), true))
            } else {
                let id_src = ir.iden(orig_src.clone());
                let dr = ir.drop_(param_ty.clone(), id_src);
                Some((ir.comp(dr, id), false))
            }
        }
        Op::Unit => Some((ir.unit(pair_src), false)),
        _ => {
            let id_src = ir.iden(orig_src.clone());
            let dr = ir.drop_(param_ty.clone(), id_src);
            Some((ir.comp(dr, id), false))
        }
    }
}

/// Phase 2: Outline repeated constant-parameterized subtrees (`>= 3` instances, `12..=300` nodes).
/// Relies on `DagIr` hash-consing to canonicalize identical skeleton bodies automatically.
fn outline_const_param_groups(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
    let order = ir.post_order(root);
    let mut size_cache: HashMap<NodeId, usize> = HashMap::new();
    let mut groups: HashMap<NodeId, Vec<(NodeId, NodeId)>> = HashMap::new();

    for &id in &order {
        let info = ir.get(id).clone();
        if info.effects.has_witness
            || !matches!(info.op, Op::Comp(_, _) | Op::Pair(_, _) | Op::InjL(_) | Op::InjR(_))
        {
            continue;
        }
        let sz = unique_node_count(ir, id, &mut size_cache);
        if !(12..=300).contains(&sz) {
            continue;
        }
        let mut slots = Vec::new();
        collect_const_slots(ir, id, &mut slots, 2);
        if slots.is_empty() {
            continue;
        }
        // Build `param_ty` and `param_const : orig_src -> param_ty`.
        let mut param_ty = slots.last().unwrap().ty.clone();
        let last_const = slots.last().unwrap().const_node;
        let u_src = ir.unit(info.src.clone());
        let mut param_const = ir.comp(u_src, last_const);
        for i in (0..slots.len() - 1).rev() {
            let ci = ir.comp(u_src, slots[i].const_node);
            param_const = ir.pair(ci, param_const);
            param_ty = FinalType::product(slots[i].ty.clone(), param_ty);
        }
        if let Some((body, true)) = build_param_body(ir, id, &slots, &param_ty, &info.src) {
            let pair_src = FinalType::product(param_ty, info.src.clone());
            if ty_eq(&ir.get(body).src, &pair_src) && ty_eq(&ir.get(body).tgt, &info.tgt) {
                groups.entry(body).or_default().push((id, param_const));
            }
        }
    }

    let mut replacements: HashMap<NodeId, NodeId> = HashMap::new();
    for (body, instances) in groups {
        if instances.len() < 3 {
            continue;
        }
        let mut seen = HashSet::new();
        let unique: Vec<(NodeId, NodeId)> = instances
            .into_iter()
            .filter(|(orig, _)| seen.insert(*orig))
            .collect();
        if unique.len() < 3 {
            continue;
        }
        let orig_sz = unique_node_count(ir, unique[0].0, &mut size_cache);
        let body_sz = unique_node_count(ir, body, &mut size_cache);
        // Require strict estimated node saving: `n * orig_sz > body_sz + n * 4`.
        if unique.len() * orig_sz <= body_sz + unique.len() * 4 {
            continue;
        }
        for (orig, param_const) in unique {
            let src = ir.get(orig).src.clone();
            let id_s = ir.iden(src);
            let call_in = ir.pair(param_const, id_s);
            let call = ir.comp(call_in, body);
            if ty_eq(&ir.get(call).src, &ir.get(orig).src)
                && ty_eq(&ir.get(call).tgt, &ir.get(orig).tgt)
            {
                replacements.insert(orig, call);
            }
        }
    }

    if replacements.is_empty() {
        return (root, 0);
    }

    let mut memo: HashMap<NodeId, NodeId> = HashMap::new();
    let mut changes = 0usize;
    for id in order {
        if let Some(&rep) = replacements.get(&id) {
            memo.insert(id, rep);
            changes += 1;
            continue;
        }
        let rebuilt = ir.rebuild_node(id, &memo);
        memo.insert(id, rebuilt);
    }

    (*memo.get(&root).unwrap_or(&root), changes)
}

/// Phase 1: iterative fixpoint rollup (up to 9 rounds) plus balanced zero-bit guard-tree
/// trial followed by rollup. Tracks best candidate across all rounds by `(prog_bytes, unique_nodes)`.
fn fold_symmetric_pair_trees(ir: &mut DagIr, mut root: NodeId) -> (NodeId, usize) {
    let score = |ir: &DagIr, id: NodeId| -> (usize, usize) {
        let pb = crate::passes::est_bytes(ir, id)
            .map(|(p, _)| p)
            .unwrap_or(usize::MAX);
        let nodes = ir.post_order(id).len();
        (pb, nodes)
    };
    let mut best = root;
    let mut best_score = score(ir, root);
    let mut total = 0usize;
    for _ in 0..9 {
        let (r, c) = fold_symmetric_pair_trees_once(ir, root);
        total += c;
        if c == 0 || r == root {
            break;
        }
        let sc = score(ir, r);
        if sc < best_score {
            best = r;
            best_score = sc;
        }
        root = r;
    }
    root = best;

    // Try balancing zero-bit guard subtrees (`Comp(p, Unit)` or top-level zero-bit `Pair`)
    // and rolling them up iteratively, keeping only if unique DAG node count shrinks.
    let order = ir.post_order(root);
    let mut size_cache: HashMap<NodeId, usize> = HashMap::new();
    let mut bal_replacements: HashMap<NodeId, NodeId> = HashMap::new();
    for &id in &order {
        let info = ir.get(id).clone();
        if info.effects.has_witness || info.tgt.bit_width() != 0 {
            continue;
        }
        let is_candidate = matches!(info.op, Op::Pair(_, _))
            || matches!(info.op, Op::Comp(p, u) if matches!(ir.get(p).op, Op::Pair(_, _)) && matches!(ir.get(u).op, Op::Unit));
        if !is_candidate {
            continue;
        }
        let mut leaves = Vec::new();
        if collect_zero_bit_pair_leaves(ir, id, &mut leaves, 512)
            && leaves.len() >= 4
            && leaves.len().is_power_of_two()
        {
            if let Some(bal) = build_balanced_unit_pair(ir, &leaves) {
                let mut bal_cur = bal;
                let mut bal_best = bal;
                let mut bal_best_sc = score(ir, bal);
                for _ in 0..9 {
                    let (r, c) = fold_symmetric_pair_trees_once(ir, bal_cur);
                    if c == 0 || r == bal_cur {
                        break;
                    }
                    let sc = score(ir, r);
                    if sc < bal_best_sc {
                        bal_best = r;
                        bal_best_sc = sc;
                    }
                    bal_cur = r;
                }
                let mut bal_opt = bal_best;
                if info.tgt.is_unit() && !ir.get(bal_opt).tgt.is_unit() {
                    let u = ir.unit(ir.get(bal_opt).tgt.clone());
                    bal_opt = ir.comp(bal_opt, u);
                }
                if bal_opt != id
                    && ty_eq(&ir.get(bal_opt).src, &info.src)
                    && ty_eq(&ir.get(bal_opt).tgt, &info.tgt)
                    && unique_node_count(ir, bal_opt, &mut size_cache)
                        < unique_node_count(ir, id, &mut size_cache)
                {
                    bal_replacements.insert(id, bal_opt);
                }
            }
        }
    }

    if !bal_replacements.is_empty() {
        let mut memo: HashMap<NodeId, NodeId> = HashMap::new();
        for id in order {
            if let Some(&rep) = bal_replacements.get(&id) {
                memo.insert(id, rep);
                total += 1;
                continue;
            }
            let rebuilt = ir.rebuild_node(id, &memo);
            memo.insert(id, rebuilt);
        }
        let cand_bal = *memo.get(&root).unwrap_or(&root);
        if score(ir, cand_bal) < best_score {
            best = cand_bal;
        }
    }

    (best, total)
}

/// Run structural outlining (symmetric tree support-rebasing + constant-parameter anti-unification).
pub fn run_outline_opt(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
    let before = ir.post_order(root).len();
    let (r1, c1) = fold_symmetric_pair_trees(ir, root);
    let (r2, c2) = outline_const_param_groups(ir, r1);
    let after = ir.post_order(r2).len();
    if std::env::var_os("SIMP_OPT_DEBUG").is_some() && (c1 + c2 > 0 || before >= 1000) {
        eprintln!("[outline_opt] nodes={before}->{after} p1={c1} p2={c2}");
    }
    (r2, c1 + c2)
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

    fn leaf_guard(ir: &mut DagIr, src: &Arc<FinalType>, path: &[bool]) -> NodeId {
        let sel = build_selector_at(ir, src, path).unwrap();
        let eq_j: Elements = "eq_8".parse().unwrap();
        let eq_node = ir.jet(eq_j);
        let c = ir.const_word(src.clone(), Value::u8(0x42).to_word().unwrap());
        let p = ir.pair(sel, c);
        let is_eq = ir.comp(p, eq_node);
        let verify_j: Elements = "verify".parse().unwrap();
        let vj = ir.jet(verify_j);
        ir.comp(is_eq, vj)
    }

    #[test]
    fn binary_tree_folding_collapses_8_leaf_symmetric_guard_tree() {
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let p2 = FinalType::product(u8_ty.clone(), u8_ty.clone());
        let p4 = FinalType::product(p2.clone(), p2.clone());
        let p8 = FinalType::product(p4.clone(), p4);

        let mut ir = DagIr::new();
        let paths: [&[bool]; 8] = [
            &[false, false, false],
            &[false, false, true],
            &[false, true, false],
            &[false, true, true],
            &[true, false, false],
            &[true, false, true],
            &[true, true, false],
            &[true, true, true],
        ];
        let leaves: Vec<NodeId> = paths.iter().map(|p| leaf_guard(&mut ir, &p8, p)).collect();
        let root = build_balanced_unit_pair(&mut ir, &leaves).unwrap();
        let before_nodes = ir.post_order(root).len();

        let (opt, ch) = fold_symmetric_pair_trees(&mut ir, root);
        let after_nodes = ir.post_order(opt).len();
        assert!(ch >= 1, "expected symmetric tree sharing");
        assert!(
            after_nodes < before_nodes,
            "expected node drop: before={before_nodes}, after={after_nodes}"
        );

        let mk_p8 = |vals: [u8; 8]| {
            let v = |b: u8| Value::u8(b);
            Value::product(
                Value::product(Value::product(v(vals[0]), v(vals[1])), Value::product(v(vals[2]), v(vals[3]))),
                Value::product(Value::product(v(vals[4]), v(vals[5])), Value::product(v(vals[6]), v(vals[7]))),
            )
        };
        let ok_in = mk_p8([0x42; 8]);
        assert_eq!(eval(&ir, opt, &ok_in).unwrap(), eval(&ir, root, &ok_in).unwrap());
        let mut bad = [0x42u8; 8];
        bad[5] = 0x99;
        let bad_in = mk_p8(bad);
        assert!(eval(&ir, root, &bad_in).is_err());
        assert!(eval(&ir, opt, &bad_in).is_err());
    }

    #[test]
    fn const_param_anti_unification_shares_body_across_constants() {
        let u64_ty = FinalType::two_two_n(6).unwrap();
        let mut ir = DagIr::new();
        let add_j: Elements = "add_64".parse().unwrap();
        let xor_j: Elements = "xor_64".parse().unwrap();
        let eq_j: Elements = "eq_64".parse().unwrap();
        let verify_j: Elements = "verify".parse().unwrap();
        let aj = ir.jet(add_j);
        let xj = ir.jet(xor_j);
        let ej = ir.jet(eq_j);
        let vj = ir.jet(verify_j);

        let make_block = |ir: &mut DagIr, c: u64| -> NodeId {
            let id = ir.iden(u64_ty.clone());
            let k = ir.const_word(u64_ty.clone(), Value::u64(c).to_word().unwrap());
            let p1 = ir.pair(id, k);
            let s1 = ir.comp(p1, aj);
            let s1_id = ir.iden(u64_ty.clone());
            let s1_lo = ir.drop_(FinalType::two_two_n(0).unwrap(), s1_id);
            let v1 = ir.comp(s1, s1_lo);
            let p2 = ir.pair(v1, id);
            let v2 = ir.comp(p2, xj);
            let p3 = ir.pair(v2, k);
            let v3 = ir.comp(p3, aj);
            let v3_lo = ir.comp(v3, s1_lo);
            let p4 = ir.pair(v3_lo, id);
            let v4 = ir.comp(p4, ej);
            ir.comp(v4, vj)
        };

        let b1 = make_block(&mut ir, 1);
        let b2 = make_block(&mut ir, 2);
        let b3 = make_block(&mut ir, 3);
        let p12 = ir.pair(b1, b2);
        let root = ir.pair(p12, b3);
        let before_nodes = ir.post_order(root).len();

        let (opt, ch) = outline_const_param_groups(&mut ir, root);
        let after_nodes = ir.post_order(opt).len();
        assert!(ch >= 3, "expected 3 instances outlined, got {ch}");
        assert!(
            after_nodes < before_nodes,
            "expected node drop: before={before_nodes}, after={after_nodes}"
        );

        let inp = Value::u64(0x1234);
        assert_eq!(eval(&ir, opt, &inp).is_err(), eval(&ir, root, &inp).is_err());
    }
}
