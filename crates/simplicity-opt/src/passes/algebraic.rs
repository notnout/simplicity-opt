//! Pass 2: Typed Combinator Algebraic Simplifier.
//!
//! Runs bottom-up memoized DAG rewrites to fixpoint. Every single rule is strictly
//! guarded by `Effects` (`may_fail`, `has_witness`, `has_hidden`) and mirrors a
//! machine-checked theorem in `lean/SimplicityOpt/Rules.lean`.

use std::collections::HashMap;
use std::sync::Arc;

use simplicity::types::Final as FinalType;

use crate::ir::{DagIr, NodeId, Op};
use crate::passes::{ir_cost as cost_of, ty_eq};

/// Apply all verified algebraic rewrites in one bottom-up pass. Returns `(new_root, n_changes)`.
pub fn run_algebraic_once(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
    let mut memo: HashMap<NodeId, NodeId> = HashMap::new();
    let mut changes = 0usize;
    let order = ir.post_order(root);

    for id in order {
        let info = ir.get(id).clone();
        let rebuilt = match info.op {
            Op::Take(c) => {
                let c = *memo.get(&c).unwrap_or(&c);
                let (_, rt) = info.src.as_product().unwrap();
                let res = simplify_take(ir, c, rt);
                if res != ir.take(c, rt.clone()) {
                    changes += 1;
                }
                res
            }
            Op::Drop(c) => {
                let c = *memo.get(&c).unwrap_or(&c);
                let (lt, _) = info.src.as_product().unwrap();
                let res = simplify_drop(ir, lt, c);
                if res != ir.drop_(lt.clone(), c) {
                    changes += 1;
                }
                res
            }
            Op::Pair(l, r) => {
                let l = *memo.get(&l).unwrap_or(&l);
                let r = *memo.get(&r).unwrap_or(&r);
                let orig = ir.pair(l, r);
                let res = simplify_pair(ir, l, r).unwrap_or(orig);
                if res != orig {
                    changes += 1;
                }
                res
            }
            Op::Case(l, r) => {
                let l = *memo.get(&l).unwrap_or(&l);
                let r = *memo.get(&r).unwrap_or(&r);
                let orig = ir.case(l, r);
                let res = simplify_case(ir, l, r).unwrap_or(orig);
                if res != orig {
                    changes += 1;
                }
                res
            }
            Op::Comp(l, r) => {
                let l = *memo.get(&l).unwrap_or(&l);
                let r = *memo.get(&r).unwrap_or(&r);
                let orig = ir.comp(l, r);
                let res = simplify_comp(ir, l, r).unwrap_or(orig);
                if res != orig {
                    changes += 1;
                }
                res
            }
            Op::InjL(c) => {
                let c = *memo.get(&c).unwrap_or(&c);
                let (_, rt) = info.tgt.as_sum().unwrap();
                ir.injl(c, rt.clone())
            }
            Op::InjR(c) => {
                let c = *memo.get(&c).unwrap_or(&c);
                let (lt, _) = info.tgt.as_sum().unwrap();
                ir.injr(lt.clone(), c)
            }
            Op::AssertL(l, cmr) => {
                let l = *memo.get(&l).unwrap_or(&l);
                let (ab, _) = info.src.as_product().unwrap();
                let (_, b) = ab.as_sum().unwrap();
                let b = b.clone();
                match ir.get(l).op.clone() {
                    Op::InjL(a) => {
                        let (_, rt) = ir.get(l).tgt.as_sum().unwrap();
                        let rt = rt.clone();
                        let inner = ir.assertl(a, b, cmr);
                        changes += 1;
                        ir.injl(inner, rt)
                    }
                    Op::InjR(a) => {
                        let (lt, _) = ir.get(l).tgt.as_sum().unwrap();
                        let lt = lt.clone();
                        let inner = ir.assertl(a, b, cmr);
                        changes += 1;
                        ir.injr(lt, inner)
                    }
                    Op::Comp(inner, k) if matches!(ir.get(k).op, Op::Jet(_)) => {
                        let al = ir.assertl(inner, b, cmr);
                        changes += 1;
                        ir.comp(al, k)
                    }
                    _ => ir.assertl(l, b, cmr),
                }
            }
            Op::AssertR(cmr, r) => {
                let r = *memo.get(&r).unwrap_or(&r);
                let (ab, _) = info.src.as_product().unwrap();
                let (a, _) = ab.as_sum().unwrap();
                let a = a.clone();
                match ir.get(r).op.clone() {
                    Op::InjL(b) => {
                        let (_, rt) = ir.get(r).tgt.as_sum().unwrap();
                        let rt = rt.clone();
                        let inner = ir.assertr(a, cmr, b);
                        changes += 1;
                        ir.injl(inner, rt)
                    }
                    Op::InjR(b) => {
                        let (lt, _) = ir.get(r).tgt.as_sum().unwrap();
                        let lt = lt.clone();
                        let inner = ir.assertr(a, cmr, b);
                        changes += 1;
                        ir.injr(lt, inner)
                    }
                    Op::Comp(inner, k) if matches!(ir.get(k).op, Op::Jet(_)) => {
                        let ar = ir.assertr(a, cmr, inner);
                        changes += 1;
                        ir.comp(ar, k)
                    }
                    _ => ir.assertr(a, cmr, r),
                }
            }
            Op::Disconnect(l, r) => {
                let l = *memo.get(&l).unwrap_or(&l);
                let r = *memo.get(&r).unwrap_or(&r);
                ir.disconnect(l, r)
            }
            Op::Iden => {
                if info.src.is_unit() {
                    changes += 1;
                    ir.unit(info.src)
                } else {
                    id
                }
            }
            _ => id,
        };
        memo.insert(id, rebuilt);
    }

    (*memo.get(&root).unwrap_or(&root), changes)
}

fn simplify_take(ir: &mut DagIr, c: NodeId, rt: &Arc<FinalType>) -> NodeId {
    let ci = ir.get(c).clone();
    let new_src = FinalType::product(ci.src.clone(), rt.clone());
    match ci.op {
        // take unit -> unit
        Op::Unit => ir.unit(new_src),
        // take (fail e) -> fail e
        Op::Fail(e) => ir.fail(new_src, ci.tgt, e),
        // take (witness w) -> witness w
        Op::Witness { id, name, value } => {
            ir.witness_with_id_named(id, new_src, ci.tgt, name, value)
        }
        // take (word w) -> comp unit (word w)
        Op::Word(w) => {
            let u = ir.unit(new_src);
            let wn = ir.word(w);
            ir.comp(u, wn)
        }
        // take (comp unit (word w)) -> comp unit (word w) (or injl/injr unit for u1)
        Op::Comp(l, r) => {
            if matches!(ir.get(l).op, Op::Unit) && matches!(ir.get(r).op, Op::Word(_)) {
                let u = ir.unit(new_src);
                ir.comp(u, r)
            } else {
                ir.take(c, rt.clone())
            }
        }
        // Float sum injections outward: take (injl a) -> injl (take a)
        Op::InjL(a) => {
            let (_, srt) = ci.tgt.as_sum().unwrap();
            let srt = srt.clone();
            let inner = simplify_take(ir, a, rt);
            ir.injl(inner, srt)
        }
        Op::InjR(a) => {
            let (slt, _) = ci.tgt.as_sum().unwrap();
            let slt = slt.clone();
            let inner = simplify_take(ir, a, rt);
            ir.injr(slt, inner)
        }
        // take (comp (pair f g) h) — don't expand blindly; keep shared.
        _ => ir.take(c, rt.clone()),
    }
}

fn simplify_drop(ir: &mut DagIr, lt: &Arc<FinalType>, c: NodeId) -> NodeId {
    let ci = ir.get(c).clone();
    let new_src = FinalType::product(lt.clone(), ci.src.clone());
    match ci.op {
        Op::Unit => ir.unit(new_src),
        Op::Fail(e) => ir.fail(new_src, ci.tgt, e),
        Op::Witness { id, name, value } => {
            ir.witness_with_id_named(id, new_src, ci.tgt, name, value)
        }
        Op::Word(w) => {
            let u = ir.unit(new_src);
            let wn = ir.word(w);
            ir.comp(u, wn)
        }
        Op::Comp(l, r) => {
            if matches!(ir.get(l).op, Op::Unit) && matches!(ir.get(r).op, Op::Word(_)) {
                let u = ir.unit(new_src);
                ir.comp(u, r)
            } else {
                ir.drop_(lt.clone(), c)
            }
        }
        // Float sum injections outward: drop (injl a) -> injl (drop a)
        Op::InjL(a) => {
            let (_, srt) = ci.tgt.as_sum().unwrap();
            let srt = srt.clone();
            let inner = simplify_drop(ir, lt, a);
            ir.injl(inner, srt)
        }
        Op::InjR(a) => {
            let (slt, _) = ci.tgt.as_sum().unwrap();
            let slt = slt.clone();
            let inner = simplify_drop(ir, lt, a);
            ir.injr(slt, inner)
        }
        _ => ir.drop_(lt.clone(), c),
    }
}

fn simplify_pair(ir: &mut DagIr, l: NodeId, r: NodeId) -> Option<NodeId> {
    let li = ir.get(l).op.clone();
    let ri = ir.get(r).op.clone();
    // pair (take iden) (drop iden) -> iden
    if let (Op::Take(lc), Op::Drop(rc)) = (&li, &ri) {
        if matches!(ir.get(*lc).op, Op::Iden) && matches!(ir.get(*rc).op, Op::Iden) {
            return Some(ir.iden(ir.get(l).src.clone()));
        }
    }
    // pair (take f) (take g) -> take (pair f g)
    if let (Op::Take(f), Op::Take(g)) = (&li, &ri) {
        let (_, rt) = ir.get(l).src.as_product().unwrap();
        let rt = rt.clone();
        let p = ir.pair(*f, *g);
        return Some(ir.take(p, rt));
    }
    // pair (drop f) (drop g) -> drop (pair f g)
    if let (Op::Drop(f), Op::Drop(g)) = (&li, &ri) {
        let (lt, _) = ir.get(l).src.as_product().unwrap();
        let lt = lt.clone();
        let p = ir.pair(*f, *g);
        return Some(ir.drop_(lt, p));
    }
    // pair (comp unit x) (comp unit y) where both are unit-sourced constants -> comp unit (pair x y)
    if let (Op::Comp(lu, lx), Op::Comp(ru, ry)) = (&li, &ri) {
        if matches!(ir.get(*lu).op, Op::Unit)
            && matches!(ir.get(*ru).op, Op::Unit)
            && ir.get(*lx).effects.is_droppable()
            && ir.get(*ry).effects.is_droppable()
        {
            let p = ir.pair(*lx, *ry);
            return Some(ir.comp(*lu, p));
        }
    }
    None
}

fn simplify_case(ir: &mut DagIr, l: NodeId, r: NodeId) -> Option<NodeId> {
    let lo = ir.get(l).op.clone();
    let ro = ir.get(r).op.clone();
    // case (drop f) (drop f) -> drop f
    if let (Op::Drop(f1), Op::Drop(f2)) = (&lo, &ro) {
        if f1 == f2 {
            let (a, _) = ir.get(l).src.as_product()?;
            let (b, _) = ir.get(r).src.as_product()?;
            let sum_ty = FinalType::sum(a.clone(), b.clone());
            return Some(ir.drop_(sum_ty, *f1));
        }
    }
    // case (injl (take iden)) (injr (take iden)) -> take iden
    if let (Op::InjL(lc), Op::InjR(rc)) = (&lo, &ro) {
        if let (Op::Take(li), Op::Take(ri)) = (&ir.get(*lc).op, &ir.get(*rc).op) {
            if matches!(ir.get(*li).op, Op::Iden) && matches!(ir.get(*ri).op, Op::Iden) {
                let (a, c) = ir.get(l).src.as_product().unwrap();
                let (b, _) = ir.get(r).src.as_product().unwrap();
                let c = c.clone();
                let sum_ty = FinalType::sum(a.clone(), b.clone());
                let id = ir.iden(sum_ty);
                return Some(ir.take(id, c));
            }
        }
    }
    // Canonical sum-hoisting: case (injl a) (injl b) -> injl (case a b)
    if let (Op::InjL(a), Op::InjL(b)) = (&lo, &ro) {
        let (_, rt) = ir.get(l).tgt.as_sum()?;
        let rt = rt.clone();
        let inner = ir.case(*a, *b);
        return Some(ir.injl(inner, rt));
    }
    if let (Op::InjR(a), Op::InjR(b)) = (&lo, &ro) {
        let (lt, _) = ir.get(l).tgt.as_sum()?;
        let lt = lt.clone();
        let inner = ir.case(*a, *b);
        return Some(ir.injr(lt, inner));
    }
    None
}

fn simplify_comp(ir: &mut DagIr, l: NodeId, r: NodeId) -> Option<NodeId> {
    let lo = ir.get(l).op.clone();
    let ro = ir.get(r).op.clone();
    let le = ir.get(l).effects;
    let re = ir.get(r).effects;

    // 1. Category identity laws
    if matches!(lo, Op::Iden) {
        return Some(r);
    }
    if matches!(ro, Op::Iden) {
        return Some(l);
    }
    // 2. comp f unit -> unit  (ONLY if f is droppable!)
    if matches!(ro, Op::Unit) && le.is_droppable() {
        return Some(ir.unit(ir.get(l).src.clone()));
    }
    // 2b. Canonical 1-bit constant: comp (unit src) (word u1) -> injl/injr (unit src) when !src.is_unit()
    if matches!(lo, Op::Unit) && !ir.get(l).src.is_unit() {
        if let Op::Word(ref w) = ro {
            if w.n() == 0 {
                let src = ir.get(l).src.clone();
                return Some(ir.const_word(src, w.shallow_clone()));
            }
        }
    }
    // 2c. Canonical sum-hoisting: comp a (injl b) -> injl (comp a b) (and injr)
    //     Floats sum injections outward so they reach enclosing case/assertl/assertr and cancel!
    if let Op::InjL(b) = ro {
        let (_, rt) = ir.get(r).tgt.as_sum()?;
        let rt = rt.clone();
        let ab = simplify_comp_or_plain(ir, l, b).unwrap_or_else(|| ir.comp(l, b));
        return Some(ir.injl(ab, rt));
    }
    if let Op::InjR(b) = ro {
        let (lt, _) = ir.get(r).tgt.as_sum()?;
        let lt = lt.clone();
        let ab = simplify_comp_or_plain(ir, l, b).unwrap_or_else(|| ir.comp(l, b));
        return Some(ir.injr(lt, ab));
    }
    // 2d. Case-continuation fusion (e.g., unwrap_left/unwrap_right or sum-producing arms):
    //     comp (case cl cr) k -> case (comp cl k) (comp cr k) when profitable.
    if let Op::Case(cl, cr) = lo {
        let is_unwrap = matches!(ro, Op::AssertL(_, _) | Op::AssertR(_, _))
            || matches!(&ro, Op::Comp(kl, kr)
                if matches!(ir.get(*kl).op, Op::Pair(p1, p2)
                    if matches!(ir.get(p1).op, Op::Iden) && matches!(ir.get(p2).op, Op::Unit))
                && matches!(ir.get(*kr).op, Op::AssertL(_, _) | Op::AssertR(_, _)));
        let arms_have_inj = matches!(ir.get(cl).op, Op::InjL(_) | Op::InjR(_))
            || matches!(ir.get(cr).op, Op::InjL(_) | Op::InjR(_));
        if is_unwrap || arms_have_inj {
            let nl = simplify_comp(ir, cl, r)
                .or_else(|| simplify_comp_or_plain(ir, cl, r))
                .unwrap_or_else(|| ir.comp(cl, r));
            let nr = simplify_comp(ir, cr, r)
                .or_else(|| simplify_comp_or_plain(ir, cr, r))
                .unwrap_or_else(|| ir.comp(cr, r));
            let orig = ir.comp(l, r);
            let cand = ir.case(nl, nr);
            if cost_of(ir, cand) < cost_of(ir, orig) {
                return Some(cand);
            }
        }
    }
    // 3. comp (comp unit c) r -> comp unit (comp c r) ONLY if r is NOT unit
    //    AND comp unit (comp f g) when f is pure constant handled by const_fold.
    // 4. comp unit (take f) / comp unit (drop f): impossible since src=Unit.
    // 5. comp f (unit_comp_word): comp f (comp unit w) -> comp unit w (if f is droppable)
    if let Op::Comp(ru, rw) = ro {
        if matches!(ir.get(ru).op, Op::Unit) && le.is_droppable() {
            let src = ir.get(l).src.clone();
            let u = ir.unit(src.clone());
            if ir.get(rw).src.is_unit() {
                if src.is_unit() {
                    return Some(rw);
                } else {
                    return Some(ir.comp(u, rw));
                }
            }
        }
    }
    // 6. comp (take f) g -> take (comp f g)  (saves 100 mWU + shrinks mid frame? Same mid, but
    //    exposes f;g fusion inside take!)
    //    Only hoist when g is a selector or small wiring or enables cancellation, so we don't break sharing.
    if let Op::Take(f) = lo {
        if ir.is_selector(r) || matches!(ro, Op::Unit | Op::Pair(_, _)) {
            let (_, rt) = ir.get(l).src.as_product().unwrap();
            let rt = rt.clone();
            if let Some(fg) = simplify_comp_or_plain(ir, f, r) {
                return Some(ir.take(fg, rt));
            }
        }
    }
    if let Op::Drop(f) = lo {
        if ir.is_selector(r) || matches!(ro, Op::Unit | Op::Pair(_, _)) {
            let (lt, _) = ir.get(l).src.as_product().unwrap();
            let lt = lt.clone();
            if let Some(fg) = simplify_comp_or_plain(ir, f, r) {
                return Some(ir.drop_(lt, fg));
            }
        }
    }
    // 7. comp (pair f g) r:
    if let Op::Pair(f, g) = lo {
        let fe = ir.get(f).effects;
        let ge = ir.get(g).effects;
        // 7-pre. Decouple untouched wide context `ctx` (>= 64 bits) out of `AssertL`/`AssertR`
        //        when the body only swaps `(opt, ctx)` -> exposes `Ctx8` streams for coalescing!
        if !fe.has_witness && !ge.has_witness && ir.get(g).tgt.bit_width() >= 64 {
            let swap_opt = match ro {
                Op::AssertR(cmr, inner) => match ir.get(inner).op {
                    Op::Pair(pa, pb) => {
                        let a_drop = matches!(ir.get(pa).op, Op::Drop(d) if matches!(ir.get(d).op, Op::Iden));
                        let b_take = matches!(ir.get(pb).op, Op::Take(t) if matches!(ir.get(t).op, Op::Iden));
                        let a_take = matches!(ir.get(pa).op, Op::Take(t) if matches!(ir.get(t).op, Op::Iden));
                        let b_drop = matches!(ir.get(pb).op, Op::Drop(d) if matches!(ir.get(d).op, Op::Iden));
                        if a_drop && b_take {
                            Some((false, cmr, true))
                        } else if a_take && b_drop {
                            Some((false, cmr, false))
                        } else {
                            None
                        }
                    }
                    _ => None,
                },
                Op::AssertL(inner, cmr) => match ir.get(inner).op {
                    Op::Pair(pa, pb) => {
                        let a_drop = matches!(ir.get(pa).op, Op::Drop(d) if matches!(ir.get(d).op, Op::Iden));
                        let b_take = matches!(ir.get(pb).op, Op::Take(t) if matches!(ir.get(t).op, Op::Iden));
                        let a_take = matches!(ir.get(pa).op, Op::Take(t) if matches!(ir.get(t).op, Op::Iden));
                        let b_drop = matches!(ir.get(pb).op, Op::Drop(d) if matches!(ir.get(d).op, Op::Iden));
                        if a_drop && b_take {
                            Some((true, cmr, true))
                        } else if a_take && b_drop {
                            Some((true, cmr, false))
                        } else {
                            None
                        }
                    }
                    _ => None,
                },
                _ => None,
            };
            if let Some((is_left, cmr, ctx_first)) = swap_opt {
                if let Some((sum_a, sum_b)) = ir.get(f).tgt.as_sum() {
                    let (sum_a, sum_b) = (sum_a.clone(), sum_b.clone());
                    let u_src = ir.unit(ir.get(f).src.clone());
                    let fu = ir.pair(f, u_src);
                    let u_ty = ir.unit_ty.clone();
                    let arm_ty = if is_left { sum_a.clone() } else { sum_b.clone() };
                    let id_arm = ir.iden(arm_ty);
                    let take_arm = ir.take(id_arm, u_ty);
                    let guard = if is_left {
                        ir.assertl(take_arm, sum_b, cmr)
                    } else {
                        ir.assertr(sum_a, cmr, take_arm)
                    };
                    let check_opt = ir.comp(fu, guard);
                    let cand = if ctx_first {
                        ir.pair(g, check_opt)
                    } else {
                        ir.pair(check_opt, g)
                    };
                    let orig = ir.comp(l, r);
                    if ty_eq(&ir.get(cand).src, &ir.get(orig).src)
                        && ty_eq(&ir.get(cand).tgt, &ir.get(orig).tgt)
                    {
                        return Some(cand);
                    }
                }
            }
        }
        // 7a. comp (pair f g) (take h) -> comp f h  (if g droppable)
        if let Op::Take(h) = ro {
            if ge.is_droppable() {
                let cand = simplify_comp_or_plain(ir, f, h).unwrap_or_else(|| ir.comp(f, h));
                return Some(cand);
            }
            // Even if g may_fail, if g is unit: comp (pair f unit) (take iden) -> f
            if matches!(ir.get(g).op, Op::Unit) && matches!(ir.get(h).op, Op::Iden) {
                return Some(f);
            }
        }
        // 7b. comp (pair f g) (drop h) -> comp g h  (if f droppable)
        if let Op::Drop(h) = ro {
            if fe.is_droppable() {
                let cand = simplify_comp_or_plain(ir, g, h).unwrap_or_else(|| ir.comp(g, h));
                return Some(cand);
            }
            if matches!(ir.get(f).op, Op::Unit) && matches!(ir.get(h).op, Op::Iden) {
                return Some(g);
            }
            // comp (pair e unit) (drop iden) -> comp e unit
            if matches!(ir.get(g).op, Op::Unit) && matches!(ir.get(h).op, Op::Iden) {
                let u = ir.unit(ir.get(f).tgt.clone());
                return Some(ir.comp(f, u));
            }
        }
        // 7c. Unconditional (even with may_fail!):
        //     comp (pair f g) (pair (take h) (drop k)) -> pair (comp f h) (comp g k)
        //     comp (pair f g) (pair (drop k) (take h)) -> pair (comp g k) (comp f h)
        if let Op::Pair(rl, rr) = ro {
            if let (Op::Take(h), Op::Drop(k)) = (ir.get(rl).op.clone(), ir.get(rr).op.clone()) {
                let fh = simplify_comp_or_plain(ir, f, h).unwrap_or_else(|| ir.comp(f, h));
                let gk = simplify_comp_or_plain(ir, g, k).unwrap_or_else(|| ir.comp(g, k));
                return Some(ir.pair(fh, gk));
            }
            if let (Op::Drop(k), Op::Take(h)) = (ir.get(rl).op.clone(), ir.get(rr).op.clone()) {
                let gk = simplify_comp_or_plain(ir, g, k).unwrap_or_else(|| ir.comp(g, k));
                let fh = simplify_comp_or_plain(ir, f, h).unwrap_or_else(|| ir.comp(f, h));
                return Some(ir.pair(gk, fh));
            }
        }
        // 7d. Sum beta: comp (pair (injl x) g) (case cl cr) -> comp (pair x g) cl
        if let Op::Case(cl, cr) = ro {
            if let Op::InjL(x) = ir.get(f).op.clone() {
                let p = ir.pair(x, g);
                return Some(ir.comp(p, cl));
            }
            if let Op::InjR(x) = ir.get(f).op.clone() {
                let p = ir.pair(x, g);
                return Some(ir.comp(p, cr));
            }
            // Constant 1-bit word selector: comp (pair (word u1) g) (case cl cr)
            if let Some(w) = ir.is_const_word(f) {
                if w.n() == 0 {
                    let bit = w.iter().next().unwrap_or(false);
                    let u = ir.unit(ir.get(f).src.clone());
                    let p = ir.pair(u, g);
                    return Some(ir.comp(p, if bit { cr } else { cl }));
                }
            }
            // Boolean flip / complement_1 fusion: comp (pair (comp b flip) g) (case cl cr) -> comp (pair b g) (case cr cl)
            if let Op::Comp(b, flip) = ir.get(f).op.clone() {
                if is_bool_flip(ir, flip) {
                    let p = ir.pair(b, g);
                    let sw = ir.case(cr, cl);
                    return Some(ir.comp(p, sw));
                }
                if is_bool_id(ir, flip) {
                    let p = ir.pair(b, g);
                    let c_node = ir.case(cl, cr);
                    return Some(ir.comp(p, c_node));
                }
            }
        }
        // 7e. AssertL/AssertR beta
        if let Op::AssertL(cl, _) = ro {
            if let Op::InjL(x) = ir.get(f).op.clone() {
                let p = ir.pair(x, g);
                return Some(ir.comp(p, cl));
            }
        }
        if let Op::AssertR(_, cr) = ro {
            if let Op::InjR(x) = ir.get(f).op.clone() {
                let p = ir.pair(x, g);
                return Some(ir.comp(p, cr));
            }
        }
        // 7f. General linear selector-pair pushdown!
        //     If `r` is a pure wiring tree of `pair`/`take`/`drop`/`iden`/`unit` referencing
        //     left `f` at most once and right `g` at most once (when either has effects),
        //     inline `comp (pair f g) r` directly to KILL the intermediate Comp frame!
        if ir.is_pure_wiring(r) {
            let (fl_uses, gr_uses) = count_lr_uses(ir, r);
            let f_ok = if fe.is_duplicable() { fl_uses <= 3 } else { fl_uses == 1 };
            let g_ok = if ge.is_duplicable() { gr_uses <= 3 } else { gr_uses == 1 };
            if f_ok && g_ok && (fl_uses + gr_uses) <= 4 {
                if let Some(inlined) = inline_pair_wiring(ir, f, g, r) {
                    let orig = ir.comp(l, r);
                    if cost_of(ir, inlined) < cost_of(ir, orig) {
                        return Some(inlined);
                    }
                }
            }
        }
    }
    // 7g. Unconditional comp/pair/iden/const fusion (even when `f` or `side` may fail!):
    //     comp f (pair iden side) -> pair f side'
    //     comp f (pair side iden) -> pair side' f
    //     comp f (comp (pair iden side) h) -> comp (pair f side') h
    //     comp f (comp (pair side iden) h) -> comp (pair side' f) h
    if let Op::Pair(p1, p2) = ro {
        if let Some(cand) = try_fuse_pair_iden_const(ir, l, r, p1, p2, None) {
            return Some(cand);
        }
    }
    if let Op::Comp(rp, rh) = ro {
        if matches!(
            ir.get(rh).op,
            Op::Jet(_) | Op::Case(_, _) | Op::AssertL(_, _) | Op::AssertR(_, _) | Op::Disconnect(_, _)
        ) {
            if let Op::Pair(p1, p2) = ir.get(rp).op.clone() {
                if let Some(cand) = try_fuse_pair_iden_const(ir, l, r, p1, p2, Some(rh)) {
                    return Some(cand);
                }
            }
        }
    }
    // 8. Reassociation: if l = comp a b and r is a pure selector or pair-selector that can cancel b:
    if let Op::Comp(a, b) = lo {
        if let Some(br) = try_simplify_pair_only(ir, b, r) {
            let orig_br = ir.comp(b, r);
            if cost_of(ir, br) < cost_of(ir, orig_br) {
                return Some(ir.comp(a, br));
            }
        }
        // Also: comp (comp a (injl x)) (case ...) handled via pair.
    }
    let _ = re;
    None
}

fn try_simplify_pair_only(ir: &mut DagIr, l: NodeId, r: NodeId) -> Option<NodeId> {
    let lo = ir.get(l).op.clone();
    let ro = ir.get(r).op.clone();
    if matches!(lo, Op::Iden) {
        return Some(r);
    }
    if matches!(ro, Op::Iden) {
        return Some(l);
    }
    if let Op::Pair(f, g) = lo {
        if let Op::Take(h) = ro {
            if ir.get(g).effects.is_droppable() {
                return Some(simplify_comp_or_plain(ir, f, h).unwrap_or_else(|| ir.comp(f, h)));
            }
        }
        if let Op::Drop(h) = ro {
            if ir.get(f).effects.is_droppable() {
                return Some(simplify_comp_or_plain(ir, g, h).unwrap_or_else(|| ir.comp(g, h)));
            }
        }
        if let Op::Pair(rl, rr) = ro {
            if let (Op::Take(h), Op::Drop(k)) = (ir.get(rl).op.clone(), ir.get(rr).op.clone()) {
                let fh = simplify_comp_or_plain(ir, f, h).unwrap_or_else(|| ir.comp(f, h));
                let gk = simplify_comp_or_plain(ir, g, k).unwrap_or_else(|| ir.comp(g, k));
                return Some(ir.pair(fh, gk));
            }
            if let (Op::Drop(k), Op::Take(h)) = (ir.get(rl).op.clone(), ir.get(rr).op.clone()) {
                let gk = simplify_comp_or_plain(ir, g, k).unwrap_or_else(|| ir.comp(g, k));
                let fh = simplify_comp_or_plain(ir, f, h).unwrap_or_else(|| ir.comp(f, h));
                return Some(ir.pair(gk, fh));
            }
        }
    }
    None
}

fn simplify_comp_or_plain(ir: &mut DagIr, l: NodeId, r: NodeId) -> Option<NodeId> {
    if matches!(ir.get(l).op, Op::Iden) {
        return Some(r);
    }
    if matches!(ir.get(r).op, Op::Iden) {
        return Some(l);
    }
    if matches!(ir.get(r).op, Op::Unit) && ir.get(l).effects.is_droppable() {
        return Some(ir.unit(ir.get(l).src.clone()));
    }
    if let (Op::Pair(f, g), Op::Take(h)) = (ir.get(l).op.clone(), ir.get(r).op.clone()) {
        if ir.get(g).effects.is_droppable() {
            return Some(simplify_comp_or_plain(ir, f, h).unwrap_or_else(|| ir.comp(f, h)));
        }
    }
    if let (Op::Pair(f, g), Op::Drop(h)) = (ir.get(l).op.clone(), ir.get(r).op.clone()) {
        if ir.get(f).effects.is_droppable() {
            return Some(simplify_comp_or_plain(ir, g, h).unwrap_or_else(|| ir.comp(g, h)));
        }
    }
    if let Op::Take(f) = ir.get(l).op.clone() {
        if ir.is_selector(r) {
            let (_, rt) = ir.get(l).src.as_product().unwrap();
            let rt = rt.clone();
            let inner = simplify_comp_or_plain(ir, f, r).unwrap_or_else(|| ir.comp(f, r));
            return Some(ir.take(inner, rt));
        }
    }
    if let Op::Drop(f) = ir.get(l).op.clone() {
        if ir.is_selector(r) {
            let (lt, _) = ir.get(l).src.as_product().unwrap();
            let lt = lt.clone();
            let inner = simplify_comp_or_plain(ir, f, r).unwrap_or_else(|| ir.comp(f, r));
            return Some(ir.drop_(lt, inner));
        }
    }
    None
}

/// Count how many times a pure wiring node reads from left (`Take`) vs right (`Drop`).
fn count_lr_uses(ir: &DagIr, wiring: NodeId) -> (usize, usize) {
    match ir.get(wiring).op {
        Op::Unit => (0, 0),
        Op::Iden => (1, 1),
        Op::Take(_) => (1, 0),
        Op::Drop(_) => (0, 1),
        Op::Pair(l, r) => {
            let (a1, b1) = count_lr_uses(ir, l);
            let (a2, b2) = count_lr_uses(ir, r);
            (a1 + a2, b1 + b2)
        }
        _ => (99, 99),
    }
}

/// Inline `comp (pair f g) wiring` where `wiring` is pure `pair`/`take`/`drop`/`iden`/`unit`.
fn inline_pair_wiring(ir: &mut DagIr, f: NodeId, g: NodeId, wiring: NodeId) -> Option<NodeId> {
    let op = ir.get(wiring).op.clone();
    match op {
        Op::Unit => Some(ir.unit(ir.get(f).src.clone())),
        Op::Iden => Some(ir.pair(f, g)),
        Op::Take(h) => {
            if matches!(ir.get(h).op, Op::Iden) {
                Some(f)
            } else {
                Some(simplify_comp_or_plain(ir, f, h).unwrap_or_else(|| ir.comp(f, h)))
            }
        }
        Op::Drop(h) => {
            if matches!(ir.get(h).op, Op::Iden) {
                Some(g)
            } else {
                Some(simplify_comp_or_plain(ir, g, h).unwrap_or_else(|| ir.comp(g, h)))
            }
        }
        Op::Pair(wl, wr) => {
            let nl = inline_pair_wiring(ir, f, g, wl)?;
            let nr = inline_pair_wiring(ir, f, g, wr)?;
            Some(ir.pair(nl, nr))
        }
        _ => None,
    }
}

fn is_bit_val(ir: &DagIr, id: NodeId) -> Option<bool> {
    match ir.get(id).op {
        Op::InjL(c) => {
            if matches!(ir.get(c).op, Op::Unit) {
                Some(false)
            } else {
                None
            }
        }
        Op::InjR(c) => {
            if matches!(ir.get(c).op, Op::Unit) {
                Some(true)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_bool_flip(ir: &DagIr, id: NodeId) -> bool {
    if let Op::Jet(j) = ir.get(id).op {
        let name = j.to_string();
        let short = name.rsplit("::").next().unwrap_or(&name);
        if short == "complement_1" {
            return true;
        }
    }
    if let Op::Comp(p, c) = ir.get(id).op {
        if let (Op::Pair(id1, u), Op::Case(l, r)) = (ir.get(p).op.clone(), ir.get(c).op.clone()) {
            return matches!(ir.get(id1).op, Op::Iden)
                && matches!(ir.get(u).op, Op::Unit)
                && is_bit_val(ir, l) == Some(true)
                && is_bit_val(ir, r) == Some(false);
        }
    }
    false
}

fn is_bool_id(ir: &DagIr, id: NodeId) -> bool {
    if let Op::Comp(p, c) = ir.get(id).op {
        if let (Op::Pair(id1, u), Op::Case(l, r)) = (ir.get(p).op.clone(), ir.get(c).op.clone()) {
            return matches!(ir.get(id1).op, Op::Iden)
                && matches!(ir.get(u).op, Op::Unit)
                && is_bit_val(ir, l) == Some(false)
                && is_bit_val(ir, r) == Some(true);
        }
    }
    false
}

/// If `g` ignores its input (`Unit`, `Word`, `Comp(Unit, g0)`, or unit-src `Jet`),
/// retarget it to `new_src`.
fn retarget_input_independent(
    ir: &mut DagIr,
    g: NodeId,
    new_src: &Arc<FinalType>,
) -> Option<NodeId> {
    match ir.get(g).op.clone() {
        Op::Unit => Some(ir.unit(new_src.clone())),
        Op::Word(w) => Some(ir.const_word(new_src.clone(), w)),
        Op::Comp(u, g0) if matches!(ir.get(u).op, Op::Unit) && ir.get(g0).src.is_unit() => {
            if new_src.is_unit() {
                Some(g0)
            } else {
                let nu = ir.unit(new_src.clone());
                Some(ir.comp(nu, g0))
            }
        }
        Op::Jet(_) if ir.get(g).src.is_unit() => {
            if new_src.is_unit() {
                Some(g)
            } else {
                let nu = ir.unit(new_src.clone());
                Some(ir.comp(nu, g))
            }
        }
        _ => None,
    }
}

/// Fuse `comp l (pair p1 p2)` (or `comp l (comp (pair p1 p2) rh)`) when one side is `Iden`
/// and the other is input-independent. Mirrors `Rules.comp_pair_iden_comp_unit` & duals.
fn try_fuse_pair_iden_const(
    ir: &mut DagIr,
    l: NodeId,
    r: NodeId,
    p1: NodeId,
    p2: NodeId,
    rh: Option<NodeId>,
) -> Option<NodeId> {
    let le = ir.get(l).effects;
    let f_src = ir.get(l).src.clone();
    let (iden_left, side) = if matches!(ir.get(p1).op, Op::Iden) {
        (true, p2)
    } else if matches!(ir.get(p2).op, Op::Iden) {
        (false, p1)
    } else {
        return None;
    };
    if le.has_witness && ir.get(side).effects.has_witness {
        return None;
    }
    let side_re = retarget_input_independent(ir, side, &f_src)?;
    let orig = ir.comp(l, r);
    let p = if iden_left {
        ir.pair(l, side_re)
    } else {
        ir.pair(side_re, l)
    };
    let cand = match rh {
        None => p,
        Some(h) => simplify_comp_or_plain(ir, p, h).unwrap_or_else(|| ir.comp(p, h)),
    };
    if cost_of(ir, cand) < cost_of(ir, orig) {
        Some(cand)
    } else {
        None
    }
}

/// Hoist `take`/`drop` across an input-independent sibling (`Unit`, `Word`, `Comp(Unit, g0)`,
/// or unit-sourced `Jet`), matching `Rules.pair_{take,drop}_{unit,comp_unit}_hoist`.
fn try_hoist_cursor_over_const(ir: &mut DagIr, l: NodeId, r: NodeId) -> Option<NodeId> {
    let lo = ir.get(l).op.clone();
    let ro = ir.get(r).op.clone();
    let le = ir.get(l).effects;
    let re = ir.get(r).effects;
    // Never hoist if the constant side carries a witness (none of retarget_input_independent do,
    // but keep the guard explicit).
    match (lo, ro) {
        (Op::Take(f), _) if !re.has_witness => {
            let (a_ty, b_ty) = ir.get(l).src.as_product()?;
            let (a_ty, b_ty) = (a_ty.clone(), b_ty.clone());
            let r_re = retarget_input_independent(ir, r, &a_ty)?;
            let inner = simplify_pair(ir, f, r_re).unwrap_or_else(|| ir.pair(f, r_re));
            Some(ir.take(inner, b_ty))
        }
        (_, Op::Take(g)) if !le.has_witness => {
            let (a_ty, b_ty) = ir.get(r).src.as_product()?;
            let (a_ty, b_ty) = (a_ty.clone(), b_ty.clone());
            let l_re = retarget_input_independent(ir, l, &a_ty)?;
            let inner = simplify_pair(ir, l_re, g).unwrap_or_else(|| ir.pair(l_re, g));
            Some(ir.take(inner, b_ty))
        }
        (Op::Drop(f), _) if !re.has_witness => {
            let (a_ty, b_ty) = ir.get(l).src.as_product()?;
            let (a_ty, b_ty) = (a_ty.clone(), b_ty.clone());
            let r_re = retarget_input_independent(ir, r, &b_ty)?;
            let inner = simplify_pair(ir, f, r_re).unwrap_or_else(|| ir.pair(f, r_re));
            Some(ir.drop_(a_ty, inner))
        }
        (_, Op::Drop(g)) if !le.has_witness => {
            let (a_ty, b_ty) = ir.get(r).src.as_product()?;
            let (a_ty, b_ty) = (a_ty.clone(), b_ty.clone());
            let l_re = retarget_input_independent(ir, l, &b_ty)?;
            let inner = simplify_pair(ir, l_re, g).unwrap_or_else(|| ir.pair(l_re, g));
            Some(ir.drop_(a_ty, inner))
        }
        _ => None,
    }
}

/// Bottom-up gated pass that hoists `take`/`drop` across input-independent constant siblings.
/// Kept separate from `run_algebraic_once` because hoisting can type-split shared `Comp(Unit, w)`
/// constants and grow DAG size unless gated by `accept_if_better_wu_with_prune`.
pub fn run_cursor_hoist_over_const(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
    let order = ir.post_order(root);
    let mut memo: HashMap<NodeId, NodeId> = HashMap::with_capacity(order.len());
    let mut changes = 0usize;

    for id in order {
        let info = ir.get(id).clone();
        let rebuilt = match info.op {
            Op::Pair(l, r) => {
                let l2 = *memo.get(&l).unwrap_or(&l);
                let r2 = *memo.get(&r).unwrap_or(&r);
                if let Some(hoisted) = try_hoist_cursor_over_const(ir, l2, r2) {
                    changes += 1;
                    hoisted
                } else {
                    ir.pair(l2, r2)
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
    use simplicity::jet::Elements;
    use simplicity::types::Final;
    use simplicity::{BitMachine, Cmr, Value};

    fn eval(ir: &DagIr, root: NodeId, inp: &Value) -> Result<Value, String> {
        let redeem = ir.to_redeem(root)?;
        let env = simplicityhl::dummy_env::dummy();
        let mut mac = BitMachine::for_program(&redeem).map_err(|e| e.to_string())?;
        mac.input(inp).map_err(|e| e.to_string())?;
        mac.exec(&redeem, &env).map_err(|e| e.to_string())
    }

    #[test]
    fn comp_pair_iden_const_fuses_may_fail_and_cuts_mwu() {
        // Construct f: ((1+1) * 1) -> 2^32 using assertl (may_fail = true, no witness).
        // Non-unit output exercises the real `Iden(B)` + `Comp` frame savings.
        let mut ir = DagIr::new();
        let unit_ty = Final::unit();
        let word32_val = Value::u32(0x1234_5678).to_word().unwrap();
        let w32_src = ir.const_word(Final::product(unit_ty.clone(), unit_ty.clone()), word32_val);
        let f = ir.assertl(w32_src, unit_ty.clone(), Cmr::unit());
        assert!(ir.get(f).effects.may_fail);
        let b_ty = ir.get(f).tgt.clone();

        // side = comp unit (word 0x42 : 2^8)
        let word_val = Value::u8(0x42).to_word().unwrap();
        let word_u8 = ir.const_word(unit_ty.clone(), word_val);
        let u_b = ir.unit(b_ty.clone());
        let side = ir.comp(u_b, word_u8);
        let iden_b = ir.iden(b_ty);
        let p_rhs = ir.pair(iden_b, side);
        let orig = ir.comp(f, p_rhs);

        let orig_cost = cost_of(&ir, orig);
        let (opt, changes) = run_algebraic_once(&mut ir, orig);
        assert!(changes > 0, "expected comp_pair_iden_comp_unit to fire");
        let opt_cost = cost_of(&ir, opt);
        assert!(
            opt_cost < orig_cost,
            "expected cost drop: {orig_cost} -> {opt_cost}"
        );

        // Verify semantic equivalence on both inputs: left (succeeds) and right (fails).
        let ok_inp = Value::product(Value::left(Value::unit(), unit_ty.clone()), Value::unit());
        let bad_inp = Value::product(Value::right(unit_ty, Value::unit()), Value::unit());
        assert_eq!(eval(&ir, orig, &ok_inp).unwrap(), eval(&ir, opt, &ok_inp).unwrap());
        assert!(eval(&ir, orig, &bad_inp).is_err());
        assert!(eval(&ir, opt, &bad_inp).is_err());
        let _ = std::marker::PhantomData::<Elements>;
    }

    #[test]
    fn hoist_cursor_over_const_merges_take_chain_and_cuts_mwu() {
        let mut ir = DagIr::new();
        let w8 = ir.word(Value::u8(0).to_word().unwrap());
        let u8_ty = ir.get(w8).tgt.clone();
        let w16 = ir.word(Value::u16(0).to_word().unwrap());
        let u16_ty = ir.get(w16).tgt.clone();
        let a_ty = Final::product(u8_ty.clone(), u8_ty.clone());
        let b_ty = u16_ty.clone();
        let ab_ty = Final::product(a_ty.clone(), b_ty.clone());

        let id8 = ir.iden(u8_ty.clone());
        let take_l = ir.take(id8, u8_ty.clone());
        let take_r = ir.drop_(u8_ty.clone(), id8);
        let t1 = ir.take(take_l, b_ty.clone());
        let t2 = ir.take(take_r, b_ty.clone());

        let w = ir.const_word(ab_ty.clone(), Value::u8(0x5a).to_word().unwrap());
        let inner_p = ir.pair(w, t2);
        let orig = ir.pair(t1, inner_p);

        let orig_cost = cost_of(&ir, orig);
        let (hoisted, ch1) = run_cursor_hoist_over_const(&mut ir, orig);
        let (opt, ch2) = run_algebraic_once(&mut ir, hoisted);
        assert!(ch1 + ch2 > 0, "expected cursor hoisting over constant to fire");
        assert!(
            matches!(ir.get(opt).op, Op::Take(_)),
            "expected single outer Take"
        );
        let opt_cost = cost_of(&ir, opt);
        assert!(
            opt_cost < orig_cost,
            "expected cost drop: {orig_cost} -> {opt_cost}"
        );

        for (x, y, z) in [(0x12u8, 0x34u8, 0xbeefu16), (0xff, 0x00, 0x1234)] {
            let inp = Value::product(
                Value::product(Value::u8(x), Value::u8(y)),
                Value::u16(z),
            );
            assert_eq!(
                eval(&ir, orig, &inp).unwrap(),
                eval(&ir, opt, &inp).unwrap()
            );
        }
    }

    #[test]
    fn assertr_comp_hoist_and_swap_ctx_exposes_ctx8_stream() {
        let unit_ty = FinalType::unit();
        let u64_ty = FinalType::two_two_n(6).unwrap();
        let opt_ty = FinalType::sum(unit_ty.clone(), u64_ty.clone());
        let src_ty = FinalType::product(opt_ty.clone(), u64_ty.clone());
        let cmr = simplicity::Cmr::from_byte_array([0x22; 32]);

        let mut ir = DagIr::new();
        // 1. Test `assertr_comp_hoist`: AssertR(cmr, Comp(Pair(Drop(Iden), Take(Iden)), eq_64))
        let id_opt = ir.iden(opt_ty.clone());
        let id_ctx = ir.iden(u64_ty.clone());
        let opt_sel = ir.take(id_opt, u64_ty.clone());
        let ctx_sel = ir.drop_(opt_ty.clone(), id_ctx);
        let id_u64 = ir.iden(u64_ty.clone());
        let inner_take = ir.take(id_u64, u64_ty.clone());
        let inner_drop = ir.drop_(u64_ty.clone(), id_u64);
        let swap_body = ir.pair(inner_drop, inner_take);
        let eq_j: simplicity::jet::Elements = "eq_64".parse().unwrap();
        let eq_n = ir.jet(eq_j);
        let body_with_jet = ir.comp(swap_body, eq_n);
        let ar = ir.assertr(unit_ty.clone(), cmr, body_with_jet);
        let pair_in = ir.pair(opt_sel, ctx_sel);
        let orig = ir.comp(pair_in, ar);

        let (opt, ch) = run_algebraic_once(&mut ir, orig);
        assert!(ch >= 1, "expected assertr_comp_hoist + swap_ctx to fire");
        assert!(ty_eq(&ir.get(opt).src, &src_ty));

        let v_some = Value::product(
            Value::right(unit_ty.clone(), Value::u64(0x1234)),
            Value::u64(0x1234),
        );
        assert_eq!(eval(&ir, opt, &v_some).unwrap(), eval(&ir, orig, &v_some).unwrap());
        let v_none = Value::product(
            Value::left(Value::unit(), u64_ty),
            Value::u64(0x1234),
        );
        assert!(eval(&ir, orig, &v_none).is_err());
        assert!(eval(&ir, opt, &v_none).is_err());
    }
}
