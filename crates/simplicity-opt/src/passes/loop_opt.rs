//! Pass 5: Selective Cost-Bound `for_while` Skeleton Specialization & Constant-Bit Folding.
//!
//! Targets the #1 remaining cost sink in `SimplicityHL` cost-bound loops (`hl_hash_loop`,
//! `shrincs_stateful`, `shrincs_stateless`, `pq_lamport`):
//!
//! `SimplicityHL` compiles `for_while::<f>` via recursive `for_while_0`:
//! ```text
//!   for_while_0 f := (OH & (IH & false); f) & IH; case (injl OH) (OH & (IH & true); f)
//! ```
//! By selectively pushing the **static** `false`/`true` loop-counter bit into the inner
//! `f` body (under a strict node budget), combined with **partial bit-level constant folding**:
//! - `all_N` applied to any bit-tuple containing a statically known `0` bit folds to `false`!
//! - `some_N` applied to any bit-tuple containing a statically known `1` bit folds to `true`!
//! - `case` on that folded `false`/`true` drops the dead branch (e.g., `sha_256_ctx_8_finalize`
//!   disappears from 255 of 256 iterations in `hash_loop`!) and kills its giant `Comp` frame!
//!
//! Strictly gated: only accepted when `cost(new) < cost(old)` and `tx_weight_wu` does not regress.

use std::collections::HashMap;

use simplicity::Value;

use crate::ir::{DagIr, NodeId, Op};
use crate::passes::algebraic::run_algebraic_once;
use crate::passes::env_narrow::run_env_narrow;
use crate::passes::{ir_cost as cost_of, ty_eq};

/// True if `id` structurally contains a known `0` bit (`injl unit` / `comp unit (injl unit)` / `Word` with a 0 bit).
fn contains_zero_bit(ir: &DagIr, id: NodeId, depth: usize) -> bool {
    if depth > 12 {
        return false;
    }
    match ir.get(id).op.clone() {
        Op::InjL(c) => matches!(ir.get(c).op, Op::Unit),
        Op::Word(w) => w.iter().any(|b| !b),
        Op::Pair(l, r) => {
            if !ir.get(l).effects.is_droppable() && !ir.get(r).effects.is_droppable() {
                return false;
            }
            (contains_zero_bit(ir, l, depth + 1) && ir.get(r).effects.is_droppable())
                || (contains_zero_bit(ir, r, depth + 1) && ir.get(l).effects.is_droppable())
        }
        Op::Comp(l, r) => {
            if matches!(ir.get(l).op, Op::Unit) {
                contains_zero_bit(ir, r, depth + 1)
            } else {
                false
            }
        }
        Op::Take(c) | Op::Drop(c) => contains_zero_bit(ir, c, depth + 1),
        _ => false,
    }
}

/// True if `id` structurally contains a known `1` bit (and sibling is droppable).
fn contains_one_bit(ir: &DagIr, id: NodeId, depth: usize) -> bool {
    if depth > 12 {
        return false;
    }
    match ir.get(id).op.clone() {
        Op::InjR(c) => matches!(ir.get(c).op, Op::Unit),
        Op::Word(w) => w.iter().any(|b| b),
        Op::Pair(l, r) => {
            (contains_one_bit(ir, l, depth + 1) && ir.get(r).effects.is_droppable())
                || (contains_one_bit(ir, r, depth + 1) && ir.get(l).effects.is_droppable())
        }
        Op::Comp(l, r) => {
            if matches!(ir.get(l).op, Op::Unit) {
                contains_one_bit(ir, r, depth + 1)
            } else {
                false
            }
        }
        Op::Take(c) | Op::Drop(c) => contains_one_bit(ir, c, depth + 1),
        _ => false,
    }
}

/// Partial bit-level constant folding (`all_N` / `some_N` / `eq_N` / `is_zero_N`) inside loops.
pub fn run_partial_bit_fold(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
    let mut memo: HashMap<NodeId, NodeId> = HashMap::new();
    let mut changes = 0usize;
    let order = ir.post_order(root);

    for id in order {
        let info = ir.get(id).clone();
        let rebuilt = match info.op {
            Op::Comp(l, r) => {
                let l = *memo.get(&l).unwrap_or(&l);
                let r = *memo.get(&r).unwrap_or(&r);
                let orig = ir.comp(l, r);
                if let Op::Jet(j) = ir.get(r).op {
                    let jname = j.to_string();
                    let short = jname.rsplit("::").next().unwrap_or(&jname);
                    if short.starts_with("all_") && ir.get(l).effects.is_droppable() && contains_zero_bit(ir, l, 0) {
                        changes += 1;
                        let bit0 = Value::u1(0).to_word().unwrap();
                        ir.const_word(ir.get(l).src.clone(), bit0)
                    } else if short.starts_with("some_") && ir.get(l).effects.is_droppable() && contains_one_bit(ir, l, 0) {
                        changes += 1;
                        let bit1 = Value::u1(1).to_word().unwrap();
                        ir.const_word(ir.get(l).src.clone(), bit1)
                    } else if short.starts_with("is_zero_") && ir.get(l).effects.is_droppable() && contains_one_bit(ir, l, 0) {
                        changes += 1;
                        let bit0 = Value::u1(0).to_word().unwrap();
                        ir.const_word(ir.get(l).src.clone(), bit0)
                    } else {
                        orig
                    }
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

/// True if `id` is a `for_while_0`-style `Comp(w, body)` where `w` injects at least one
/// constant bit (`false`/`true` = `InjL(Unit)`/`InjR(Unit)` or `Word`) into `body`!
fn has_const_bit_in_arg(ir: &DagIr, id: NodeId, depth: usize) -> bool {
    if depth > 6 {
        return false;
    }
    match ir.get(id).op.clone() {
        Op::InjL(c) | Op::InjR(c) => matches!(ir.get(c).op, Op::Unit),
        Op::Word(_) => true,
        Op::Pair(l, r) => has_const_bit_in_arg(ir, l, depth + 1) || has_const_bit_in_arg(ir, r, depth + 1),
        Op::Comp(l, r) => matches!(ir.get(l).op, Op::Unit) && has_const_bit_in_arg(ir, r, depth + 1),
        _ => false,
    }
}

/// Push a static argument-packing `w` containing constant bits through `body`
/// (limited depth/budget) to expose `all_N`/`some_N`/`case` constant folding!
fn specialize_const_arg(
    ir: &mut DagIr,
    w: NodeId,
    body: NodeId,
    budget: &mut usize,
    depth: usize,
) -> Option<NodeId> {
    if *budget == 0 || depth > 14 {
        return None;
    }
    *budget -= 1;

    let w_op = ir.get(w).op.clone();
    let w_src = ir.get(w).src.clone();
    let b_info = ir.get(body).clone();

    // If `body` is a pure `all_N`/`some_N`/`is_zero_N` jet and `w` carries a killing constant bit, fold directly!
    if let Op::Jet(j) = b_info.op {
        let jname = j.to_string();
        let short = jname.rsplit("::").next().unwrap_or(&jname);
        if short.starts_with("all_") && ir.get(w).effects.is_droppable() && contains_zero_bit(ir, w, 0) {
            let bit0 = Value::u1(0).to_word().unwrap();
            return Some(ir.const_word(w_src, bit0));
        }
        if short.starts_with("some_") && ir.get(w).effects.is_droppable() && contains_one_bit(ir, w, 0) {
            let bit1 = Value::u1(1).to_word().unwrap();
            return Some(ir.const_word(w_src, bit1));
        }
        if short.starts_with("is_zero_") && ir.get(w).effects.is_droppable() && contains_one_bit(ir, w, 0) {
            let bit0 = Value::u1(0).to_word().unwrap();
            return Some(ir.const_word(w_src, bit0));
        }
        return Some(ir.comp(w, body));
    }

    match b_info.op {
        Op::Iden => Some(w),
        Op::Unit => Some(ir.unit(w_src)),
        Op::Word(val) => Some(ir.const_word(w_src, val)),
        Op::Witness { id, name, value } => {
            Some(ir.witness_with_id_named(id, w_src, b_info.tgt, name, value))
        }
        Op::Fail(e) => Some(ir.fail(w_src, b_info.tgt, e)),
        Op::Take(c) => match w_op {
            Op::Pair(wl, wr) if ir.get(wr).effects.is_droppable() => {
                specialize_const_arg(ir, wl, c, budget, depth + 1)
            }
            _ => Some(ir.comp(w, body)),
        },
        Op::Drop(c) => match w_op {
            Op::Pair(wl, wr) if ir.get(wl).effects.is_droppable() => {
                specialize_const_arg(ir, wr, c, budget, depth + 1)
            }
            _ => Some(ir.comp(w, body)),
        },
        Op::Pair(bl, br) => {
            let nl = specialize_const_arg(ir, w, bl, budget, depth + 1)?;
            let nr = specialize_const_arg(ir, w, br, budget, depth + 1)?;
            if ty_eq(&ir.get(nl).src, &ir.get(nr).src) {
                Some(ir.pair(nl, nr))
            } else {
                None
            }
        }
        Op::InjL(c) => {
            let (_, rt) = b_info.tgt.as_sum()?;
            let nc = specialize_const_arg(ir, w, c, budget, depth + 1)?;
            Some(ir.injl(nc, rt.clone()))
        }
        Op::InjR(c) => {
            let (lt, _) = b_info.tgt.as_sum()?;
            let nc = specialize_const_arg(ir, w, c, budget, depth + 1)?;
            Some(ir.injr(lt.clone(), nc))
        }
        Op::Comp(b1, b2) => {
            let nb1 = specialize_const_arg(ir, w, b1, budget, depth + 1)?;
            if !ty_eq(&ir.get(nb1).tgt, &ir.get(b2).src) {
                return None;
            }
            // If nb1 itself now carries a constant bit (e.g., folded `all_8` -> `0` or `pair(..., false)`),
            // continue specializing into b2!
            if has_const_bit_in_arg(ir, nb1, 0) {
                if let Some(fused) = specialize_const_arg(ir, nb1, b2, budget, depth + 1) {
                    let orig = ir.comp(nb1, b2);
                    if cost_of(ir, fused) < cost_of(ir, orig) {
                        return Some(fused);
                    }
                }
            }
            Some(ir.comp(nb1, b2))
        }
        Op::Case(cl, cr) => match w_op {
            Op::Pair(ws, we) => {
                // Static branch elimination!
                if let Op::InjL(wa) = ir.get(ws).op.clone() {
                    let p = ir.pair(wa, we);
                    return Some(specialize_const_arg(ir, p, cl, budget, depth + 1).unwrap_or_else(|| ir.comp(p, cl)));
                }
                if let Op::InjR(wb) = ir.get(ws).op.clone() {
                    let p = ir.pair(wb, we);
                    return Some(specialize_const_arg(ir, p, cr, budget, depth + 1).unwrap_or_else(|| ir.comp(p, cr)));
                }
                if let Some(w_word) = ir.is_const_word(ws) {
                    if w_word.n() == 0 {
                        let bit = w_word.iter().next().unwrap_or(false);
                        let u = ir.unit(w_src);
                        let p = ir.pair(u, we);
                        let arm = if bit { cr } else { cl };
                        return Some(specialize_const_arg(ir, p, arm, budget, depth + 1).unwrap_or_else(|| ir.comp(p, arm)));
                    }
                }
                Some(ir.comp(w, body))
            }
            _ => Some(ir.comp(w, body)),
        },
        _ => Some(ir.comp(w, body)),
    }
}

/// Run selective `for_while` constant-bit specialization + partial bit folding.
/// Strictly accepts only rewrites that lower exact `mWU` cost.
pub fn run_loop_opt(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
    let mut total_changes = 0usize;
    let mut cur = root;

    for _round in 0..6 {
        let mut round_changes = 0usize;
        let (r1, c1) = run_partial_bit_fold(ir, cur);
        cur = r1;
        round_changes += c1;

        let order = ir.post_order(cur);
        let mut memo: HashMap<NodeId, NodeId> = HashMap::new();
        for id in order {
            let info = ir.get(id).clone();
            let rebuilt = match info.op {
                Op::Comp(l, r) => {
                    let l = *memo.get(&l).unwrap_or(&l);
                    let r = *memo.get(&r).unwrap_or(&r);
                    let orig = ir.comp(l, r);
                    if has_const_bit_in_arg(ir, l, 0)
                        && ir.get(l).effects.is_droppable()
                        && !matches!(ir.get(r).op, Op::Unit | Op::Iden | Op::Word(_))
                    {
                        let mut budget = 160usize;
                        if let Some(cand) = specialize_const_arg(ir, l, r, &mut budget, 0) {
                            let (cand, _) = run_algebraic_once(ir, cand);
                            let (cand, _) = run_env_narrow(ir, cand);
                            if cand != orig
                                && ty_eq(&ir.get(cand).src, &ir.get(orig).src)
                                && ty_eq(&ir.get(cand).tgt, &ir.get(orig).tgt)
                                && cost_of(ir, cand) < cost_of(ir, orig)
                            {
                                round_changes += 1;
                                cand
                            } else {
                                orig
                            }
                        } else {
                            orig
                        }
                    } else {
                        orig
                    }
                }
                _ => ir.rebuild_node(id, &memo),
            };
            memo.insert(id, rebuilt);
        }
        cur = *memo.get(&cur).unwrap_or(&cur);
        total_changes += round_changes;
        if round_changes == 0 {
            break;
        }
    }

    (cur, total_changes)
}
