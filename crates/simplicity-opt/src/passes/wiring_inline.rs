//! Pass 2B: Pure Wiring & Constant Pushdown (`wiring_inline`).
//!
//! Directly eliminates `SimplicityHL`'s `for_while` `adapt_f` copies, function-call
//! tuple packing, and `let`-destructuring frames:
//! When `Comp(w, body)` has pure wiring `w` (only `Iden`, `Unit`, `Take`, `Drop`,
//! `Pair`, `Word`, `Comp(Unit, Word)`, `InjL`/`InjR` of wiring — zero `may_fail`,
//! zero `has_witness`, zero `reads_env`), push `w` into `body` under a strict node
//! budget so `take`/`drop` annihilate `pair` wrappers and dead spine copies vanish!

use std::collections::HashMap;

use crate::ir::{DagIr, NodeId, Op};
use crate::passes::{ir_cost as cost_of, ty_eq};

/// True if `id` is a pure, total, env-free wiring/constant expression safe to push down.
fn is_inlineable_wiring(ir: &DagIr, id: NodeId) -> bool {
    let info = ir.get(id);
    if !info.effects.is_pure_total() {
        return false;
    }
    let mut stack = vec![id];
    let mut seen: HashMap<NodeId, ()> = HashMap::new();
    while let Some(cur) = stack.pop() {
        if seen.insert(cur, ()).is_some() {
            continue;
        }
        if seen.len() > 64 {
            return false;
        }
        let ci = ir.get(cur);
        if !ci.effects.is_pure_total() {
            return false;
        }
        match ci.op {
            Op::Iden | Op::Unit | Op::Word(_) => {}
            Op::Take(c) | Op::Drop(c) | Op::InjL(c) | Op::InjR(c) => stack.push(c),
            Op::Pair(l, r) => {
                stack.push(l);
                stack.push(r);
            }
            Op::Comp(l, r)
                if matches!(ir.get(l).op, Op::Unit) && matches!(ir.get(r).op, Op::Word(_)) =>
            {
                // constant word literal
            }
            _ => return false,
        }
    }
    true
}

/// Push pure wiring `w : X -> Y` into `body : Y -> Z` producing `X -> Z`.
/// Returns `None` if budget exhausted or no rewrite occurred at the top.
fn push_wiring(
    ir: &mut DagIr,
    w: NodeId,
    body: NodeId,
    budget: &mut usize,
    depth: usize,
    max_depth: usize,
    memo: &mut HashMap<(NodeId, NodeId), Option<NodeId>>,
) -> Option<NodeId> {
    if let Some(&cached) = memo.get(&(w, body)) {
        return cached;
    }
    if *budget == 0 || depth > max_depth {
        return None;
    }
    *budget -= 1;

    let w_src = ir.get(w).src.clone();
    let w_op = ir.get(w).op.clone();
    let b_info = ir.get(body).clone();

    if matches!(w_op, Op::Iden) {
        memo.insert((w, body), Some(body));
        return Some(body);
    }

    let out: Option<NodeId> = match b_info.op {
        Op::Unit => Some(ir.unit(w_src)),
        Op::Iden => Some(w),
        Op::Word(val) => Some(ir.const_word(w_src, val)),
        Op::Witness { id, name, value } => {
            Some(ir.witness_with_id_named(id, w_src, b_info.tgt, name, value))
        }
        Op::Fail(e) => Some(ir.fail(w_src, b_info.tgt, e)),
        Op::Take(c) => match w_op {
            Op::Pair(wl, wr) => {
                if ir.get(wr).effects.is_droppable() {
                    push_wiring(ir, wl, c, budget, depth + 1, max_depth, memo)
                } else {
                    None
                }
            }
            Op::Take(w_inner) => {
                let (_, rt) = w_src.as_product()?;
                let rt = rt.clone();
                let pushed = push_wiring(ir, w_inner, body, budget, depth + 1, max_depth, memo)?;
                Some(ir.take(pushed, rt))
            }
            Op::Drop(w_inner) => {
                let (lt, _) = w_src.as_product()?;
                let lt = lt.clone();
                let pushed = push_wiring(ir, w_inner, body, budget, depth + 1, max_depth, memo)?;
                Some(ir.drop_(lt, pushed))
            }
            _ => Some(ir.comp(w, body)),
        },
        Op::Drop(c) => match w_op {
            Op::Pair(wl, wr) => {
                if ir.get(wl).effects.is_droppable() {
                    push_wiring(ir, wr, c, budget, depth + 1, max_depth, memo)
                } else {
                    None
                }
            }
            Op::Take(w_inner) => {
                let (_, rt) = w_src.as_product()?;
                let rt = rt.clone();
                let pushed = push_wiring(ir, w_inner, body, budget, depth + 1, max_depth, memo)?;
                Some(ir.take(pushed, rt))
            }
            Op::Drop(w_inner) => {
                let (lt, _) = w_src.as_product()?;
                let lt = lt.clone();
                let pushed = push_wiring(ir, w_inner, body, budget, depth + 1, max_depth, memo)?;
                Some(ir.drop_(lt, pushed))
            }
            _ => Some(ir.comp(w, body)),
        },
        Op::Pair(bl, br) => {
            let nl = push_wiring(ir, w, bl, budget, depth + 1, max_depth, memo)?;
            let nr = push_wiring(ir, w, br, budget, depth + 1, max_depth, memo)?;
            if ty_eq(&ir.get(nl).src, &ir.get(nr).src) {
                Some(ir.pair(nl, nr))
            } else {
                None
            }
        }
        Op::InjL(c) => {
            let (_, rt) = b_info.tgt.as_sum()?;
            let nc = push_wiring(ir, w, c, budget, depth + 1, max_depth, memo)?;
            Some(ir.injl(nc, rt.clone()))
        }
        Op::InjR(c) => {
            let (lt, _) = b_info.tgt.as_sum()?;
            let nc = push_wiring(ir, w, c, budget, depth + 1, max_depth, memo)?;
            Some(ir.injr(lt.clone(), nc))
        }
        Op::Comp(b1, b2) => {
            let nb1 = push_wiring(ir, w, b1, budget, depth + 1, max_depth, memo)?;
            if ty_eq(&ir.get(nb1).tgt, &ir.get(b2).src) {
                let step = ir.comp(nb1, b2);
                let orig = ir.comp(w, body);
                if cost_of(ir, step) < cost_of(ir, orig) {
                    Some(step)
                } else if depth <= 6
                    && ir.get(b1).tgt.bit_width() >= 64
                    && is_inlineable_wiring(ir, nb1)
                    && !matches!(ir.get(b2).op, Op::Jet(_) | Op::Disconnect(_, _))
                {
                    // 2-step pushdown when `nb1` itself is small pure wiring and `b2` isn't a jet/disconnect.
                    if let Some(step2) =
                        push_wiring(ir, nb1, b2, budget, depth + 1, max_depth, memo)
                    {
                        if cost_of(ir, step2) < cost_of(ir, orig) {
                            Some(step2)
                        } else {
                            Some(orig)
                        }
                    } else {
                        Some(orig)
                    }
                } else {
                    Some(orig)
                }
            } else {
                None
            }
        }
        Op::Case(cl, cr) => match w_op {
            Op::Pair(w_sum, w_env) => match ir.get(w_sum).op.clone() {
                Op::InjL(wa) => {
                    let p = ir.pair(wa, w_env);
                    let res = push_wiring(ir, p, cl, budget, depth + 1, max_depth, memo)
                        .unwrap_or_else(|| ir.comp(p, cl));
                    Some(res)
                }
                Op::InjR(wb) => {
                    let p = ir.pair(wb, w_env);
                    let res = push_wiring(ir, p, cr, budget, depth + 1, max_depth, memo)
                        .unwrap_or_else(|| ir.comp(p, cr));
                    Some(res)
                }
                _ => Some(ir.comp(w, body)),
            },
            _ => Some(ir.comp(w, body)),
        },
        Op::AssertL(cl, _) => match w_op {
            Op::Pair(w_sum, w_env) => match ir.get(w_sum).op.clone() {
                Op::InjL(wa) => {
                    let p = ir.pair(wa, w_env);
                    let res = push_wiring(ir, p, cl, budget, depth + 1, max_depth, memo)
                        .unwrap_or_else(|| ir.comp(p, cl));
                    Some(res)
                }
                _ => Some(ir.comp(w, body)),
            },
            _ => Some(ir.comp(w, body)),
        },
        Op::AssertR(_, cr) => match w_op {
            Op::Pair(w_sum, w_env) => match ir.get(w_sum).op.clone() {
                Op::InjR(wb) => {
                    let p = ir.pair(wb, w_env);
                    let res = push_wiring(ir, p, cr, budget, depth + 1, max_depth, memo)
                        .unwrap_or_else(|| ir.comp(p, cr));
                    Some(res)
                }
                _ => Some(ir.comp(w, body)),
            },
            _ => Some(ir.comp(w, body)),
        },
        Op::Jet(_) | Op::Disconnect(_, _) => Some(ir.comp(w, body)),
    };
    if *budget > 0 || out.is_some() {
        memo.insert((w, body), out);
    }
    out
}

pub fn run_wiring_inline(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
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
                if !matches!(ir.get(l).op, Op::Iden | Op::Unit)
                    && is_inlineable_wiring(ir, l)
                    && !matches!(ir.get(r).op, Op::Jet(_) | Op::Disconnect(_, _))
                {
                    let bw = ir.get(l).tgt.bit_width();
                    let (mut budget, max_depth) = if bw >= 1024 {
                        (2048usize, 36usize)
                    } else if bw >= 64 {
                        (128usize, 24usize)
                    } else {
                        (64usize, 24usize)
                    };
                    let mut pw_memo: HashMap<(NodeId, NodeId), Option<NodeId>> = HashMap::new();
                    if let Some(cand) = push_wiring(ir, l, r, &mut budget, 0, max_depth, &mut pw_memo) {
                        if cand != orig
                            && ty_eq(&ir.get(cand).src, &ir.get(orig).src)
                            && ty_eq(&ir.get(cand).tgt, &ir.get(orig).tgt)
                            && cost_of(ir, cand) < cost_of(ir, orig)
                        {
                            changes += 1;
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

    (*memo.get(&root).unwrap_or(&root), changes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use simplicity::bit_machine::BitMachine;
    use simplicity::types::Final as FinalType;
    use simplicity::Value;

    fn eval(ir: &DagIr, root: NodeId, inp: &Value) -> Result<Value, String> {
        let redeem = ir.to_redeem(root)?;
        let env = simplicityhl::dummy_env::dummy();
        let mut mac = BitMachine::for_program(&redeem).map_err(|e| e.to_string())?;
        mac.input(inp).map_err(|e| e.to_string())?;
        mac.exec(&redeem, &env).map_err(|e| e.to_string())
    }

    #[test]
    fn wiring_inline_pushes_wide_selector_into_guard_pair_tree() {
        let u256_ty = FinalType::two_two_n(8).unwrap();
        let u512_ty = FinalType::product(u256_ty.clone(), u256_ty.clone());
        let mid_ty = FinalType::product(u256_ty.clone(), u512_ty.clone());
        let mut ir = DagIr::new();

        // Outer selector: `Pair(Take(Take(Iden_u256)), Drop(Iden_u512))` from `(u256 * u256) * u512 -> u256 * u512`
        let id_u256 = ir.iden(u256_ty.clone());
        let tk1 = ir.take(id_u256, u256_ty.clone());
        let tk2 = ir.take(tk1, u512_ty.clone());
        let id_u512 = ir.iden(u512_ty.clone());
        let dr1 = ir.drop_(u512_ty.clone(), id_u512);
        let sel = ir.pair(tk2, dr1);

        // Guard tree over `u256 * u512`: `Comp(Pair(g1, g2), Unit)`
        let id_mid_l = ir.take(id_u256, u512_ty.clone());
        let tk_mid_r = ir.take(id_u256, u256_ty.clone());
        let id_mid_r = ir.drop_(u256_ty.clone(), tk_mid_r);
        let zero = ir.const_word(mid_ty.clone(), Value::u256([0; 32]).to_word().unwrap());
        let eq_j: simplicity::jet::Elements = "eq_256".parse().unwrap();
        let verify_j: simplicity::jet::Elements = "verify".parse().unwrap();
        let eq_n = ir.jet(eq_j);
        let verify_n = ir.jet(verify_j);
        let p1 = ir.pair(id_mid_l, zero);
        let eq1 = ir.comp(p1, eq_n);
        let g1 = ir.comp(eq1, verify_n);
        let p2 = ir.pair(id_mid_r, zero);
        let eq2 = ir.comp(p2, eq_n);
        let g2 = ir.comp(eq2, verify_n);
        let pair_g = ir.pair(g1, g2);
        let u_g = ir.unit(ir.get(pair_g).tgt.clone());
        let body = ir.comp(pair_g, u_g);
        let orig = ir.comp(sel, body);

        let orig_cost = cost_of(&ir, orig);
        let (opt, ch) = run_wiring_inline(&mut ir, orig);
        assert!(ch > 0, "expected wiring_inline to push wide selector into guard pair tree");
        assert!(
            cost_of(&ir, opt) < orig_cost,
            "expected cost drop: {orig_cost} -> {}",
            cost_of(&ir, opt)
        );

        let z = Value::u256([0; 32]);
        let one = Value::u256([1; 32]);
        let ok = Value::product(Value::product(z.clone(), one.clone()), Value::product(z.clone(), one.clone()));
        let bad = Value::product(Value::product(one.clone(), z.clone()), Value::product(z, one));
        assert_eq!(eval(&ir, orig, &ok).unwrap(), Value::unit());
        assert_eq!(eval(&ir, opt, &ok).unwrap(), Value::unit());
        assert!(eval(&ir, orig, &bad).is_err());
        assert!(eval(&ir, opt, &bad).is_err());
    }
}
