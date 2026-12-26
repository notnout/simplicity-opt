//! Pass 3: Pure Constant & Core-Jet Partial Evaluation + Word Coalescing.
//!
//! Uses `rust-simplicity::BitMachine` on `Value::unit()` to fold provably pure,
//! input-independent sub-expressions into compact `Word` constants (capped at `n <= 10`,
//! i.e. 1024 bits, matching `Word::product`'s type constraints).
//!
//! Modes:
//! - `SubExpr` (default): folds constant sub-expressions (e.g., `adrs_256(...)`,
//!   `sha256_tail_0(...)`, `sha_256_iv()`, `left_shift_32(12, 1)`, coalesced Word pairs,
//!   and constant `Case` branches) while refusing to collapse the root `1 -> 1` program
//!   to `Unit`.
//! - `Full`: allows folding the entire program if pure and input-independent.

use std::collections::HashMap;

use simplicity::bit_machine::BitMachine;
use simplicity::Value;

use crate::effects::Effects;
use crate::ir::{DagIr, NodeId, Op};
use crate::passes::ir_cost as cost_of;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ConstFoldMode {
    SubExpr,
    Full,
}

const MAX_WORD_LOG2: usize = 10; // 1024 bits
const MAX_FOLD_COST_MWU: u32 = 500_000;

fn is_closed_deterministic(e: Effects) -> bool {
    !e.reads_env && !e.has_witness
}

/// Evaluate a closed deterministic `Unit -> B` DAG node via `rust-simplicity::BitMachine`.
/// Because `BitMachine::exec` returns `Err` on any failure, failing sub-expressions never fold.
fn eval_const_node(ir: &DagIr, id: NodeId) -> Option<Value> {
    let info = ir.get(id);
    if !is_closed_deterministic(info.effects)
        || !info.src.is_unit()
        || cost_of(ir, id) > MAX_FOLD_COST_MWU
    {
        return None;
    }
    let redeem = ir.to_redeem(id).ok()?;
    let env = simplicityhl::dummy_env::dummy();
    let mut mac = BitMachine::for_program(&redeem).ok()?;
    mac.exec(&redeem, &env).ok()
}

pub fn run_const_fold(ir: &mut DagIr, root: NodeId, mode: ConstFoldMode) -> (NodeId, usize) {
    let mut memo: HashMap<NodeId, NodeId> = HashMap::new();
    let mut const_vals: HashMap<NodeId, Value> = HashMap::new();
    let mut changes = 0usize;
    let order = ir.post_order(root);

    for id in order {
        let info = ir.get(id).clone();
        let is_root = id == root;

        // First rebuild children.
        let rebuilt = match info.op {
            Op::Word(w) => {
                const_vals.insert(id, w.as_value().shallow_clone());
                id
            }
            Op::Unit => {
                const_vals.insert(id, Value::unit());
                id
            }
            Op::Pair(l, r) => {
                let l = *memo.get(&l).unwrap_or(&l);
                let r = *memo.get(&r).unwrap_or(&r);
                // Coalesce `pair (word a) (word b)` -> `word (a || b)` when valid!
                if let (Some(wa), Some(wb)) = (ir.is_const_word(l), ir.is_const_word(r)) {
                    if wa.n() == wb.n() && wa.n() < MAX_WORD_LOG2 {
                        if let Some(combined) = wa.product(wb) {
                            let src = ir.get(l).src.clone();
                            changes += 1;
                            let nid = ir.const_word(src, combined.shallow_clone());
                            const_vals.insert(nid, combined.as_value().shallow_clone());
                            memo.insert(id, nid);
                            continue;
                        }
                    }
                }
                let p = ir.pair(l, r);
                if let (Some(lv), Some(rv)) = (const_vals.get(&l), const_vals.get(&r)) {
                    if info.src.is_unit() && ir.get(p).effects.is_pure_total() {
                        const_vals.insert(p, Value::product(lv.shallow_clone(), rv.shallow_clone()));
                    }
                }
                p
            }
            Op::Comp(l, r) => {
                let l = *memo.get(&l).unwrap_or(&l);
                let r = *memo.get(&r).unwrap_or(&r);
                // Constant Case collapse: comp (pair (injl/injr const) env) (case cl cr) handled in algebraic,
                // here catch `comp (unit->word) (pure jet)`!
                if !(is_root && mode == ConstFoldMode::SubExpr)
                    && matches!(ir.get(l).op, Op::Unit)
                    && is_closed_deterministic(ir.get(r).effects)
                    && !matches!(ir.get(r).op, Op::Word(_) | Op::Unit | Op::Iden)
                    && ir.get(r).tgt.bit_width() <= (1 << MAX_WORD_LOG2)
                {
                    if let Some(val) = eval_const_node(ir, r) {
                        if ir.get(r).tgt.is_unit() {
                            let src = ir.get(l).src.clone();
                            changes += 1;
                            let nid = ir.unit(src);
                            const_vals.insert(nid, Value::unit());
                            memo.insert(id, nid);
                            continue;
                        }
                        if let Some(w) = val.to_word() {
                            if w.n() <= MAX_WORD_LOG2 {
                                let src = ir.get(l).src.clone();
                                changes += 1;
                                let nid = ir.const_word(src, w.shallow_clone());
                                const_vals.insert(nid, val);
                                memo.insert(id, nid);
                                continue;
                            }
                        }
                    }
                }
                // Bare word when source is Unit: `comp unit (word w)` -> `word w`.
                if matches!(ir.get(l).op, Op::Unit) && ir.get(l).src.is_unit() {
                    if let Op::Word(w) = ir.get(r).op.clone() {
                        changes += 1;
                        const_vals.insert(r, w.as_value().shallow_clone());
                        memo.insert(id, r);
                        continue;
                    }
                }
                // Lift `pair (const_a) (const_b); jet` -> `const_word(result)` for closed jets.
                let cand = ir.comp(l, r);
                if !(is_root && mode == ConstFoldMode::SubExpr)
                    && is_closed_deterministic(ir.get(cand).effects)
                    && ir.get(cand).tgt.bit_width() > 0
                    && ir.get(cand).tgt.bit_width() <= (1 << MAX_WORD_LOG2)
                    && is_constant_expr(ir, l, &const_vals)
                    && matches!(ir.get(r).op, Op::Jet(_))
                {
                    // Build a unit-sourced version of `cand` and evaluate.
                    if let Some(val) = eval_const_with_unit_src(ir, cand) {
                        if let Some(w) = val.to_word() {
                            if w.n() <= MAX_WORD_LOG2 {
                                let src = ir.get(cand).src.clone();
                                let nid = ir.const_word(src, w.shallow_clone());
                                if cost_of(ir, nid) < cost_of(ir, cand) {
                                    changes += 1;
                                    const_vals.insert(nid, val);
                                    memo.insert(id, nid);
                                    continue;
                                }
                            }
                        }
                    }
                }
                // Fold closed deterministic `Unit -> Word/Unit` chains (e.g. `sha_256_ctx_8_*` -> `u256`).
                if !(is_root && mode == ConstFoldMode::SubExpr)
                    && ir.get(cand).src.is_unit()
                    && is_closed_deterministic(ir.get(cand).effects)
                    && ir.get(cand).tgt.bit_width() <= (1 << MAX_WORD_LOG2)
                    && cost_of(ir, cand) <= MAX_FOLD_COST_MWU
                {
                    if let Some(val) = eval_const_node(ir, cand) {
                        if ir.get(cand).tgt.is_unit() {
                            let nid = ir.unit(ir.unit_ty.clone());
                            if cost_of(ir, nid) < cost_of(ir, cand) {
                                changes += 1;
                                const_vals.insert(nid, Value::unit());
                                memo.insert(id, nid);
                                continue;
                            }
                        } else if let Some(w) = val.to_word() {
                            if w.n() <= MAX_WORD_LOG2 {
                                let nid = ir.word(w.shallow_clone());
                                if cost_of(ir, nid) < cost_of(ir, cand) {
                                    changes += 1;
                                    const_vals.insert(nid, val);
                                    memo.insert(id, nid);
                                    continue;
                                }
                            }
                        }
                    }
                }
                // Right-associated closed-deterministic prefix folding:
                // flatten `Comp(l, Comp(s_1, Comp(s_2, ... s_m)))` and fold the longest
                // closed deterministic `Unit -> Unit/Word` prefix (handles >1024-bit inputs
                // such as `hl_hash_loop`'s `init -> add_256(0x00..0xff) -> finalize`).
                if ir.get(l).src.is_unit()
                    && is_closed_deterministic(ir.get(l).effects)
                    && matches!(ir.get(r).op, Op::Comp(_, _))
                {
                    let mut spine: Vec<NodeId> = Vec::new();
                    let mut tail_cur = r;
                    while let Op::Comp(sa, sb) = ir.get(tail_cur).op {
                        spine.push(sa);
                        tail_cur = sb;
                    }
                    spine.push(tail_cur);
                    let limit = if is_root && mode == ConstFoldMode::SubExpr {
                        spine.len().saturating_sub(1)
                    } else {
                        spine.len()
                    };
                    let mut prefix = l;
                    let mut best: Option<(usize, NodeId, Value)> = None;
                    for (idx, &step) in spine.iter().take(limit).enumerate() {
                        if !is_closed_deterministic(ir.get(step).effects) {
                            break;
                        }
                        let next_p = ir.comp(prefix, step);
                        if cost_of(ir, next_p) > MAX_FOLD_COST_MWU {
                            break;
                        }
                        prefix = next_p;
                        let tgt = ir.get(prefix).tgt.clone();
                        if tgt.is_unit() || (tgt.bit_width() > 0 && tgt.bit_width() <= (1 << MAX_WORD_LOG2)) {
                            if let Some(val) = eval_const_node(ir, prefix) {
                                let folded_opt = if tgt.is_unit() {
                                    Some(ir.unit(ir.unit_ty.clone()))
                                } else {
                                    val.to_word()
                                        .filter(|w| w.n() <= MAX_WORD_LOG2)
                                        .map(|w| ir.word(w))
                                };
                                if let Some(folded) = folded_opt {
                                    if cost_of(ir, folded) < cost_of(ir, prefix) {
                                        best = Some((idx + 1, folded, val));
                                    }
                                }
                            }
                        }
                    }
                    if let Some((used, folded, val)) = best {
                        const_vals.insert(folded, val);
                        let nid = if used == spine.len() {
                            folded
                        } else {
                            let mut rem = spine[spine.len() - 1];
                            for &s in spine[used..spine.len() - 1].iter().rev() {
                                rem = ir.comp(s, rem);
                            }
                            ir.comp(folded, rem)
                        };
                        changes += 1;
                        memo.insert(id, nid);
                        continue;
                    }
                }
                cand
            }
            Op::Jet(_) => {
                // Fold 0-input pure Core jets like `sha_256_iv`, `sha_256_ctx_8_init`?
                // Only `sha_256_iv` produces a Word (`u256`); `Ctx8` is a sum/product not a Word.
                if !(is_root && mode == ConstFoldMode::SubExpr)
                    && info.src.is_unit()
                    && info.effects.is_pure_total()
                    && info.tgt.bit_width() <= (1 << MAX_WORD_LOG2)
                {
                    if let Some(val) = eval_const_node(ir, id) {
                        if let Some(w) = val.to_word() {
                            if w.n() <= MAX_WORD_LOG2 {
                                changes += 1;
                                let nid = ir.word(w.shallow_clone());
                                const_vals.insert(nid, val);
                                memo.insert(id, nid);
                                continue;
                            }
                        }
                    }
                }
                id
            }
            _ => ir.rebuild_node(id, &memo),
        };
        memo.insert(id, rebuilt);
    }

    (*memo.get(&root).unwrap_or(&root), changes)
}

fn is_constant_expr(ir: &DagIr, id: NodeId, const_vals: &HashMap<NodeId, Value>) -> bool {
    if const_vals.contains_key(&id) || ir.is_const_word(id).is_some() {
        return true;
    }
    match ir.get(id).op {
        Op::Unit | Op::Word(_) => true,
        Op::Pair(l, r) => is_constant_expr(ir, l, const_vals) && is_constant_expr(ir, r, const_vals),
        Op::InjL(c) | Op::InjR(c) => is_constant_expr(ir, c, const_vals),
        Op::Comp(l, r) => matches!(ir.get(l).op, Op::Unit) && is_constant_expr(ir, r, const_vals),
        _ => false,
    }
}

fn eval_const_with_unit_src(ir: &mut DagIr, id: NodeId) -> Option<Value> {
    let info = ir.get(id).clone();
    if !is_closed_deterministic(info.effects) {
        return None;
    }
    if info.src.is_unit() {
        return eval_const_node(ir, id);
    }
    // Only synthesize for `comp lhs rhs` where `lhs` is constant.
    let Op::Comp(l, r) = info.op else {
        return None;
    };
    let val_l = materialize_const(ir, l)?;
    let w_l = val_l.to_word()?;
    let unit_ty = ir.unit_ty.clone();
    let wl = ir.word(w_l);
    let _ = unit_ty;
    let wrapped = ir.comp(wl, r);
    eval_const_node(ir, wrapped)
}

fn materialize_const(ir: &DagIr, id: NodeId) -> Option<Value> {
    let info = ir.get(id);
    match &info.op {
        Op::Unit => Some(Value::unit()),
        Op::Word(w) => Some(w.as_value().shallow_clone()),
        Op::Pair(l, r) => {
            let lv = materialize_const(ir, *l)?;
            let rv = materialize_const(ir, *r)?;
            Some(Value::product(lv, rv))
        }
        Op::InjL(c) => {
            let (_, rt) = info.tgt.as_sum()?;
            let cv = materialize_const(ir, *c)?;
            Some(Value::left(cv, rt.clone()))
        }
        Op::InjR(c) => {
            let (lt, _) = info.tgt.as_sum()?;
            let cv = materialize_const(ir, *c)?;
            Some(Value::right(lt.clone(), cv))
        }
        Op::Comp(l, r) => {
            if matches!(ir.get(*l).op, Op::Unit) {
                materialize_const(ir, *r)
            } else {
                None
            }
        }
        Op::Jet(_) if info.src.is_unit() && info.effects.is_pure_total() => {
            eval_const_node(ir, id)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use simplicity::jet::Elements;
    use simplicity::types::Final;

    #[test]
    fn closed_sha256_ctx8_chain_folds_to_exact_u256() {
        let mut ir = DagIr::new();
        let unit_ty = Final::unit();
        let init_j: Elements = "sha_256_ctx_8_init".parse().unwrap();
        let add4_j: Elements = "sha_256_ctx_8_add_4".parse().unwrap();
        let fin_j: Elements = "sha_256_ctx_8_finalize".parse().unwrap();

        let init = ir.jet(init_j);
        let msg = ir.word(Value::u32(0xdead_beef).to_word().unwrap());
        let p = ir.pair(init, msg);
        let add4_n = ir.jet(add4_j);
        let add4 = ir.comp(p, add4_n);
        let fin_n = ir.jet(fin_j);
        let fin = ir.comp(add4, fin_n);

        let orig_val = eval_const_node(&ir, fin).expect("sha256 ctx8 chain executes");
        let (opt, ch) = run_const_fold(&mut ir, fin, ConstFoldMode::Full);
        assert!(ch > 0, "expected closed sha256 ctx8 chain to fold");
        assert!(
            matches!(ir.get(opt).op, Op::Word(_)),
            "expected Word(u256)"
        );
        let opt_val = eval_const_node(&ir, opt).expect("folded word executes");
        assert_eq!(orig_val, opt_val);
        let _ = unit_ty;
    }

    #[test]
    fn closed_failing_verify_false_never_folds() {
        let mut ir = DagIr::new();
        let unit_ty = Final::unit();
        let verify_j: Elements = "verify".parse().unwrap();
        let u = ir.unit(unit_ty.clone());
        let f_bit = ir.injl(u, unit_ty);
        let verify_n = ir.jet(verify_j);
        let orig = ir.comp(f_bit, verify_n);

        let (opt, ch) = run_const_fold(&mut ir, orig, ConstFoldMode::Full);
        assert_eq!(ch, 0, "failing verify(false) must never fold");
        assert_eq!(opt, orig);
        let redeem = ir.to_redeem(opt).unwrap();
        let env = simplicityhl::dummy_env::dummy();
        let mut mac = BitMachine::for_program(&redeem).unwrap();
        assert!(mac.exec(&redeem, &env).is_err());
    }

    #[test]
    fn right_associated_closed_sha256_prefix_folds_to_word() {
        let mut ir = DagIr::new();
        let unit_ty = Final::unit();
        let init_j: Elements = "sha_256_ctx_8_init".parse().unwrap();
        let add4_j: Elements = "sha_256_ctx_8_add_4".parse().unwrap();
        let fin_j: Elements = "sha_256_ctx_8_finalize".parse().unwrap();
        let eq256_j: Elements = "eq_256".parse().unwrap();
        let verify_j: Elements = "verify".parse().unwrap();

        let init = ir.jet(init_j);
        let ctx_ty = ir.get(init).tgt.clone();
        let id_c = ir.iden(ctx_ty.clone());
        let msg = ir.const_word(ctx_ty, Value::u32(0x0102_0304).to_word().unwrap());
        let step1_in = ir.pair(id_c, msg);
        let add4 = ir.jet(add4_j);
        let step1 = ir.comp(step1_in, add4);
        let fin = ir.jet(fin_j);
        let expected_hash = {
            let tmp_a = ir.comp(init, step1);
            let tmp_f = ir.comp(tmp_a, fin);
            eval_const_node(&ir, tmp_f).unwrap()
        };
        let u256_ty = ir.get(fin).tgt.clone();
        let id_h = ir.iden(u256_ty.clone());
        let exp_w = ir.const_word(u256_ty, expected_hash.to_word().unwrap());
        let eq_in = ir.pair(id_h, exp_w);
        let eq_n = ir.jet(eq256_j);
        let eq_step = ir.comp(eq_in, eq_n);
        let ver = ir.jet(verify_j);

        // Right-associated spine: init ; (step1 ; (fin ; (eq_step ; ver)))
        let t1 = ir.comp(eq_step, ver);
        let t2 = ir.comp(fin, t1);
        let t3 = ir.comp(step1, t2);
        let root = ir.comp(init, t3);

        let (opt, ch) = run_const_fold(&mut ir, root, ConstFoldMode::SubExpr);
        assert!(ch >= 1, "expected right-associated closed prefix to fold");
        assert!(eval_const_node(&ir, opt).is_some(), "folded expression still succeeds");
        let _ = unit_ty;
    }

    #[test]
    fn closed_assertl_live_arm_folds_and_dead_arm_stays() {
        let mut ir = DagIr::new();
        let unit_ty = Final::unit();
        let u8_ty = Final::two_two_n(3).unwrap();
        let uu_ty = Final::product(unit_ty.clone(), unit_ty.clone());
        let cmr = simplicity::Cmr::from_byte_array([0x11; 32]);

        let w = ir.const_word(uu_ty, Value::u8(0x42).to_word().unwrap());
        let al = ir.assertl(w, unit_ty.clone(), cmr);

        let u0 = ir.unit(unit_ty.clone());
        let tag_l = ir.injl(u0, unit_ty.clone());
        let tag_r = ir.injr(unit_ty.clone(), u0);
        let p_live = ir.pair(tag_l, u0);
        let live = ir.comp(p_live, al);
        let p_dead = ir.pair(tag_r, u0);
        let dead = ir.comp(p_dead, al);

        let orig_live_val = eval_const_node(&ir, live).unwrap();
        let (opt_live, ch_live) = run_const_fold(&mut ir, live, ConstFoldMode::Full);
        assert!(ch_live >= 1, "live closed AssertL should fold");
        assert!(matches!(ir.get(opt_live).op, Op::Word(_)));
        assert_eq!(eval_const_node(&ir, opt_live).unwrap(), orig_live_val);

        let (opt_dead, ch_dead) = run_const_fold(&mut ir, dead, ConstFoldMode::Full);
        assert_eq!(ch_dead, 0, "dead/failing closed AssertL must never fold");
        assert_eq!(opt_dead, dead);
        assert!(eval_const_node(&ir, opt_dead).is_none());
        let _ = u8_ty;
    }
}
