//! Pass 2C: Core Jet Peephole & Strength-Reduction Pass (`jet_opt`).
//!
//! Specializes total Core jets when one operand or padding half is statically constant,
//! verified against `upstream/simplicity/C/jets.c`:
//! - Zero-/ones-padding `Pair` trees -> `left_pad_low_*` / `right_pad_low_*` / `left_pad_high_*` / `right_pad_high_*`
//! - `add_N(x, 1)` -> `increment_N(x)`, `add_N(x, 0)` -> `(false, x)`
//! - `subtract_N(x, 1)` -> `decrement_N(x)`, `subtract_N(x, 0)` -> `(false, x)`
//! - `eq_N(x, 0)` -> `is_zero_N(x)`, `eq_N(x, 1)` -> `is_one_N(x)`, `eq_1(x, 0/1)` -> `complement_1`/`x`
//! - `eq_8(c, zext_u2(x))` -> direct 2-bit `Case` dispatch (or `false` if `c >= 4`)
//! - Bitwise/shift/compare identities (`and`, `or`, `xor`, `left_shift`, `right_shift`, `lt`, `le`, `verify`)
//! - Power-of-2 `div_mod_32(x, 2)` strength reduction when downstream fusion reduces cost
//!
//! Strictly cost-gated (`cost(new) < cost(old)`) and effect-guarded (`is_droppable()`
//! whenever an operand is discarded).

use std::collections::HashMap;

use simplicity::jet::Elements;
use std::sync::Arc;
use simplicity::types::Final as FinalType;
use simplicity::Value;

use crate::ir::{DagIr, NodeId, Op};
use crate::passes::{ir_cost as cost_of, ty_eq};

fn const_word_value(ir: &DagIr, id: NodeId) -> Option<(usize, u128)> {
    let w = ir.is_const_word(id)?;
    let n = w.n();
    if n > 7 {
        return None; // > 128 bits
    }
    let mut val = 0u128;
    for bit in w.iter() {
        val = (val << 1) | (bit as u128);
    }
    Some((1usize << n, val))
}

fn is_all_zero_const(ir: &DagIr, id: NodeId) -> Option<usize> {
    let w = ir.is_const_word(id)?;
    if w.iter().all(|b| !b) {
        Some(1usize << w.n())
    } else {
        None
    }
}

fn is_all_ones_const(ir: &DagIr, id: NodeId) -> Option<usize> {
    let w = ir.is_const_word(id)?;
    if w.iter().all(|b| b) {
        Some(1usize << w.n())
    } else {
        None
    }
}

fn word_for_u(bits: usize, val: u128) -> Option<simplicity::Word> {
    match bits {
        1 => Value::u1((val & 1) as u8).to_word(),
        2 => Value::u2((val & 3) as u8).to_word(),
        4 => Value::u4((val & 0xF) as u8).to_word(),
        8 => Value::u8(val as u8).to_word(),
        16 => Value::u16(val as u16).to_word(),
        32 => Value::u32(val as u32).to_word(),
        64 => Value::u64(val as u64).to_word(),
        _ => None,
    }
}

fn make_jet(ir: &mut DagIr, name: &str) -> Option<NodeId> {
    let j: Elements = name.parse().ok()?;
    Some(ir.jet(j))
}

fn parse_pad_jet(jname: &str, prefix: &str) -> Option<(usize, usize)> {
    let short = jname.rsplit("::").next().unwrap_or(jname);
    let rest = short.strip_prefix(prefix)?;
    let (m_s, n_s) = rest.split_once('_')?;
    Some((m_s.parse().ok()?, n_s.parse().ok()?))
}

fn jet_short_name(ir: &DagIr, id: NodeId) -> Option<String> {
    if let Op::Jet(j) = ir.get(id).op {
        let s = j.to_string();
        Some(s.rsplit("::").next().unwrap_or(&s).to_string())
    } else {
        None
    }
}

fn parse_ctx8_add(ir: &DagIr, id: NodeId) -> Option<usize> {
    let short = jet_short_name(ir, id)?;
    let rest = short.strip_prefix("sha_256_ctx_8_add_")?;
    let n: usize = rest.parse().ok()?;
    match n {
        1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 => Some(n),
        _ => None,
    }
}

fn is_ctx8_init(ir: &DagIr, id: NodeId) -> bool {
    match ir.get(id).op {
        Op::Jet(_) => jet_short_name(ir, id).as_deref() == Some("sha_256_ctx_8_init"),
        Op::Comp(l, r) => {
            matches!(ir.get(l).op, Op::Unit)
                && jet_short_name(ir, r).as_deref() == Some("sha_256_ctx_8_init")
        }
        _ => false,
    }
}

fn retarget_indep_for_jet(
    ir: &mut DagIr,
    g: NodeId,
    new_src: Arc<FinalType>,
    depth: usize,
) -> Option<NodeId> {
    if depth > 16 {
        return None;
    }
    let info = ir.get(g).clone();
    if info.effects.has_witness {
        return None;
    }
    match info.op {
        Op::Unit => Some(ir.unit(new_src)),
        Op::Word(w) => Some(ir.const_word(new_src, w)),
        Op::Comp(l, r) if matches!(ir.get(l).op, Op::Unit) => {
            let u = ir.unit(new_src);
            Some(ir.comp(u, r))
        }
        Op::Comp(l, r) => {
            let nl = retarget_indep_for_jet(ir, l, new_src, depth + 1)?;
            Some(ir.comp(nl, r))
        }
        Op::Jet(_) if info.src.bit_width() == 0 => {
            let u = ir.unit(new_src);
            Some(ir.comp(u, g))
        }
        Op::Pair(a, b) => {
            let na = retarget_indep_for_jet(ir, a, new_src.clone(), depth + 1)?;
            let nb = retarget_indep_for_jet(ir, b, new_src, depth + 1)?;
            Some(ir.pair(na, nb))
        }
        Op::InjL(c) => {
            let nc = retarget_indep_for_jet(ir, c, new_src, depth + 1)?;
            let (_, rt) = info.tgt.as_sum()?;
            Some(ir.injl(nc, rt.clone()))
        }
        Op::InjR(c) => {
            let nc = retarget_indep_for_jet(ir, c, new_src, depth + 1)?;
            let (lt, _) = info.tgt.as_sum()?;
            Some(ir.injr(lt.clone(), nc))
        }
        _ => None,
    }
}

/// Retarget an expression `expr` whose input is `(ctx, rest)` (if `rest_is_right`)
/// or `(rest, ctx)` (if `!rest_is_right`) to read exclusively from `rest`'s input,
/// replacing `Drop(c)`/`Take(c)` leaves from the `rest` side with `Comp(rest, c)`
/// and retargeting input-independent constants to `rest.src`.
/// Returns `None` if any leaf depends on the `ctx` side or contains a witness.
fn retarget_from_side(
    ir: &mut DagIr,
    expr: NodeId,
    rest_is_right: bool,
    rest: NodeId,
    depth: usize,
) -> Option<NodeId> {
    if depth > 16 {
        return None;
    }
    let info = ir.get(expr).clone();
    if info.effects.has_witness {
        return None;
    }
    let rest_src = ir.get(rest).src.clone();
    match info.op {
        Op::Drop(c) if rest_is_right => Some(ir.comp(rest, c)),
        Op::Take(c) if !rest_is_right => Some(ir.comp(rest, c)),
        Op::Unit => Some(ir.unit(rest_src)),
        Op::Word(w) => Some(ir.const_word(rest_src, w)),
        Op::Comp(l, r) if matches!(ir.get(l).op, Op::Unit) => {
            let u = ir.unit(rest_src);
            Some(ir.comp(u, r))
        }
        Op::Jet(_) if info.src.bit_width() == 0 => {
            let u = ir.unit(rest_src);
            Some(ir.comp(u, expr))
        }
        Op::Pair(a, b) => {
            let na = retarget_from_side(ir, a, rest_is_right, rest, depth + 1)?;
            let nb = retarget_from_side(ir, b, rest_is_right, rest, depth + 1)?;
            Some(ir.pair(na, nb))
        }
        Op::InjL(c) => {
            let nc = retarget_from_side(ir, c, rest_is_right, rest, depth + 1)?;
            let (_, rt) = info.tgt.as_sum()?;
            Some(ir.injl(nc, rt.clone()))
        }
        Op::InjR(c) => {
            let nc = retarget_from_side(ir, c, rest_is_right, rest, depth + 1)?;
            let (lt, _) = info.tgt.as_sum()?;
            Some(ir.injr(lt.clone(), nc))
        }
        Op::Comp(l, r) => {
            let nl = retarget_from_side(ir, l, rest_is_right, rest, depth + 1)?;
            Some(ir.comp(nl, r))
        }
        _ => None,
    }
}

fn match_ctx8_add_step(ir: &DagIr, id: NodeId) -> Option<(NodeId, NodeId, usize)> {
    if let Op::Comp(inner_pair, inner_add) = ir.get(id).op {
        let k = parse_ctx8_add(ir, inner_add)?;
        if k > 256 {
            return None;
        }
        if let Op::Pair(ctx, x) = ir.get(inner_pair).op {
            return Some((ctx, x, k));
        }
    }
    None
}

fn is_side_iden(ir: &DagIr, id: NodeId, rest_is_right: bool) -> bool {
    if rest_is_right {
        matches!(ir.get(id).op, Op::Take(ti) if matches!(ir.get(ti).op, Op::Iden))
    } else {
        matches!(ir.get(id).op, Op::Drop(di) if matches!(ir.get(di).op, Op::Iden))
    }
}

fn match_side_add_call(ir: &DagIr, id: NodeId, rest_is_right: bool, k: usize) -> Option<NodeId> {
    if let Op::Comp(r_in, r_add) = ir.get(id).op {
        if parse_ctx8_add(ir, r_add) == Some(k) {
            if let Op::Pair(ctx_sel, y_expr) = ir.get(r_in).op {
                if is_side_iden(ir, ctx_sel, rest_is_right) {
                    return Some(y_expr);
                }
            }
        }
    }
    None
}

fn bytes_to_word(bytes: &[u8]) -> Option<simplicity::Word> {
    match bytes.len() {
        1 => Value::u8(bytes[0]).to_word(),
        2 => Value::u16(u16::from_be_bytes([bytes[0], bytes[1]])).to_word(),
        4 => Value::u32(u32::from_be_bytes(bytes.try_into().ok()?)).to_word(),
        8 => Value::u64(u64::from_be_bytes(bytes.try_into().ok()?)).to_word(),
        16 => Value::u128(u128::from_be_bytes(bytes.try_into().ok()?)).to_word(),
        32 => Value::u256(bytes.try_into().ok()?).to_word(),
        _ => None,
    }
}

/// Coalesce adjacent `sha_256_ctx_8_add_K` calls into `sha_256_ctx_8_add_{2K}` (`K <= 256`).
/// Preserves exact `ctx -> x -> y` evaluation and witness order, malformed-`Ctx8` failure,
/// and 64-bit counter-overflow failure.
fn try_coalesce_ctx8_add(ir: &mut DagIr, l: NodeId, r: NodeId) -> Option<NodeId> {
    let orig = ir.comp(l, r);
    let orig_src = ir.get(orig).src.clone();
    let orig_tgt = ir.get(orig).tgt.clone();
    let orig_cost = cost_of(ir, orig);

    let emit_merged = |ir: &mut DagIr, ctx: NodeId, x: NodeId, y: NodeId, k: usize| -> Option<NodeId> {
        let j_add = make_jet(ir, &format!("sha_256_ctx_8_add_{}", 2 * k))?;
        let xy = ir.pair(x, y);
        let pair_in = ir.pair(ctx, xy);
        Some(ir.comp(pair_in, j_add))
    };

    let cand = if let Some(k) = parse_ctx8_add(ir, r) {
        if k > 256 {
            return None;
        }
        // Shape 1: Comp(Pair(Comp(Pair(ctx, x), add_k), y), add_k)
        if let Op::Pair(pl, y) = ir.get(l).op {
            if let Op::Comp(inner_pair, inner_add) = ir.get(pl).op {
                if parse_ctx8_add(ir, inner_add) == Some(k) {
                    if let Op::Pair(ctx, x) = ir.get(inner_pair).op {
                        emit_merged(ir, ctx, x, y, k)
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        }
    } else if let Op::Comp(r_in, r_add) = ir.get(r).op {
        if let Some(k) = parse_ctx8_add(ir, r_add) {
            if k > 256 {
                return None;
            }
            // Extract (ctx, x) from `l` being either `Comp(Pair(ctx, x), add_k)` or bare `add_k`.
            let l_cx = match ir.get(l).op {
                Op::Comp(inner_pair, inner_add) if parse_ctx8_add(ir, inner_add) == Some(k) => {
                    if let Op::Pair(ctx, x) = ir.get(inner_pair).op {
                        Some((ctx, x))
                    } else {
                        None
                    }
                }
                Op::Jet(_) if parse_ctx8_add(ir, l) == Some(k) => {
                    let (ctx_ty, x_ty) = orig_src.as_product()?;
                    let id_ctx = ir.iden(ctx_ty.clone());
                    let id_x = ir.iden(x_ty.clone());
                    let ctx = ir.take(id_ctx, x_ty.clone());
                    let x = ir.drop_(ctx_ty.clone(), id_x);
                    Some((ctx, x))
                }
                _ => None,
            };

            if let Some((ctx, x)) = l_cx {
                // Shape 2: r = Comp(Pair(Iden, y_indep), add_k)
                if let Op::Pair(p_l, y_indep) = ir.get(r_in).op {
                    if matches!(ir.get(p_l).op, Op::Iden) {
                        let y_re = retarget_indep_for_jet(ir, y_indep, orig_src.clone(), 0)?;
                        emit_merged(ir, ctx, x, y_re, k)
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else if let Op::Pair(pa, pb) = ir.get(l).op {
                // Shape 4a: l = Pair(add_k_step, rest) or Pair(rest, add_k_step)
                //           r = Comp(Pair(ctx_sel, y_expr), add_k)
                let side = if let Some((ctx, x, lk)) = match_ctx8_add_step(ir, pa) {
                    if lk == k { Some((ctx, x, pb, true)) } else { None }
                } else if let Some((ctx, x, rk)) = match_ctx8_add_step(ir, pb) {
                    if rk == k { Some((ctx, x, pa, false)) } else { None }
                } else {
                    None
                };
                if let Some((ctx, x, rest, rest_is_right)) = side {
                    let y_expr = match_side_add_call(ir, r, rest_is_right, k)?;
                    let y_re = retarget_from_side(ir, y_expr, rest_is_right, rest, 0)?;
                    emit_merged(ir, ctx, x, y_re, k)
                } else {
                    None
                }
            } else {
                None
            }
        } else if let Op::Comp(_, mid_add) = ir.get(r_in).op {
            // Shape 3: r = Comp(Comp(Pair(Iden, y_indep), add_k), tail)
            if let Some(k) = parse_ctx8_add(ir, mid_add) {
                if k <= 256 {
                    let merged = try_coalesce_ctx8_add(ir, l, r_in)?;
                    Some(ir.comp(merged, r_add))
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        }
    } else if let (Op::Pair(pa, pb), Op::Pair(ra, rb)) = (ir.get(l).op.clone(), ir.get(r).op.clone()) {
        // Shape 4b: l = Pair(add_k_step, rest) or Pair(rest, add_k_step)
        //           r = Pair(Comp(Pair(ctx_sel, y_expr), add_k), z_expr) or flipped
        // Requires `rest.effects.is_droppable()` because `rest` feeds both `y_expr` and `z_expr`.
        let side = if let Some((ctx, x, k)) = match_ctx8_add_step(ir, pa) {
            Some((ctx, x, pb, true, k))
        } else if let Some((ctx, x, k)) = match_ctx8_add_step(ir, pb) {
            Some((ctx, x, pa, false, k))
        } else {
            None
        };
        if let Some((ctx, x, rest, rest_is_right, k)) = side {
            if !ir.get(rest).effects.is_droppable() {
                return None;
            }
            if let Some(y_expr) = match_side_add_call(ir, ra, rest_is_right, k) {
                let y_re = retarget_from_side(ir, y_expr, rest_is_right, rest, 0)?;
                let z_re = retarget_from_side(ir, rb, rest_is_right, rest, 0)?;
                let merged = emit_merged(ir, ctx, x, y_re, k)?;
                Some(ir.pair(merged, z_re))
            } else if let Some(y_expr) = match_side_add_call(ir, rb, rest_is_right, k) {
                let y_re = retarget_from_side(ir, y_expr, rest_is_right, rest, 0)?;
                let z_re = retarget_from_side(ir, ra, rest_is_right, rest, 0)?;
                let merged = emit_merged(ir, ctx, x, y_re, k)?;
                Some(ir.pair(z_re, merged))
            } else {
                None
            }
        } else {
            None
        }
    } else {
        None
    }?;

    if ty_eq(&ir.get(cand).src, &orig_src)
        && ty_eq(&ir.get(cand).tgt, &orig_tgt)
        && cost_of(ir, cand) < orig_cost
    {
        Some(cand)
    } else {
        None
    }
}

/// Build the SHA-256 1-block 512-bit padded input `(x, 0x80, 0..., len_bits_be64)`
/// matching `FinalType::two_two_n(9)` for power-of-2 byte count `k ∈ {1,2,4,8,16,32}`.
fn build_sha256_padded_block(ir: &mut DagIr, src: &Arc<FinalType>, x: NodeId, k: usize) -> Option<NodeId> {
    if !matches!(k, 1 | 2 | 4 | 8 | 16 | 32) {
        return None;
    }
    let mut cur = x;
    let mut cur_bytes = k;
    while cur_bytes < 64 {
        let mut buf = vec![0u8; cur_bytes];
        if cur_bytes == k {
            buf[0] = 0x80;
        }
        if cur_bytes == 32 {
            let len_bits = (k as u64) * 8;
            buf[24..32].copy_from_slice(&len_bits.to_be_bytes());
        }
        let w = bytes_to_word(&buf)?;
        let pad = ir.const_word(src.clone(), w);
        cur = ir.pair(cur, pad);
        cur_bytes *= 2;
    }
    Some(cur)
}

fn try_ctx8_to_block(ir: &mut DagIr, orig: NodeId, init_node: NodeId, x: NodeId, k: usize) -> Option<NodeId> {
    if !is_ctx8_init(ir, init_node) || !matches!(k, 1 | 2 | 4 | 8 | 16 | 32) {
        return None;
    }
    if ir.get(x).tgt.bit_width() != k * 8 {
        return None;
    }
    let orig_src = ir.get(orig).src.clone();
    let orig_tgt = ir.get(orig).tgt.clone();
    const SHA256_IV: [u8; 32] = [
        0x6a, 0x09, 0xe6, 0x67, 0xbb, 0x67, 0xae, 0x85,
        0x3c, 0x6e, 0xf3, 0x72, 0xa5, 0x4f, 0xf5, 0x3a,
        0x51, 0x0e, 0x52, 0x7f, 0x9b, 0x05, 0x68, 0x8c,
        0x1f, 0x83, 0xd9, 0xab, 0x5b, 0xe0, 0xcd, 0x19,
    ];
    let iv_w = Value::u256(SHA256_IV).to_word()?;
    let iv = ir.const_word(orig_src.clone(), iv_w);
    let block = build_sha256_padded_block(ir, &orig_src, x, k)?;
    let blk_in = ir.pair(iv, block);
    let blk_jet = make_jet(ir, "sha_256_block")?;
    let cand = ir.comp(blk_in, blk_jet);
    if ty_eq(&ir.get(cand).src, &orig_src) && ty_eq(&ir.get(cand).tgt, &orig_tgt) {
        Some(cand)
    } else {
        None
    }
}

/// Lower single-block `sha_256_ctx_8_init -> add_K -> finalize` (`K ∈ {1,2,4,8,16,32}`)
/// directly to `sha_256_block` with pre-padded block constants.
pub fn run_ctx8_to_block_opt(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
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
                let mut lowered = None;
                // Form A: Comp(Comp(Pair(init, x), add_K), finalize)
                if jet_short_name(ir, r).as_deref() == Some("sha_256_ctx_8_finalize") {
                    if let Op::Comp(pair_in, add_j) = ir.get(l).op {
                        if let (Some(k), Op::Pair(init_n, x)) =
                            (parse_ctx8_add(ir, add_j), ir.get(pair_in).op.clone())
                        {
                            lowered = try_ctx8_to_block(ir, orig, init_n, x, k);
                        }
                    }
                }
                // Form B: Comp(Pair(init, x), Comp(add_K, finalize))
                if lowered.is_none() {
                    if let (Op::Pair(init_n, x), Op::Comp(add_j, fin_j)) =
                        (ir.get(l).op.clone(), ir.get(r).op.clone())
                    {
                        if jet_short_name(ir, fin_j).as_deref() == Some("sha_256_ctx_8_finalize") {
                            if let Some(k) = parse_ctx8_add(ir, add_j) {
                                lowered = try_ctx8_to_block(ir, orig, init_n, x, k);
                            }
                        }
                    }
                }
                if let Some(cand) = lowered {
                    changes += 1;
                    cand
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

/// If `id` is a zero-extended expression `zext(base : src -> uM)` with total width `N`,
/// return `(base, M, N)`. Handles nested `Pair(0, ...)` and `Comp(base, left_pad_low_M_N)`.
fn unwrap_zext(ir: &DagIr, id: NodeId) -> Option<(NodeId, usize, usize)> {
    let info = ir.get(id);
    let tgt_bits = info.tgt.bit_width();
    if let Op::Comp(l, r) = info.op {
        if let Op::Jet(j) = ir.get(r).op {
            if let Some((m, n)) = parse_pad_jet(&j.to_string(), "left_pad_low_") {
                if n == tgt_bits {
                    return Some((l, m, n));
                }
            }
        }
    }
    if let Op::Pair(l, r) = info.op {
        if is_all_zero_const(ir, l).is_some() && ir.get(l).effects.is_droppable() {
            if let Some((base, m, _)) = unwrap_zext(ir, r) {
                return Some((base, m, tgt_bits));
            }
            let r_bits = ir.get(r).tgt.bit_width();
            return Some((r, r_bits, tgt_bits));
        }
    }
    None
}

/// If `id` is a right-zero-padded expression `rpad(base : src -> uM)` with total width `N`.
fn unwrap_rpad_zero(ir: &DagIr, id: NodeId) -> Option<(NodeId, usize, usize)> {
    let info = ir.get(id);
    let tgt_bits = info.tgt.bit_width();
    if let Op::Comp(l, r) = info.op {
        if let Op::Jet(j) = ir.get(r).op {
            if let Some((m, n)) = parse_pad_jet(&j.to_string(), "right_pad_low_") {
                if n == tgt_bits {
                    return Some((l, m, n));
                }
            }
        }
    }
    if let Op::Pair(l, r) = info.op {
        if is_all_zero_const(ir, r).is_some() && ir.get(r).effects.is_droppable() {
            if let Some((base, m, _)) = unwrap_rpad_zero(ir, l) {
                return Some((base, m, tgt_bits));
            }
            let l_bits = ir.get(l).tgt.bit_width();
            return Some((l, l_bits, tgt_bits));
        }
    }
    None
}

/// If `id` is a left-ones-padded expression `opad(base : src -> uM)` with total width `N`.
fn unwrap_lpad_ones(ir: &DagIr, id: NodeId) -> Option<(NodeId, usize, usize)> {
    let info = ir.get(id);
    let tgt_bits = info.tgt.bit_width();
    if let Op::Comp(l, r) = info.op {
        if let Op::Jet(j) = ir.get(r).op {
            if let Some((m, n)) = parse_pad_jet(&j.to_string(), "left_pad_high_") {
                if n == tgt_bits {
                    return Some((l, m, n));
                }
            }
        }
    }
    if let Op::Pair(l, r) = info.op {
        if is_all_ones_const(ir, l).is_some() && ir.get(l).effects.is_droppable() {
            if let Some((base, m, _)) = unwrap_lpad_ones(ir, r) {
                return Some((base, m, tgt_bits));
            }
            let r_bits = ir.get(r).tgt.bit_width();
            return Some((r, r_bits, tgt_bits));
        }
    }
    None
}

/// If `id` is a right-ones-padded expression.
fn unwrap_rpad_ones(ir: &DagIr, id: NodeId) -> Option<(NodeId, usize, usize)> {
    let info = ir.get(id);
    let tgt_bits = info.tgt.bit_width();
    if let Op::Comp(l, r) = info.op {
        if let Op::Jet(j) = ir.get(r).op {
            if let Some((m, n)) = parse_pad_jet(&j.to_string(), "right_pad_high_") {
                if n == tgt_bits {
                    return Some((l, m, n));
                }
            }
        }
    }
    if let Op::Pair(l, r) = info.op {
        if is_all_ones_const(ir, r).is_some() && ir.get(r).effects.is_droppable() {
            if let Some((base, m, _)) = unwrap_rpad_ones(ir, l) {
                return Some((base, m, tgt_bits));
            }
            let l_bits = ir.get(l).tgt.bit_width();
            return Some((l, l_bits, tgt_bits));
        }
    }
    None
}

fn is_supported_pad(m: usize, n: usize) -> bool {
    matches!(
        (m, n),
        (1, 8)
            | (1, 16)
            | (1, 32)
            | (1, 64)
            | (8, 16)
            | (8, 32)
            | (8, 64)
            | (16, 32)
            | (16, 64)
            | (32, 64)
    )
}

fn try_fold_pair_pad(ir: &mut DagIr, l: NodeId, r: NodeId) -> Option<NodeId> {
    let orig = ir.pair(l, r);
    // Avoid folding constant pairs — const_fold coalesces them into a single Word!
    if ir.is_const_word(l).is_some() && ir.is_const_word(r).is_some() {
        return None;
    }
    let tgt_bits = ir.get(orig).tgt.bit_width();
    let cand = if is_all_zero_const(ir, l).is_some() && ir.get(l).effects.is_droppable() {
        let (base, m, n) = unwrap_zext(ir, orig)?;
        if is_supported_pad(m, n) && n == tgt_bits {
            let jn = make_jet(ir, &format!("left_pad_low_{m}_{n}"))?;
            Some(ir.comp(base, jn))
        } else {
            None
        }
    } else if is_all_zero_const(ir, r).is_some() && ir.get(r).effects.is_droppable() {
        let (base, m, n) = unwrap_rpad_zero(ir, orig)?;
        if is_supported_pad(m, n) && n == tgt_bits {
            let jn = make_jet(ir, &format!("right_pad_low_{m}_{n}"))?;
            Some(ir.comp(base, jn))
        } else {
            None
        }
    } else if is_all_ones_const(ir, l).is_some() && ir.get(l).effects.is_droppable() {
        let (base, m, n) = unwrap_lpad_ones(ir, orig)?;
        if is_supported_pad(m, n) && n == tgt_bits {
            let jn = make_jet(ir, &format!("left_pad_high_{m}_{n}"))?;
            Some(ir.comp(base, jn))
        } else {
            None
        }
    } else if is_all_ones_const(ir, r).is_some() && ir.get(r).effects.is_droppable() {
        let (base, m, n) = unwrap_rpad_ones(ir, orig)?;
        if is_supported_pad(m, n) && n == tgt_bits {
            let jn = make_jet(ir, &format!("right_pad_high_{m}_{n}"))?;
            Some(ir.comp(base, jn))
        } else {
            None
        }
    } else {
        None
    }?;
    if ty_eq(&ir.get(cand).src, &ir.get(orig).src)
        && ty_eq(&ir.get(cand).tgt, &ir.get(orig).tgt)
        && cost_of(ir, cand) < cost_of(ir, orig)
    {
        Some(cand)
    } else {
        None
    }
}

/// Emit `eq_8(c, zext_u2(x))` as a direct 2-bit `Case` on `x : src -> u2`.
/// In Simplicity, `u2 = bit_hi * bit_lo`, where `bit = 1 + 1` (`injl` = 0, `injr` = 1).
fn emit_eq_u2_const(ir: &mut DagIr, x: NodeId, c: u128) -> Option<NodeId> {
    let x_src = ir.get(x).src.clone();
    if c >= 4 {
        if ir.get(x).effects.is_droppable() {
            let bit0 = Value::u1(0).to_word()?;
            return Some(ir.const_word(x_src, bit0));
        } else {
            return None;
        }
    }
    let c1 = (c >> 1) & 1;
    let c0 = c & 1;
    let u = ir.unit_ty.clone();
    let bit_ty = FinalType::two_two_n(0).ok()?;
    let arm_src = FinalType::product(u.clone(), bit_ty.clone());

    let false_arm = {
        let uu = ir.unit(arm_src.clone());
        ir.injl(uu, u.clone())
    };
    let test_b0 = if c0 == 1 {
        let id_b = ir.iden(bit_ty);
        ir.drop_(u, id_b)
    } else {
        let id_b = ir.iden(bit_ty);
        let comp1 = make_jet(ir, "complement_1")?;
        let dr = ir.drop_(u, id_b);
        ir.comp(dr, comp1)
    };
    let case_node = if c1 == 0 {
        ir.case(test_b0, false_arm)
    } else {
        ir.case(false_arm, test_b0)
    };
    Some(ir.comp(x, case_node))
}

fn try_simplify_div_mod_2(ir: &mut DagIr, x: NodeId, r_after: Option<NodeId>) -> Option<NodeId> {
    let x_src = ir.get(x).src.clone();
    let bit0 = ir.const_word(x_src, Value::u1(0).to_word()?);
    let p_in = ir.pair(bit0, x);
    let frs = make_jet(ir, "full_right_shift_32_1")?;
    let shifted = ir.comp(p_in, frs); // (u32, u1)

    if let Some(r) = r_after {
        // Downstream `take h` -> drop the remainder bit completely!
        if let Op::Take(h) = ir.get(r).op {
            let u32_ty = FinalType::two_two_n(5).ok()?;
            let bit_ty = FinalType::two_two_n(0).ok()?;
            let id_q = ir.iden(u32_ty);
            let tk_q = ir.take(id_q, bit_ty);
            let q = ir.comp(shifted, tk_q);
            return Some(if matches!(ir.get(h).op, Op::Iden) {
                q
            } else {
                ir.comp(q, h)
            });
        }
        // Downstream `drop is_zero_32` -> direct `drop complement_1`!
        if let Op::Drop(dc) = ir.get(r).op {
            if let Op::Jet(dj) = ir.get(dc).op {
                let dshort = dj.to_string();
                let dshort = dshort.rsplit("::").next().unwrap_or(&dshort);
                let u32_ty = FinalType::two_two_n(5).ok()?;
                let bit_ty = FinalType::two_two_n(0).ok()?;
                if dshort == "is_zero_32" {
                    let comp1 = make_jet(ir, "complement_1")?;
                    let dr = ir.drop_(u32_ty, comp1);
                    return Some(ir.comp(shifted, dr));
                }
                if dshort == "is_one_32" {
                    let id_b = ir.iden(bit_ty);
                    let dr = ir.drop_(u32_ty, id_b);
                    return Some(ir.comp(shifted, dr));
                }
            }
            // Downstream `drop (comp (pair iden const_0) eq_32)` or similar handled after rewrite
            let lpl = make_jet(ir, "left_pad_low_1_32")?;
            let u32_ty = FinalType::two_two_n(5).ok()?;
            let dr = ir.drop_(u32_ty, lpl);
            let rem = ir.comp(shifted, dr);
            return Some(if matches!(ir.get(dc).op, Op::Iden) {
                rem
            } else {
                ir.comp(rem, dc)
            });
        }
        // Downstream `pair (take h) (drop k)` -> push directly onto `(u32, u1)`!
        if let Op::Pair(rl, rr) = ir.get(r).op {
            if let (Op::Take(h), Op::Drop(k)) = (ir.get(rl).op.clone(), ir.get(rr).op.clone()) {
                let u32_ty = FinalType::two_two_n(5).ok()?;
                let bit_ty = FinalType::two_two_n(0).ok()?;
                let tk = ir.take(h, bit_ty);
                let lpl = make_jet(ir, "left_pad_low_1_32")?;
                let kk = ir.comp(lpl, k);
                let dr = ir.drop_(u32_ty, kk);
                let pr = ir.pair(tk, dr);
                return Some(ir.comp(shifted, pr));
            }
            if let (Op::Drop(k), Op::Take(h)) = (ir.get(rl).op.clone(), ir.get(rr).op.clone()) {
                let u32_ty = FinalType::two_two_n(5).ok()?;
                let bit_ty = FinalType::two_two_n(0).ok()?;
                let lpl = make_jet(ir, "left_pad_low_1_32")?;
                let kk = ir.comp(lpl, k);
                let dr = ir.drop_(u32_ty, kk);
                let tk = ir.take(h, bit_ty);
                let pr = ir.pair(dr, tk);
                return Some(ir.comp(shifted, pr));
            }
        }
        None
    } else {
        let u32_ty = FinalType::two_two_n(5).ok()?;
        let bit_ty = FinalType::two_two_n(0).ok()?;
        let id_q = ir.iden(u32_ty.clone());
        let tk_q = ir.take(id_q, bit_ty);
        let lpl = make_jet(ir, "left_pad_low_1_32")?;
        let dr_r = ir.drop_(u32_ty, lpl);
        let pack = ir.pair(tk_q, dr_r);
        Some(ir.comp(shifted, pack))
    }
}

fn try_simplify_comp_jet(ir: &mut DagIr, l: NodeId, r: NodeId) -> Option<NodeId> {
    let Op::Jet(j) = ir.get(r).op else {
        return None;
    };
    let jname = j.to_string();
    let short = jname.rsplit("::").next().unwrap_or(&jname);
    let orig = ir.comp(l, r);
    let src = ir.get(l).src.clone();

    // 1. Verify on constant `true` -> `unit`
    if short == "verify" {
        if let Some((_, 1)) = const_word_value(ir, l) {
            return Some(ir.unit(src));
        }
        return None;
    }

    // 2. Collapse `is_zero_N(zext(v))` and `is_one_N(zext(v))` (`m ∈ {1, 8, 16, 32}`, `m < n`)
    if matches!(short, "is_zero_8" | "is_zero_16" | "is_zero_32" | "is_zero_64") {
        if let Some((v, m, n)) = unwrap_zext(ir, l) {
            if m < n {
                let cand = match m {
                    1 => {
                        let c1 = make_jet(ir, "complement_1")?;
                        Some(ir.comp(v, c1))
                    }
                    8 | 16 | 32 => {
                        let j = make_jet(ir, &format!("is_zero_{m}"))?;
                        Some(ir.comp(v, j))
                    }
                    _ => None,
                };
                if let Some(c) = cand {
                    if ty_eq(&ir.get(c).src, &ir.get(orig).src)
                        && ty_eq(&ir.get(c).tgt, &ir.get(orig).tgt)
                        && cost_of(ir, c) < cost_of(ir, orig)
                    {
                        return Some(c);
                    }
                }
            }
        }
        return None;
    }
    if matches!(short, "is_one_8" | "is_one_16" | "is_one_32" | "is_one_64") {
        if let Some((v, m, n)) = unwrap_zext(ir, l) {
            if m < n {
                let cand = match m {
                    1 => Some(v),
                    8 | 16 | 32 => {
                        let j = make_jet(ir, &format!("is_one_{m}"))?;
                        Some(ir.comp(v, j))
                    }
                    _ => None,
                };
                if let Some(c) = cand {
                    if ty_eq(&ir.get(c).src, &ir.get(orig).src)
                        && ty_eq(&ir.get(c).tgt, &ir.get(orig).tgt)
                        && cost_of(ir, c) < cost_of(ir, orig)
                    {
                        return Some(c);
                    }
                }
            }
        }
        return None;
    }

    // 3. Binary Core jets on `Pair(a, b)`
    let Op::Pair(a, b) = ir.get(l).op else {
        return None;
    };
    let ca = const_word_value(ir, a);
    let cb = const_word_value(ir, b);
    let a_drop = ir.get(a).effects.is_droppable();
    let b_drop = ir.get(b).effects.is_droppable();

    let cand: NodeId = match short {
        "add_8" | "add_16" | "add_32" | "add_64" => {
            let w = &short[4..];
            if cb.is_some_and(|(_, v)| v == 1) && b_drop {
                let j = make_jet(ir, &format!("increment_{w}"))?;
                Some(ir.comp(a, j))
            } else if ca.is_some_and(|(_, v)| v == 1) && a_drop {
                let j = make_jet(ir, &format!("increment_{w}"))?;
                Some(ir.comp(b, j))
            } else if cb.is_some_and(|(_, v)| v == 0) && b_drop {
                let f = ir.const_word(src, Value::u1(0).to_word()?);
                Some(ir.pair(f, a))
            } else if ca.is_some_and(|(_, v)| v == 0) && a_drop {
                let f = ir.const_word(src, Value::u1(0).to_word()?);
                Some(ir.pair(f, b))
            } else {
                None
            }
        }
        "subtract_8" | "subtract_16" | "subtract_32" | "subtract_64" => {
            let w = &short[9..];
            if cb.is_some_and(|(_, v)| v == 1) && b_drop {
                let j = make_jet(ir, &format!("decrement_{w}"))?;
                Some(ir.comp(a, j))
            } else if cb.is_some_and(|(_, v)| v == 0) && b_drop {
                let f = ir.const_word(src, Value::u1(0).to_word()?);
                Some(ir.pair(f, a))
            } else if short == "subtract_8" && ca.is_some_and(|(_, v)| v == 3) && a_drop {
                // subtract_8(3, zext_u2(x)) -> (false, (0_4, (0_2, (not x_hi, not x_lo))))
                // Uses `u2` `not` directly; cheaper when projected via Rule C or when `c1` beats `sub_8`.
                if let Some((base, 2, 8)) = unwrap_zext(ir, b) {
                    let b_ty = FinalType::two_two_n(0).unwrap();
                    let u2_ty = FinalType::two_two_n(1).unwrap();
                    let c1 = make_jet(ir, "complement_1")?;
                    let nhi = ir.take(c1, b_ty.clone());
                    let nlo = ir.drop_(b_ty, c1);
                    let nu2 = ir.pair(nhi, nlo);
                    let z2 = ir.const_word(u2_ty.clone(), Value::u2(0).to_word()?);
                    let z4 = ir.const_word(u2_ty.clone(), Value::u4(0).to_word()?);
                    let lo4 = ir.pair(z2, nu2);
                    let u8_res = ir.pair(z4, lo4);
                    let f_bit = ir.const_word(u2_ty, Value::u1(0).to_word()?);
                    let full = ir.pair(f_bit, u8_res);
                    let cand = ir.comp(base, full);
                    // Only return from standalone rule when strictly cheaper; projected low-u2 form
                    // is handled directly in `run_jet_opt` (Rule C).
                    if cost_of(ir, cand) < cost_of(ir, orig) {
                        Some(cand)
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            }
        }
        "eq_1" => {
            if cb.is_some_and(|(_, v)| v == 1) && b_drop {
                Some(a)
            } else if ca.is_some_and(|(_, v)| v == 1) && a_drop {
                Some(b)
            } else if cb.is_some_and(|(_, v)| v == 0) && b_drop {
                let j = make_jet(ir, "complement_1")?;
                Some(ir.comp(a, j))
            } else if ca.is_some_and(|(_, v)| v == 0) && a_drop {
                let j = make_jet(ir, "complement_1")?;
                Some(ir.comp(b, j))
            } else {
                None
            }
        }
        "eq_8" | "eq_16" | "eq_32" | "eq_64" => {
            let w = &short[3..];
            if cb.is_some_and(|(_, v)| v == 0) && b_drop {
                let j = make_jet(ir, &format!("is_zero_{w}"))?;
                Some(ir.comp(a, j))
            } else if ca.is_some_and(|(_, v)| v == 0) && a_drop {
                let j = make_jet(ir, &format!("is_zero_{w}"))?;
                Some(ir.comp(b, j))
            } else if cb.is_some_and(|(_, v)| v == 1) && b_drop {
                let j = make_jet(ir, &format!("is_one_{w}"))?;
                Some(ir.comp(a, j))
            } else if ca.is_some_and(|(_, v)| v == 1) && a_drop {
                let j = make_jet(ir, &format!("is_one_{w}"))?;
                Some(ir.comp(b, j))
            } else {
                // eq_W(c, zext_u1(v)) -> complement_1 / v / false (e.g. `check_neg` in `hl_fee_bump`).
                let zext_u1 = if let (Some((_, c)), true) = (ca, a_drop) {
                    unwrap_zext(ir, b).filter(|&(_, m, _)| m == 1).map(|(v, _, _)| (v, c))
                } else if let (Some((_, c)), true) = (cb, b_drop) {
                    unwrap_zext(ir, a).filter(|&(_, m, _)| m == 1).map(|(v, _, _)| (v, c))
                } else {
                    None
                };
                if let Some((v, c)) = zext_u1 {
                    match c {
                        0 => {
                            let j = make_jet(ir, "complement_1")?;
                            Some(ir.comp(v, j))
                        }
                        1 => Some(v),
                        _ if ir.get(v).effects.is_droppable() => {
                            Some(ir.const_word(src, word_for_u(1, 0)?))
                        }
                        _ => None,
                    }
                } else if short == "eq_8" {
                    // eq_8(c, zext_u2(x)) -> direct 2-bit Case dispatch!
                    if let (Some((_, c)), true) = (ca, a_drop) {
                        if let Some((base, 2, 8)) = unwrap_zext(ir, b) {
                            emit_eq_u2_const(ir, base, c)
                        } else {
                            None
                        }
                    } else if let (Some((_, c)), true) = (cb, b_drop) {
                        if let Some((base, 2, 8)) = unwrap_zext(ir, a) {
                            emit_eq_u2_const(ir, base, c)
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
        }
        "and_1" | "and_8" | "and_16" | "and_32" | "and_64" => {
            let bits: usize = short[4..].parse().ok()?;
            let max_v = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 };
            if (cb.is_some_and(|(_, v)| v == 0) || ca.is_some_and(|(_, v)| v == 0)) && a_drop && b_drop {
                Some(ir.const_word(src, word_for_u(bits, 0)?))
            } else if cb.is_some_and(|(_, v)| v == max_v) && b_drop {
                Some(a)
            } else if ca.is_some_and(|(_, v)| v == max_v) && a_drop {
                Some(b)
            } else {
                None
            }
        }
        "or_1" | "or_8" | "or_16" | "or_32" | "or_64" => {
            let bits: usize = short[3..].parse().ok()?;
            let max_v = (1u128 << bits) - 1;
            if (cb.is_some_and(|(_, v)| v == max_v) || ca.is_some_and(|(_, v)| v == max_v)) && a_drop && b_drop {
                Some(ir.const_word(src, word_for_u(bits, max_v)?))
            } else if cb.is_some_and(|(_, v)| v == 0) && b_drop {
                Some(a)
            } else if ca.is_some_and(|(_, v)| v == 0) && a_drop {
                Some(b)
            } else {
                None
            }
        }
        "xor_1" | "xor_8" | "xor_16" | "xor_32" | "xor_64" => {
            let bits: usize = short[4..].parse().ok()?;
            let max_v = (1u128 << bits) - 1;
            if cb.is_some_and(|(_, v)| v == 0) && b_drop {
                Some(a)
            } else if ca.is_some_and(|(_, v)| v == 0) && a_drop {
                Some(b)
            } else if cb.is_some_and(|(_, v)| v == max_v) && b_drop {
                let j = make_jet(ir, &format!("complement_{bits}"))?;
                Some(ir.comp(a, j))
            } else if ca.is_some_and(|(_, v)| v == max_v) && a_drop {
                let j = make_jet(ir, &format!("complement_{bits}"))?;
                Some(ir.comp(b, j))
            } else {
                None
            }
        }
        "left_shift_8" | "left_shift_16" | "left_shift_32" | "left_shift_64" => {
            let bits: usize = short[11..].parse().ok()?;
            if ca.is_some_and(|(_, v)| v == 0) && a_drop {
                Some(b)
            } else if ca.is_some_and(|(_, v)| v >= bits as u128) && a_drop && b_drop {
                Some(ir.const_word(src, word_for_u(bits, 0)?))
            } else {
                None
            }
        }
        "right_shift_8" | "right_shift_16" | "right_shift_32" | "right_shift_64" => {
            let bits: usize = short[12..].parse().ok()?;
            if ca.is_some_and(|(_, v)| v == 0) && a_drop {
                Some(b)
            } else if ca.is_some_and(|(_, v)| v >= bits as u128) && a_drop && b_drop {
                Some(ir.const_word(src, word_for_u(bits, 0)?))
            } else {
                None
            }
        }
        "lt_8" | "lt_16" | "lt_32" | "lt_64" => {
            if cb.is_some_and(|(_, v)| v == 0) && a_drop && b_drop {
                Some(ir.const_word(src, Value::u1(0).to_word()?))
            } else if ca.is_some_and(|(_, v)| v == 0) && a_drop && (short == "lt_64" || short == "lt_32") {
                // lt_W(0, and_W(x, 1 << b)) -> direct log2(W)-step Take/Drop bit selector!
                let bits: usize = if short == "lt_64" { 64 } else { 32 };
                let and_name = if bits == 64 { "and_64" } else { "and_32" };
                let mut res = None;
                if let Op::Comp(and_in, and_j) = ir.get(b).op {
                    if let Op::Jet(aj) = ir.get(and_j).op {
                        let ajn = aj.to_string();
                        if ajn.rsplit("::").next().unwrap_or(&ajn) == and_name {
                            if let Op::Pair(x1, x2) = ir.get(and_in).op {
                                let pair_opt = match (const_word_value(ir, x1), const_word_value(ir, x2)) {
                                    (_, Some((_, m))) if m != 0 && m.is_power_of_two() && ir.get(x2).effects.is_droppable() => Some((x1, m)),
                                    (Some((_, m)), _) if m != 0 && m.is_power_of_two() && ir.get(x1).effects.is_droppable() => Some((x2, m)),
                                    _ => None,
                                };
                                if let Some((x, m)) = pair_opt {
                                    let bit_lsb = m.trailing_zeros() as usize;
                                    if bit_lsb < bits {
                                        let be_idx = (bits - 1) - bit_lsb;
                                        let depth = bits.trailing_zeros() as usize;
                                        let mut cur_ty = FinalType::two_two_n(0).unwrap();
                                        let mut sel = ir.iden(cur_ty.clone());
                                        for j in 0..depth {
                                            let take_right = ((be_idx >> j) & 1) == 1;
                                            let next_ty = FinalType::product(cur_ty.clone(), cur_ty.clone());
                                            sel = if take_right {
                                                ir.drop_(cur_ty.clone(), sel)
                                            } else {
                                                ir.take(sel, cur_ty.clone())
                                            };
                                            cur_ty = next_ty;
                                        }
                                        res = Some(ir.comp(x, sel));
                                    }
                                }
                            }
                        }
                    }
                }
                res
            } else {
                None
            }
        }
        "le_8" | "le_16" | "le_32" | "le_64" => {
            if ca.is_some_and(|(_, v)| v == 0) && a_drop && b_drop {
                Some(ir.const_word(src, Value::u1(1).to_word()?))
            } else {
                None
            }
        }
        "div_mod_32" => {
            if cb.is_some_and(|(_, v)| v == 2) && b_drop {
                try_simplify_div_mod_2(ir, a, None)
            } else {
                None
            }
        }
        _ => None,
    }?;

    if ty_eq(&ir.get(cand).src, &ir.get(orig).src)
        && ty_eq(&ir.get(cand).tgt, &ir.get(orig).tgt)
        && cost_of(ir, cand) < cost_of(ir, orig)
    {
        Some(cand)
    } else {
        None
    }
}

/// Run Core jet peephole & strength-reduction pass bottom-up.
pub fn run_jet_opt(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
    let mut memo: HashMap<NodeId, NodeId> = HashMap::new();
    let mut changes = 0usize;
    let order = ir.post_order(root);

    for id in order {
        let info = ir.get(id).clone();
        let rebuilt = match info.op {
            Op::Pair(l, r) => {
                let l = *memo.get(&l).unwrap_or(&l);
                let r = *memo.get(&r).unwrap_or(&r);
                if let Some(folded) = try_fold_pair_pad(ir, l, r) {
                    changes += 1;
                    folded
                } else {
                    ir.pair(l, r)
                }
            }
            Op::Comp(l, r) => {
                let l = *memo.get(&l).unwrap_or(&l);
                let r = *memo.get(&r).unwrap_or(&r);
                let orig = ir.comp(l, r);

                // Special fusion: comp (comp (pair x 2u32) div_mod_32) r_after
                let dm2_cand = if let Op::Comp(dm_in, dm_j) = ir.get(l).op {
                    if let Op::Jet(j) = ir.get(dm_j).op {
                        let jname = j.to_string();
                        let short = jname.rsplit("::").next().unwrap_or(&jname);
                        if short == "div_mod_32" {
                            if let Op::Pair(x, two) = ir.get(dm_in).op {
                                if const_word_value(ir, two).is_some_and(|(_, v)| v == 2)
                                    && ir.get(two).effects.is_droppable()
                                {
                                    try_simplify_div_mod_2(ir, x, Some(r))
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };

                if let Some(cand) = dm2_cand {
                    if ty_eq(&ir.get(cand).src, &ir.get(orig).src)
                        && ty_eq(&ir.get(cand).tgt, &ir.get(orig).tgt)
                        && cost_of(ir, cand) < cost_of(ir, orig)
                    {
                        changes += 1;
                        memo.insert(id, cand);
                        continue;
                    }
                }

                if let Some(better) = try_simplify_comp_jet(ir, l, r) {
                    changes += 1;
                    better
                } else if let Some(coalesced) = try_coalesce_ctx8_add(ir, l, r) {
                    changes += 1;
                    coalesced
                } else if let Op::Comp(jnode, k) = ir.get(r).op {
                    // Rule C: Associated jet-projection peeling: `Comp(l, Comp(Jet(j), k))`
                    // Special case: `subtract_8(3, zext_u2(x))` projected to low `u2` (`Drop^3(Iden)`)
                    // -> `comp(x, pair(take(complement_1), drop(complement_1)))`!
                    let sub3_u2 = (|| -> Option<NodeId> {
                        let Op::Jet(j) = ir.get(jnode).op else { return None; };
                        let jn = j.to_string();
                        if jn.rsplit("::").next().unwrap_or(&jn) != "subtract_8" {
                            return None;
                        }
                        let Op::Pair(a, b) = ir.get(l).op else { return None; };
                        if !const_word_value(ir, a).is_some_and(|(_, v)| v == 3)
                            || !ir.get(a).effects.is_droppable()
                        {
                            return None;
                        }
                        let (base, 2, 8) = unwrap_zext(ir, b)? else { return None; };
                        // Check `k` is `Drop(Drop(Drop(Iden)))` selecting low `u2` from `(bool, u8)`.
                        let Op::Drop(d1) = ir.get(k).op else { return None; };
                        let Op::Drop(d2) = ir.get(d1).op else { return None; };
                        let Op::Drop(d3) = ir.get(d2).op else { return None; };
                        if !matches!(ir.get(d3).op, Op::Iden) || ir.get(d3).tgt.bit_width() != 2 {
                            return None;
                        }
                        let b_ty = FinalType::two_two_n(0).unwrap();
                        let c1 = make_jet(ir, "complement_1")?;
                        let nhi = ir.take(c1, b_ty.clone());
                        let nlo = ir.drop_(b_ty, c1);
                        let nu2 = ir.pair(nhi, nlo);
                        let cand = ir.comp(base, nu2);
                        if ty_eq(&ir.get(cand).src, &ir.get(orig).src)
                            && ty_eq(&ir.get(cand).tgt, &ir.get(orig).tgt)
                            && cost_of(ir, cand) < cost_of(ir, orig)
                        {
                            Some(cand)
                        } else {
                            None
                        }
                    })();
                    if let Some(c) = sub3_u2 {
                        changes += 1;
                        c
                    } else if matches!(ir.get(jnode).op, Op::Jet(_)) {
                        if let Some(simp) = try_simplify_comp_jet(ir, l, jnode) {
                            let cand = ir.comp(simp, k);
                            if ty_eq(&ir.get(cand).src, &ir.get(orig).src)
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

    fn eval(ir: &DagIr, root: NodeId, inp: &Value) -> Result<Value, String> {
        let redeem = ir.to_redeem(root)?;
        let env = simplicityhl::dummy_env::dummy();
        let mut mac = BitMachine::for_program(&redeem).map_err(|e| e.to_string())?;
        mac.input(inp).map_err(|e| e.to_string())?;
        mac.exec(&redeem, &env).map_err(|e| e.to_string())
    }

    #[test]
    fn verify_eq8_zext_u2_all_pairs() {
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let u4_ty = FinalType::two_two_n(2).unwrap();
        let u2_ty = FinalType::two_two_n(1).unwrap();
        for c in 0u8..8 {
            let mut ir = DagIr::new();
            let x = ir.iden(u2_ty.clone());
            let z2 = ir.const_word(u2_ty.clone(), Value::u2(0).to_word().unwrap());
            let p4 = ir.pair(z2, x);
            let z4 = ir.const_word(u2_ty.clone(), Value::u4(0).to_word().unwrap());
            let zext = ir.pair(z4, p4);
            let kc = ir.const_word(u2_ty.clone(), Value::u8(c).to_word().unwrap());
            let eq_in = ir.pair(kc, zext);
            let eqj = make_jet(&mut ir, "eq_8").unwrap();
            let orig = ir.comp(eq_in, eqj);
            let (opt, ch) = run_jet_opt(&mut ir, orig);
            assert!(ch > 0, "expected eq_8(c={c}, zext_u2(x)) to optimize");
            for xv in 0u8..4 {
                let inp = Value::u2(xv);
                let v1 = eval(&ir, orig, &inp).unwrap();
                let v2 = eval(&ir, opt, &inp).unwrap();
                assert_eq!(v1, v2, "mismatch c={c} x={xv}");
                assert_eq!(v2, Value::u1((c == xv) as u8));
            }
            let _ = (&u8_ty, &u4_ty);
        }
    }

    #[test]
    fn verify_div_mod_32_by_2_edge_cases() {
        let u32_ty = FinalType::two_two_n(5).unwrap();
        let mut ir = DagIr::new();
        let x = ir.iden(u32_ty.clone());
        let two = ir.const_word(u32_ty.clone(), Value::u32(2).to_word().unwrap());
        let pin = ir.pair(x, two);
        let dm = make_jet(&mut ir, "div_mod_32").unwrap();
        let dm_call = ir.comp(pin, dm);
        let iz = make_jet(&mut ir, "is_zero_32").unwrap();
        let dr_iz = ir.drop_(u32_ty.clone(), iz);
        let orig = ir.comp(dm_call, dr_iz);
        let (opt, ch) = run_jet_opt(&mut ir, orig);
        assert!(ch > 0, "expected div_mod_32(x, 2) rem is_zero_32 to optimize");
        for xv in [0u32, 1, 2, 3, 4, 7, 100, 207, 0x7FFF_FFFF, 0x8000_0000, u32::MAX - 1, u32::MAX] {
            let inp = Value::u32(xv);
            let v1 = eval(&ir, orig, &inp).unwrap();
            let v2 = eval(&ir, opt, &inp).unwrap();
            assert_eq!(v1, v2, "div_mod_32 rem mismatch for x={xv}");
        }
    }

    #[test]
    fn verify_add_sub_eq_shift_bitwise_identities() {
        let u8_ty = FinalType::two_two_n(3).unwrap();
        for (jet, rhs, edges) in [
            ("add_8", 1u8, vec![0u8, 1, 127, 254, 255]),
            ("add_8", 0u8, vec![0u8, 1, 127, 254, 255]),
            ("subtract_8", 1u8, vec![0u8, 1, 127, 254, 255]),
            ("subtract_8", 0u8, vec![0u8, 1, 127, 254, 255]),
            ("eq_8", 0u8, vec![0u8, 1, 2, 255]),
            ("eq_8", 1u8, vec![0u8, 1, 2, 255]),
            ("and_8", 0u8, vec![0u8, 1, 0xAA, 255]),
            ("and_8", 255u8, vec![0u8, 1, 0xAA, 255]),
            ("or_8", 0u8, vec![0u8, 1, 0xAA, 255]),
            ("or_8", 255u8, vec![0u8, 1, 0xAA, 255]),
            ("xor_8", 0u8, vec![0u8, 1, 0xAA, 255]),
            ("xor_8", 255u8, vec![0u8, 1, 0xAA, 255]),
        ] {
            let mut ir = DagIr::new();
            let x = ir.iden(u8_ty.clone());
            let k = ir.const_word(u8_ty.clone(), Value::u8(rhs).to_word().unwrap());
            let p = ir.pair(x, k);
            let jn = make_jet(&mut ir, jet).unwrap();
            let orig = ir.comp(p, jn);
            let (opt, ch) = run_jet_opt(&mut ir, orig);
            assert!(ch > 0, "expected {jet}(x, {rhs}) to optimize");
            for xv in edges {
                let inp = Value::u8(xv);
                assert_eq!(eval(&ir, orig, &inp).unwrap(), eval(&ir, opt, &inp).unwrap(),
                    "{jet}({xv}, {rhs}) mismatch");
            }
        }
    }

    #[test]
    fn verify_left_pad_low_8_32() {
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let mut ir = DagIr::new();
        let x = ir.iden(u8_ty.clone());
        let z8 = ir.const_word(u8_ty.clone(), Value::u8(0).to_word().unwrap());
        let p16 = ir.pair(z8, x);
        let z16 = ir.const_word(u8_ty.clone(), Value::u16(0).to_word().unwrap());
        let orig = ir.pair(z16, p16);
        let (opt, ch) = run_jet_opt(&mut ir, orig);
        assert!(ch > 0, "expected zext_8_32 to fold to left_pad_low_8_32");
        for xv in [0u8, 1, 42, 128, 255] {
            let inp = Value::u8(xv);
            assert_eq!(eval(&ir, orig, &inp).unwrap(), eval(&ir, opt, &inp).unwrap());
        }
    }

    #[test]
    fn verify_subtract_8_3_zext_u2_all_4() {
        let u2_ty = FinalType::two_two_n(1).unwrap();
        let u4_ty = FinalType::two_two_n(2).unwrap();
        let bit_ty = FinalType::two_two_n(0).unwrap();
        let mut ir = DagIr::new();
        let x = ir.iden(u2_ty.clone());
        let z2 = ir.const_word(u2_ty.clone(), Value::u2(0).to_word().unwrap());
        let z4 = ir.const_word(u2_ty.clone(), Value::u4(0).to_word().unwrap());
        let lo4 = ir.pair(z2, x);
        let zext = ir.pair(z4, lo4);
        let c3 = ir.const_word(u2_ty.clone(), Value::u8(3).to_word().unwrap());
        let p = ir.pair(c3, zext);
        let sub_j = make_jet(&mut ir, "subtract_8").unwrap();
        // Match SHRINCS's `let (_, (_, s_n)): (u4, (u2, u2)) = <u8>::into(s_n);`
        let d3 = ir.drop_(u2_ty.clone(), x);
        let d2 = ir.drop_(u4_ty, d3);
        let proj = ir.drop_(bit_ty, d2);
        let sub_proj = ir.comp(sub_j, proj);
        let orig = ir.comp(p, sub_proj);
        let (opt, ch) = run_jet_opt(&mut ir, orig);
        assert!(ch > 0, "expected subtract_8(3, zext_u2(x)) -> low u2 to rewrite");
        assert!(cost_of(&ir, opt) < cost_of(&ir, orig));
        for v in 0u8..4 {
            let inp = Value::u2(v);
            assert_eq!(eval(&ir, orig, &inp).unwrap(), eval(&ir, opt, &inp).unwrap());
            assert_eq!(eval(&ir, opt, &inp).unwrap(), Value::u2(3 - v));
        }
    }

    #[test]
    fn verify_lt64_and64_single_bit_all_64_positions() {
        let u64_ty = FinalType::two_two_n(6).unwrap();
        let test_vals: [u64; 5] = [0, 1, u64::MAX, 0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210];
        for b in 0usize..64 {
            let mut ir = DagIr::new();
            let x = ir.iden(u64_ty.clone());
            let mask = ir.const_word(u64_ty.clone(), Value::u64(1u64 << b).to_word().unwrap());
            let p_and = ir.pair(x, mask);
            let and_j = make_jet(&mut ir, "and_64").unwrap();
            let masked = ir.comp(p_and, and_j);
            let z64 = ir.const_word(u64_ty.clone(), Value::u64(0).to_word().unwrap());
            let p_lt = ir.pair(z64, masked);
            let lt_j = make_jet(&mut ir, "lt_64").unwrap();
            let orig = ir.comp(p_lt, lt_j);
            let (opt, ch) = run_jet_opt(&mut ir, orig);
            assert!(ch > 0, "expected lt_64(0, and_64(x, 1<<{b})) to rewrite");
            for &tv in &test_vals {
                let inp = Value::u64(tv);
                assert_eq!(
                    eval(&ir, orig, &inp).unwrap(),
                    eval(&ir, opt, &inp).unwrap(),
                    "bit {b} mismatch for {tv:#x}"
                );
            }
        }
    }

    #[test]
    fn verify_ctx8_add_coalesce_valid_and_malformed() {
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let u256_ty = FinalType::two_two_n(8).unwrap();

        let mut ir = DagIr::new();
        let init_j = make_jet(&mut ir, "sha_256_ctx_8_init").unwrap();
        let ctx_ty = ir.get(init_j).tgt.clone();

        // Shape 1: add_1 + add_1 -> add_2
        let add1 = make_jet(&mut ir, "sha_256_ctx_8_add_1").unwrap();
        let pair_u8 = FinalType::product(u8_ty.clone(), u8_ty.clone());
        let src1 = FinalType::product(ctx_ty.clone(), pair_u8.clone());
        let id_ctx_base = ir.iden(ctx_ty.clone());
        let id_ctx = ir.take(id_ctx_base, pair_u8.clone());
        let id_xy_base = ir.iden(pair_u8);
        let id_xy = ir.drop_(ctx_ty.clone(), id_xy_base);
        let take_x_base = ir.iden(u8_ty.clone());
        let take_x = ir.take(take_x_base, u8_ty.clone());
        let drop_y_base = ir.iden(u8_ty.clone());
        let drop_y = ir.drop_(u8_ty.clone(), drop_y_base);
        let id_x = ir.comp(id_xy, take_x);
        let id_y = ir.comp(id_xy, drop_y);
        let s1_in = ir.pair(id_ctx, id_x);
        let s1 = ir.comp(s1_in, add1);
        let s2_in = ir.pair(s1, id_y);
        let orig1 = ir.comp(s2_in, add1);
        assert!(ty_eq(&ir.get(orig1).src, &src1));
        let (opt1, ch1) = run_jet_opt(&mut ir, orig1);
        assert!(ch1 >= 1, "expected add_1 + add_1 coalescing");

        let valid_ctx = eval(&ir, init_j, &Value::unit()).unwrap();
        let valid_inp1 = Value::product(
            valid_ctx.clone(),
            Value::product(Value::u8(0x61), Value::u8(0x62)),
        );
        assert_eq!(eval(&ir, opt1, &valid_inp1).unwrap(), eval(&ir, orig1, &valid_inp1).unwrap());

        // Overflowing counter Ctx8 (both must fail identically).
        let (buf_v, rest_v) = {
            let p = valid_ctx.as_product().unwrap();
            (p.0.to_value(), p.1.to_value())
        };
        let mid_v = rest_v.as_product().unwrap().1.to_value();
        let overflow_ctx = Value::product(buf_v, Value::product(Value::u64(u64::MAX), mid_v));
        let bad_inp1 = Value::product(
            overflow_ctx.clone(),
            Value::product(Value::u8(0x61), Value::u8(0x62)),
        );
        assert!(eval(&ir, orig1, &bad_inp1).is_err());
        assert!(eval(&ir, opt1, &bad_inp1).is_err());

        // Shape 2: add_32 + add_32 -> add_64
        let add32 = make_jet(&mut ir, "sha_256_ctx_8_add_32").unwrap();
        let src32 = FinalType::product(ctx_ty.clone(), u256_ty.clone());
        let id_c32_base = ir.iden(ctx_ty.clone());
        let id_c32 = ir.take(id_c32_base, u256_ty.clone());
        let id_x32_base = ir.iden(u256_ty);
        let id_x32 = ir.drop_(ctx_ty.clone(), id_x32_base);
        let a_in = ir.pair(id_c32, id_x32);
        let a_step = ir.comp(a_in, add32);
        let y_const = ir.const_word(ctx_ty.clone(), Value::u256([0x42; 32]).to_word().unwrap());
        let id_c_in = ir.iden(ctx_ty);
        let b_in = ir.pair(id_c_in, y_const);
        let b_step = ir.comp(b_in, add32);
        let orig32 = ir.comp(a_step, b_step);
        assert!(ty_eq(&ir.get(orig32).src, &src32));
        let (opt32, ch32) = run_jet_opt(&mut ir, orig32);
        assert!(ch32 >= 1, "expected add_32 + add_32 coalescing");
        let valid_inp32 = Value::product(valid_ctx, Value::u256([0x11; 32]));
        assert_eq!(eval(&ir, opt32, &valid_inp32).unwrap(), eval(&ir, orig32, &valid_inp32).unwrap());
        let bad_inp32 = Value::product(overflow_ctx, Value::u256([0x11; 32]));
        assert!(eval(&ir, orig32, &bad_inp32).is_err());
        assert!(eval(&ir, opt32, &bad_inp32).is_err());
    }

    #[test]
    fn verify_ctx8_init_add_finalize_to_sha256_block() {
        for (k, msg_val) in [
            (8usize, Value::u64(0x0102_0304_0506_0708)),
            (32usize, Value::u256([0xab; 32])),
        ] {
            let mut ir = DagIr::new();
            let src = match k {
                8 => FinalType::two_two_n(6).unwrap(),
                32 => FinalType::two_two_n(8).unwrap(),
                _ => unreachable!(),
            };
            let init_j = make_jet(&mut ir, "sha_256_ctx_8_init").unwrap();
            let u = ir.unit(src.clone());
            let init_src = ir.comp(u, init_j);
            let x = ir.iden(src);
            let pair_in = ir.pair(init_src, x);
            let add_k = make_jet(&mut ir, &format!("sha_256_ctx_8_add_{k}")).unwrap();
            let fin_j = make_jet(&mut ir, "sha_256_ctx_8_finalize").unwrap();
            let step = ir.comp(pair_in, add_k);
            let orig = ir.comp(step, fin_j);

            let (opt, ch) = run_ctx8_to_block_opt(&mut ir, orig);
            assert_eq!(ch, 1, "expected init->add_{k}->finalize lowering");
            let v_orig = eval(&ir, orig, &msg_val).unwrap();
            let v_opt = eval(&ir, opt, &msg_val).unwrap();
            assert_eq!(v_opt, v_orig, "SHA-256 digest mismatch for k={k}");
        }
    }

    #[test]
    fn verify_ctx8_add_coalesce_chain_and_side_expr() {
        let u1_ty = FinalType::two_two_n(0).unwrap();
        let u7_ty = FinalType::product(
            FinalType::two_two_n(2).unwrap(),
            FinalType::product(FinalType::two_two_n(1).unwrap(), u1_ty.clone()),
        );
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let mut ir = DagIr::new();
        let init_j = make_jet(&mut ir, "sha_256_ctx_8_init").unwrap();
        let ctx_ty = ir.get(init_j).tgt.clone();
        let add1 = make_jet(&mut ir, "sha_256_ctx_8_add_1").unwrap();

        // 1. Chain: 4 x add_1 with constant bytes -> single add_4
        let src = ctx_ty.clone();
        let mut cur = ir.iden(src.clone());
        for b in [0x00u8, 0x01, 0x02, 0x03] {
            let c = ir.const_word(src.clone(), Value::u8(b).to_word().unwrap());
            let p = ir.pair(cur, c);
            cur = ir.comp(p, add1);
        }
        let orig_chain = cur;
        let mut opt_chain = orig_chain;
        let mut total_ch = 0usize;
        for _ in 0..4 {
            let (r, ch) = run_jet_opt(&mut ir, opt_chain);
            opt_chain = r;
            total_ch += ch;
            if ch == 0 {
                break;
            }
        }
        assert!(total_ch >= 2, "expected 4x add_1 to coalesce to add_4, ch={total_ch}");
        let has_add4 = ir
            .post_order(opt_chain)
            .into_iter()
            .any(|id| parse_ctx8_add(&ir, id) == Some(4));
        assert!(has_add4, "expected sha_256_ctx_8_add_4 in coalesced chain");
        let valid_ctx = eval(&ir, init_j, &Value::unit()).unwrap();
        assert_eq!(
            eval(&ir, opt_chain, &valid_ctx).unwrap(),
            eval(&ir, orig_chain, &valid_ctx).unwrap()
        );

        // 2. Shape 4a with compound side expr: y_expr = Pair(Drop(Iden(u7)), const_1)
        let s4_src = FinalType::product(ctx_ty.clone(), u7_ty.clone());
        let id_c_base = ir.iden(ctx_ty.clone());
        let id_c = ir.take(id_c_base, u7_ty.clone());
        let id_r_base = ir.iden(u7_ty.clone());
        let id_r = ir.drop_(ctx_ty.clone(), id_r_base);
        let b0 = ir.const_word(s4_src.clone(), Value::u8(0x10).to_word().unwrap());
        let s1_p = ir.pair(id_c, b0);
        let s1 = ir.comp(s1_p, add1);
        let l_pair = ir.pair(s1, id_r);
        let mid_src = FinalType::product(ctx_ty.clone(), u7_ty.clone());
        let take_c_base = ir.iden(ctx_ty.clone());
        let take_c = ir.take(take_c_base, u7_ty.clone());
        let drop_hi_base = ir.iden(u7_ty.clone());
        let drop_hi = ir.drop_(ctx_ty.clone(), drop_hi_base);
        let bit1 = ir.const_word(mid_src, Value::u1(1).to_word().unwrap());
        let y_expr = ir.pair(drop_hi, bit1);
        let r_p = ir.pair(take_c, y_expr);
        let r_step = ir.comp(r_p, add1);
        let orig_s4 = ir.comp(l_pair, r_step);
        let _ = u8_ty;
        let (opt_s4, ch_s4) = run_jet_opt(&mut ir, orig_s4);
        assert!(ch_s4 >= 1, "expected Shape 4a compound side expr coalescing");
        let hi7_val = Value::product(
            Value::u4(0x5),
            Value::product(Value::u2(0x2), Value::u1(0)),
        );
        let inp_s4 = Value::product(valid_ctx, hi7_val);
        assert_eq!(
            eval(&ir, opt_s4, &inp_s4).unwrap(),
            eval(&ir, orig_s4, &inp_s4).unwrap()
        );
    }

    #[test]
    fn verify_eq_zext_u1_and_comp_indep_ctx8_coalesce() {
        let u1_ty = FinalType::two_two_n(0).unwrap();
        let mut ir = DagIr::new();
        let lpl = make_jet(&mut ir, "left_pad_low_1_8").unwrap();
        let eq8 = make_jet(&mut ir, "eq_8").unwrap();
        let id1 = ir.iden(u1_ty.clone());
        let zext = ir.comp(id1, lpl);
        for c in [0u8, 1u8, 2u8] {
            let cw = ir.const_word(u1_ty.clone(), Value::u8(c).to_word().unwrap());
            let p = ir.pair(zext, cw);
            let orig = ir.comp(p, eq8);
            let (opt, ch) = run_jet_opt(&mut ir, orig);
            assert!(ch >= 1, "expected eq_8(zext_u1(v), {c}) rewrite");
            for b in [0u8, 1u8] {
                let inp = Value::u1(b);
                assert_eq!(eval(&ir, opt, &inp).unwrap(), eval(&ir, orig, &inp).unwrap());
            }
        }

        // Generalized retarget_indep_for_jet through Op::Comp (e.g. `comp (unit -> u32) (add_32 -> u256)`).
        let init_j = make_jet(&mut ir, "sha_256_ctx_8_init").unwrap();
        let ctx_ty = ir.get(init_j).tgt.clone();
        let add32 = make_jet(&mut ir, "sha_256_ctx_8_add_32").unwrap();
        let hash_j = make_jet(&mut ir, "sha_256_block").unwrap();
        let iv_w = ir.const_word(ir.unit_ty.clone(), Value::u256([0x11; 32]).to_word().unwrap());
        let blk_w = ir.const_word(ir.unit_ty.clone(), Value::u256([0x22; 32]).to_word().unwrap());
        let blk_w2 = ir.const_word(ir.unit_ty.clone(), Value::u256([0x33; 32]).to_word().unwrap());
        let blk512 = ir.pair(blk_w, blk_w2);
        let h_in = ir.pair(iv_w, blk512);
        let indep_hash = ir.comp(h_in, hash_j);
        let u_ctx = ir.unit(ctx_ty.clone());
        let y_indep = ir.comp(u_ctx, indep_hash);
        let x_w = ir.const_word(ctx_ty.clone(), Value::u256([0xaa; 32]).to_word().unwrap());
        let id_c = ir.iden(ctx_ty.clone());
        let s1_in = ir.pair(id_c, x_w);
        let s1 = ir.comp(s1_in, add32);
        let s2_in = ir.pair(id_c, y_indep);
        let s2 = ir.comp(s2_in, add32);
        let orig_c = ir.comp(s1, s2);
        let (opt_c, ch_c) = run_jet_opt(&mut ir, orig_c);
        assert!(ch_c >= 1, "expected indep Comp Ctx8 coalescing");
        let valid_ctx = eval(&ir, init_j, &Value::unit()).unwrap();
        assert_eq!(eval(&ir, opt_c, &valid_ctx).unwrap(), eval(&ir, orig_c, &valid_ctx).unwrap());
    }

    #[test]
    fn verify_is_zero_and_is_one_zext() {
        let u1_ty = FinalType::two_two_n(0).unwrap();
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let mut ir = DagIr::new();

        // u1 -> u8
        let lpl1 = make_jet(&mut ir, "left_pad_low_1_8").unwrap();
        let id1 = ir.iden(u1_ty);
        let z1 = ir.comp(id1, lpl1);
        for (jname, _vals) in [("is_zero_8", [0u8, 1]), ("is_one_8", [0u8, 1])] {
            let j = make_jet(&mut ir, jname).unwrap();
            let orig = ir.comp(z1, j);
            let (opt, ch) = run_jet_opt(&mut ir, orig);
            assert!(ch >= 1, "expected {jname}(zext_u1) rewrite");
            for b in [0u8, 1] {
                let inp = Value::u1(b);
                assert_eq!(eval(&ir, opt, &inp).unwrap(), eval(&ir, orig, &inp).unwrap());
            }
        }

        // u8 -> u32
        let lpl8 = make_jet(&mut ir, "left_pad_low_8_32").unwrap();
        let id8 = ir.iden(u8_ty);
        let z8 = ir.comp(id8, lpl8);
        for jname in ["is_zero_32", "is_one_32"] {
            let j = make_jet(&mut ir, jname).unwrap();
            let orig = ir.comp(z8, j);
            let (opt, ch) = run_jet_opt(&mut ir, orig);
            assert!(ch >= 1, "expected {jname}(zext_u8) rewrite");
            for v in [0u8, 1, 2, 0xff] {
                let inp = Value::u8(v);
                assert_eq!(eval(&ir, opt, &inp).unwrap(), eval(&ir, orig, &inp).unwrap());
            }
        }
    }
}
