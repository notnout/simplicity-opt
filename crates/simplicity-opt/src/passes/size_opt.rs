//! Pass 5: Wire-Size Constant Compression (`size_opt`).
//!
//! Replaces large `Op::Word(w)` (`n >= 5`, i.e. 32..=1024 bits) with wire-smaller
//! semantically identical `Unit -> 2^(2^n)` DAG expressions using:
//! 1. `sha_256_iv` jet (256-bit constant in ~18 bits instead of 266 bits).
//! 2. Shared half-duplicates (`pair(h, h)` covers all-zero, all-one, and repeated halves).
//! 3. Simplicity pad jets (`left_pad_low`, `left_pad_high`, `right_pad_low`, `right_pad_high`).
//! 4. Recursive `pair(hi, lo)` splitting (e.g. `sha256_tail_0(256)`).
//!
//! Strictly preserves `src = Unit` and exact `tgt = 2^(2^n)`.

use std::collections::HashMap;

use simplicity::jet::Elements;
use simplicity::Value;

use crate::ir::{DagIr, NodeId, Op};
use crate::passes::ty_eq;

/// Exact SHA-256 initial state (`sha_256_iv`) as 32 big-endian bytes.
const SHA256_IV_BYTES: [u8; 32] = [
    0x6a, 0x09, 0xe6, 0x67, 0xbb, 0x67, 0xae, 0x85,
    0x3c, 0x6e, 0xf3, 0x72, 0xa5, 0x4f, 0xf5, 0x3a,
    0x51, 0x0e, 0x52, 0x7f, 0x9b, 0x05, 0x68, 0x8c,
    0x1f, 0x83, 0xd9, 0xab, 0x5b, 0xe0, 0xcd, 0x19,
];

fn bits_to_word(bits: &[bool]) -> Option<simplicity::Word> {
    let n = bits.len();
    if !n.is_power_of_two() || n > 1024 {
        return None;
    }
    let v = if n == 1 {
        Value::u1(bits[0] as u8)
    } else if n == 2 {
        Value::u2(((bits[0] as u8) << 1) | (bits[1] as u8))
    } else if n == 4 {
        let mut x = 0u8;
        for &b in bits {
            x = (x << 1) | (b as u8);
        }
        Value::u4(x)
    } else {
        let mut bytes = vec![0u8; n / 8];
        for (i, &b) in bits.iter().enumerate() {
            if b {
                bytes[i / 8] |= 1u8 << (7 - (i % 8));
            }
        }
        match n {
            8 => Value::u8(bytes[0]),
            16 => Value::u16(u16::from_be_bytes(bytes.try_into().ok()?)),
            32 => Value::u32(u32::from_be_bytes(bytes.try_into().ok()?)),
            64 => Value::u64(u64::from_be_bytes(bytes.try_into().ok()?)),
            128 => Value::u128(u128::from_be_bytes(bytes.try_into().ok()?)),
            256 => Value::u256(bytes.try_into().ok()?),
            512 => Value::u512(bytes.try_into().ok()?),
            1024 => {
                let half = bits.len() / 2;
                let w1 = bits_to_word(&bits[..half])?;
                let w2 = bits_to_word(&bits[half..])?;
                return w1.product(w2);
            }
            _ => return None,
        }
    };
    v.to_word()
}

fn bits_match_bytes(bits: &[bool], expected: &[u8]) -> bool {
    if bits.len() != expected.len() * 8 {
        return false;
    }
    for (i, &byte) in expected.iter().enumerate() {
        for bit in 0..8 {
            let b = ((byte >> (7 - bit)) & 1) == 1;
            if bits[i * 8 + bit] != b {
                return false;
            }
        }
    }
    true
}

fn parse_jet(name: &str) -> Option<Elements> {
    name.parse::<Elements>().ok()
}

/// Recursive wire-bit DP producing a `Unit -> 2^(2^n)` node with minimal estimated wire bits.
fn compress_word(
    ir: &mut DagIr,
    n: u8,
    bits: &[bool],
    memo: &mut HashMap<(u8, Vec<bool>), (usize, NodeId)>,
) -> (usize, NodeId) {
    let key = (n, bits.to_vec());
    if let Some(&cached) = memo.get(&key) {
        return cached;
    }

    let len = 1usize << n;
    debug_assert_eq!(bits.len(), len);
    let raw_node = ir
        .word(bits_to_word(bits).expect("valid power-of-2 word bits"));
    let mut best = (len + 10, raw_node);

    // 2. Shared half-duplicate (`pair(h, h)` covers all-0, all-1, and repeated halves; n >= 4)
    // and Core constant jets (`low_N`, `high_N`, `one_N` for `n in 4..=6`).
    if (4..=6).contains(&n) {
        if bits.iter().all(|&b| !b) {
            if let Some(j) = parse_jet(&format!("low_{len}")) {
                if 18 < best.0 {
                    best = (18, ir.jet(j));
                }
            }
        } else if bits.iter().all(|&b| b) {
            if let Some(j) = parse_jet(&format!("high_{len}")) {
                if 18 < best.0 {
                    best = (18, ir.jet(j));
                }
            }
        } else if bits[..len - 1].iter().all(|&b| !b) && bits[len - 1] {
            if let Some(j) = parse_jet(&format!("one_{len}")) {
                if 18 < best.0 {
                    best = (18, ir.jet(j));
                }
            }
        }
    }
    if n >= 4 {
        let half = len / 2;
        if bits[..half] == bits[half..] {
            let (hb, h) = compress_word(ir, n - 1, &bits[..half], memo);
            let cand_bits = hb + 6;
            if cand_bits < best.0 {
                best = (cand_bits, ir.pair(h, h));
            }
        }
    }

    if n >= 5 {
        // 1. Exact SHA-256 IV jet (256 bits -> ~18 wire bits).
        if n == 8 && bits_match_bytes(bits, &SHA256_IV_BYTES) {
            if let Some(j) = parse_jet("sha_256_iv") {
                let jn = ir.jet(j);
                if 18 < best.0 {
                    best = (18, jn);
                }
            }
        }

        // 3. Simplicity pad jets (`left_pad_low`, `left_pad_high`, `right_pad_low`, `right_pad_high`).
        let half = len / 2;
        let mut m = 1usize;
        while m <= half {
            let m_log2 = m.trailing_zeros() as u8;
            let pad_len = len - m;

            if bits[..pad_len].iter().all(|&b| !b) {
                if let Some(j) = parse_jet(&format!("left_pad_low_{m}_{len}")) {
                    let (ib, inner) = compress_word(ir, m_log2, &bits[pad_len..], memo);
                    let cand_bits = ib + 22;
                    if cand_bits < best.0 {
                        let jn = ir.jet(j);
                        best = (cand_bits, ir.comp(inner, jn));
                    }
                }
            }
            if bits[..pad_len].iter().all(|&b| b) {
                if let Some(j) = parse_jet(&format!("left_pad_high_{m}_{len}")) {
                    let (ib, inner) = compress_word(ir, m_log2, &bits[pad_len..], memo);
                    let cand_bits = ib + 22;
                    if cand_bits < best.0 {
                        let jn = ir.jet(j);
                        best = (cand_bits, ir.comp(inner, jn));
                    }
                }
            }
            if bits[m..].iter().all(|&b| !b) {
                if let Some(j) = parse_jet(&format!("right_pad_low_{m}_{len}")) {
                    let (ib, inner) = compress_word(ir, m_log2, &bits[..m], memo);
                    let cand_bits = ib + 22;
                    if cand_bits < best.0 {
                        let jn = ir.jet(j);
                        best = (cand_bits, ir.comp(inner, jn));
                    }
                }
            }
            if bits[m..].iter().all(|&b| b) {
                if let Some(j) = parse_jet(&format!("right_pad_high_{m}_{len}")) {
                    let (ib, inner) = compress_word(ir, m_log2, &bits[..m], memo);
                    let cand_bits = ib + 22;
                    if cand_bits < best.0 {
                        let jn = ir.jet(j);
                        best = (cand_bits, ir.comp(inner, jn));
                    }
                }
            }

            m *= 2;
        }

        // 4. Recursive `pair(hi, lo)` split for `n >= 6` (e.g. `sha256_tail_0(256)`).
        if n >= 6 && bits[..half] != bits[half..] {
            let (hi_b, hi) = compress_word(ir, n - 1, &bits[..half], memo);
            let (lo_b, lo) = compress_word(ir, n - 1, &bits[half..], memo);
            let cand_bits = hi_b + lo_b + 8;
            if cand_bits < best.0 {
                best = (cand_bits, ir.pair(hi, lo));
            }
        }
    }

    memo.insert(key, best);
    best
}

/// Compress large `Op::Word(w)` (`n >= 5`) literals bottom-up across `root`.
pub fn run_size_opt(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
    let order = ir.post_order(root);
    let mut word_memo: HashMap<(u8, Vec<bool>), (usize, NodeId)> = HashMap::new();
    let mut memo: HashMap<NodeId, NodeId> = HashMap::with_capacity(order.len());
    let mut changes = 0usize;

    for id in order {
        let info = ir.get(id).clone();
        let rebuilt = match info.op {
            Op::Word(ref w) if w.n() >= 4 && w.n() <= 10 => {
                let n = w.n() as u8;
                let bits: Vec<bool> = w.iter().collect();
                let raw_est = (1usize << n) + 10;
                let (est, cand) = compress_word(ir, n, &bits, &mut word_memo);
                if est < raw_est
                    && cand != id
                    && ty_eq(&ir.get(cand).src, &info.src)
                    && ty_eq(&ir.get(cand).tgt, &info.tgt)
                {
                    changes += 1;
                    cand
                } else {
                    id
                }
            }
            Op::Comp(l, r) => {
                let l = *memo.get(&l).unwrap_or(&l);
                let r = *memo.get(&r).unwrap_or(&r);
                ir.comp(l, r)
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
    use crate::cost::encoded_bit_lengths;
    use simplicity::bit_machine::BitMachine;

    fn eval_unit(ir: &DagIr, root: NodeId) -> Value {
        let redeem = ir.to_redeem(root).unwrap();
        let env = simplicityhl::dummy_env::dummy();
        let mut mac = BitMachine::for_program(&redeem).unwrap();
        mac.exec(&redeem, &env).unwrap()
    }

    fn prog_bits(ir: &DagIr, root: NodeId) -> usize {
        let redeem = ir.to_redeem(root).unwrap();
        encoded_bit_lengths(&redeem).0
    }

    #[test]
    fn compress_constants_exact_and_smaller() {
        let sha_pad: [u8; 32] = [
            0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ];
        let sha_tail_256: [u8; 32] = [
            0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0x00,
        ];
        let mut small_42 = [0u8; 32];
        small_42[31] = 0x2a;
        let cases: Vec<(&str, Value)> = vec![
            ("zero_u256", Value::u256([0u8; 32])),
            ("max_u256", Value::u256([0xffu8; 32])),
            ("sha_256_iv", Value::u256(SHA256_IV_BYTES)),
            ("sha_pad_80", Value::u256(sha_pad)),
            ("sha_tail_256", Value::u256(sha_tail_256)),
            ("small_42", Value::u256(small_42)),
            ("deadbeef_rep", Value::u128(0xdead_beef_dead_beef_dead_beef_dead_beef)),
        ];

        // Also double-check `SHA256_IV_BYTES` directly against the live `sha_256_iv` jet!
        {
            let mut ir = DagIr::new();
            let jn = ir.jet("sha_256_iv".parse().unwrap());
            assert_eq!(eval_unit(&ir, jn), Value::u256(SHA256_IV_BYTES));
        }

        for (label, val) in cases {
            let mut ir = DagIr::new();
            let orig = ir.word(val.to_word().unwrap());
            let orig_bits = prog_bits(&ir, orig);
            let (opt, ch) = run_size_opt(&mut ir, orig);
            assert!(ch > 0, "{label}: expected compression to trigger");
            let opt_bits = prog_bits(&ir, opt);
            assert_eq!(eval_unit(&ir, orig), eval_unit(&ir, opt), "{label}: value mismatch");
            assert!(
                opt_bits < orig_bits,
                "{label}: expected fewer encoded bits, got {orig_bits} -> {opt_bits}"
            );
        }
    }

    #[test]
    fn size_opt_compresses_zero_and_one_u64_with_core_jets() {
        for (label, val) in [
            ("low_64", Value::u64(0)),
            ("high_64", Value::u64(u64::MAX)),
            ("one_64", Value::u64(1)),
        ] {
            let mut ir = DagIr::new();
            let orig = ir.word(val.to_word().unwrap());
            let orig_bits = prog_bits(&ir, orig);
            let (opt, ch) = run_size_opt(&mut ir, orig);
            assert!(ch > 0, "{label}: expected jet compression");
            assert!(
                matches!(ir.get(opt).op, Op::Jet(_)),
                "{label}: expected Core constant jet"
            );
            assert_eq!(eval_unit(&ir, orig), eval_unit(&ir, opt), "{label}: value mismatch");
            assert!(
                prog_bits(&ir, opt) < orig_bits,
                "{label}: expected fewer encoded bits, got {orig_bits} -> {}",
                prog_bits(&ir, opt)
            );
        }
    }
}
