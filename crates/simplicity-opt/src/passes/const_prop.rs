//! Pass 3B: Partial-Constant Value Lattice Propagation & Smart Specialization (`const_prop`).
//!
//! Two-phase dataflow pass over `DagIr`:
//! - **Phase A (Zero-Duplication Global Propagation):** Computes incoming `PVal` meet-lattice
//!   values top-down and evaluates pure total Core jets (cached in `jet_eval_cache`),
//!   eliminating dead `Case`/`AssertL`/`AssertR` branches, folding `all_N`/`some_N`/`is_zero_N`/`eq_N`,
//!   and materializing loop-invariant constants (`layer=0`, `tree_adrs=0`, `wots_type=0`, `bit_len`, etc.)
//!   with ZERO DAG duplication.
//! - **Phase B (Smart Value-Sensitive Specialization):** Uses `filter_useful_consts` so only
//!   constants that actually reach a `Case`/`AssertL`/`AssertR` scrutinee or a folding Core jet
//!   (never passive `sha_256_block`/`ctx_8_add_*`/`eq_256` unless all inputs are constant)
//!   drive specialization. Eliminates `O(N^2)` lookups (`pq_lamport`, `get_byte_at_128`,
//!   `for_while` counters, `array_fold` indices) while keeping passive loops 100% shared!
//!
//! Strictly gated: never specializes `has_witness == true` nodes, never duplicates `may_fail`,
//! and enforces strict `max_steps` / `max_new_nodes` budgets and non-regression in `mWU`.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use simplicity::bit_machine::BitMachine;
use simplicity::jet::{Elements, Jet};
use simplicity::types::Final as FinalType;
use simplicity::{Value, Word};

use crate::ir::{DagIr, NodeId, Op};
use crate::passes::const_fold::ConstFoldMode;

use crate::passes::{ir_cost as cost_of, ty_eq};

const MAX_WORD_LOG2: u8 = 10; // 1024 bits

/// Partial-constant value lattice for Simplicity types.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PVal {
    Unknown,
    Unit,
    /// `n` in `0..=10`, `bits.len() == 1 << n`.
    Word(u8, Vec<bool>),
    /// 4-bit bitmask of possible `u2` values (`bit i` set iff `u2 = i` is possible).
    /// Canonicalized so singletons become `Word(1, ..)`, `0b1111` becomes `Unknown`,
    /// and axis-aligned pairs become `Pair(bit, Unknown)` / `Pair(Unknown, bit)`.
    Domain2(u8),
    /// Invariant: never `Pair(Unknown, Unknown)`; equal-width `Word` pairs coalesce up to `n=10`.
    Pair(Arc<PVal>, Arc<PVal>),
    InjL(Arc<PVal>),
    InjR(Arc<PVal>),
}

impl PVal {
    pub fn unknown() -> Arc<Self> {
        Arc::new(Self::Unknown)
    }

    pub fn unit() -> Arc<Self> {
        Arc::new(Self::Unit)
    }

    pub fn bit(b: bool) -> Arc<Self> {
        Arc::new(Self::Word(0, vec![b]))
    }

    pub fn word(n: u8, bits: Vec<bool>) -> Arc<Self> {
        debug_assert_eq!(bits.len(), 1usize << n);
        Arc::new(Self::Word(n, bits))
    }

    pub fn domain2(mask: u8) -> Arc<Self> {
        let m = mask & 0b1111;
        match m {
            0 | 0b1111 => Self::unknown(),
            0b0001 => Self::word(1, vec![false, false]),
            0b0010 => Self::word(1, vec![false, true]),
            0b0100 => Self::word(1, vec![true, false]),
            0b1000 => Self::word(1, vec![true, true]),
            0b0011 => Self::pair(Self::bit(false), Self::unknown()),
            0b1100 => Self::pair(Self::bit(true), Self::unknown()),
            0b0101 => Self::pair(Self::unknown(), Self::bit(false)),
            0b1010 => Self::pair(Self::unknown(), Self::bit(true)),
            _ => Arc::new(Self::Domain2(m)),
        }
    }

    pub fn to_domain2_mask(&self) -> Option<u8> {
        match self {
            Self::Domain2(m) => Some(*m),
            Self::Word(1, b) => Some(1u8 << (((b[0] as u8) << 1) | (b[1] as u8))),
            Self::Pair(hi, lo) => {
                let hm = match hi.as_sum_branch() {
                    Some((b, c)) if matches!(c.as_ref(), Self::Unit) => Some(b),
                    None if matches!(hi.as_ref(), Self::Unknown) => None,
                    _ => return None,
                };
                let lm = match lo.as_sum_branch() {
                    Some((b, c)) if matches!(c.as_ref(), Self::Unit) => Some(b),
                    None if matches!(lo.as_ref(), Self::Unknown) => None,
                    _ => return None,
                };
                let mut mask = 0u8;
                for h in [false, true] {
                    if hm.is_some_and(|x| x != h) {
                        continue;
                    }
                    for l in [false, true] {
                        if lm.is_some_and(|x| x != l) {
                            continue;
                        }
                        mask |= 1u8 << (((h as u8) << 1) | (l as u8));
                    }
                }
                Some(mask)
            }
            _ => None,
        }
    }

    /// Refine a known bit along `path` (false=Take/MSB, true=Drop/LSB) to `bit_val`.
    pub fn refine_bit(pv: &Arc<Self>, path: &[bool], bit_val: bool) -> Arc<Self> {
        if path.is_empty() {
            return match pv.as_ref() {
                Self::Unknown => Self::bit(bit_val),
                Self::Word(0, bits) if bits[0] == bit_val => pv.clone(),
                Self::InjL(c) if !bit_val && matches!(c.as_ref(), Self::Unit) => pv.clone(),
                Self::InjR(c) if bit_val && matches!(c.as_ref(), Self::Unit) => pv.clone(),
                _ => pv.clone(),
            };
        }
        if path.len() == 1 {
            if let Self::Domain2(m) = pv.as_ref() {
                let keep = if !path[0] {
                    // MSB
                    if bit_val { 0b1100 } else { 0b0011 }
                } else {
                    // LSB
                    if bit_val { 0b1010 } else { 0b0101 }
                };
                let nm = *m & keep;
                if nm != 0 {
                    return Self::domain2(nm);
                }
            }
        }
        let (l, r) = pv.split_prod();
        if !path[0] {
            let nl = Self::refine_bit(&l, &path[1..], bit_val);
            Self::pair(nl, r)
        } else {
            let nr = Self::refine_bit(&r, &path[1..], bit_val);
            Self::pair(l, nr)
        }
    }

    /// Exclude a specific `u2` constant value along `path` (for `eq_2(x, c)` false branch).
    pub fn exclude_u2(pv: &Arc<Self>, path: &[bool], val: u8) -> Arc<Self> {
        if val >= 4 {
            return pv.clone();
        }
        if path.is_empty() {
            let m = pv.to_domain2_mask().unwrap_or(0b1111);
            let nm = m & !(1u8 << val);
            return if nm == 0 { pv.clone() } else { Self::domain2(nm) };
        }
        let (l, r) = pv.split_prod();
        if !path[0] {
            Self::pair(Self::exclude_u2(&l, &path[1..], val), r)
        } else {
            Self::pair(l, Self::exclude_u2(&r, &path[1..], val))
        }
    }

    /// Restrict a `u2` value along `path` to exactly `val` (for `eq_2(x, c)` true branch).
    pub fn restrict_u2(pv: &Arc<Self>, path: &[bool], val: u8) -> Arc<Self> {
        if val >= 4 {
            return pv.clone();
        }
        if path.is_empty() {
            return Self::domain2(1u8 << val);
        }
        let (l, r) = pv.split_prod();
        if !path[0] {
            Self::pair(Self::restrict_u2(&l, &path[1..], val), r)
        } else {
            Self::pair(l, Self::restrict_u2(&r, &path[1..], val))
        }
    }

    /// Lattice greatest lower bound (intersection of constraints; `Unknown` is top).
    pub fn intersect(a: &Arc<Self>, b: &Arc<Self>) -> Arc<Self> {
        if a == b {
            return a.clone();
        }
        if matches!(a.as_ref(), Self::Unknown) {
            return b.clone();
        }
        if matches!(b.as_ref(), Self::Unknown) {
            return a.clone();
        }
        if matches!(a.as_ref(), Self::Domain2(_) | Self::Word(1, _))
            || matches!(b.as_ref(), Self::Domain2(_) | Self::Word(1, _))
        {
            if let (Some(m1), Some(m2)) = (a.to_domain2_mask(), b.to_domain2_mask()) {
                let m = m1 & m2;
                return if m == 0 { a.clone() } else { Self::domain2(m) };
            }
        }
        match (a.as_ref(), b.as_ref()) {
            (Self::Pair(l1, r1), Self::Pair(l2, r2)) => {
                Self::pair(Self::intersect(l1, l2), Self::intersect(r1, r2))
            }
            (Self::Word(_, _), Self::Pair(_, _)) | (Self::Pair(_, _), Self::Word(_, _)) => {
                let (l1, r1) = a.split_prod();
                let (l2, r2) = b.split_prod();
                Self::pair(Self::intersect(&l1, &l2), Self::intersect(&r1, &r2))
            }
            _ => a.clone(),
        }
    }

    pub fn pair(l: Arc<Self>, r: Arc<Self>) -> Arc<Self> {
        if matches!(*l, Self::Unknown) && matches!(*r, Self::Unknown) {
            return Self::unknown();
        }
        if let (Self::Word(n1, b1), Self::Word(n2, b2)) = (l.as_ref(), r.as_ref()) {
            if n1 == n2 && *n1 < MAX_WORD_LOG2 {
                let mut combined = Vec::with_capacity(b1.len() + b2.len());
                combined.extend_from_slice(b1);
                combined.extend_from_slice(b2);
                return Arc::new(Self::Word(n1 + 1, combined));
            }
        }
        Arc::new(Self::Pair(l, r))
    }

    pub fn injl(c: Arc<Self>) -> Arc<Self> {
        if matches!(*c, Self::Unit) {
            Self::bit(false)
        } else {
            Arc::new(Self::InjL(c))
        }
    }

    pub fn injr(c: Arc<Self>) -> Arc<Self> {
        if matches!(*c, Self::Unit) {
            Self::bit(true)
        } else {
            Arc::new(Self::InjR(c))
        }
    }

    pub fn has_any_const(&self) -> bool {
        !matches!(self, Self::Unknown)
    }

    pub fn is_fully_known(&self) -> bool {
        match self {
            Self::Unknown | Self::Domain2(_) => false,
            Self::Unit | Self::Word(_, _) => true,
            Self::Pair(l, r) => l.is_fully_known() && r.is_fully_known(),
            Self::InjL(c) | Self::InjR(c) => c.is_fully_known(),
        }
    }

    /// Dataflow meet (intersection of known information; `Unknown` is top).
    pub fn meet(a: &Arc<Self>, b: &Arc<Self>) -> Arc<Self> {
        if a == b {
            return a.clone();
        }
        if matches!(a.as_ref(), Self::Domain2(_) | Self::Word(1, _))
            || matches!(b.as_ref(), Self::Domain2(_) | Self::Word(1, _))
        {
            if let (Some(m1), Some(m2)) = (a.to_domain2_mask(), b.to_domain2_mask()) {
                return Self::domain2(m1 | m2);
            }
        }
        match (a.as_ref(), b.as_ref()) {
            (Self::Unknown, _) | (_, Self::Unknown) => Self::unknown(),
            (Self::Unit, Self::Unit) => Self::unit(),
            (Self::Word(n1, b1), Self::Word(n2, b2)) if n1 == n2 => {
                if *n1 == 0 {
                    Self::unknown()
                } else {
                    let half = b1.len() / 2;
                    let l = Self::meet(
                        &Self::word(n1 - 1, b1[..half].to_vec()),
                        &Self::word(n2 - 1, b2[..half].to_vec()),
                    );
                    let r = Self::meet(
                        &Self::word(n1 - 1, b1[half..].to_vec()),
                        &Self::word(n2 - 1, b2[half..].to_vec()),
                    );
                    Self::pair(l, r)
                }
            }
            (Self::Pair(l1, r1), Self::Pair(l2, r2)) => {
                Self::pair(Self::meet(l1, l2), Self::meet(r1, r2))
            }
            (Self::Word(_, _), Self::Pair(_, _)) | (Self::Pair(_, _), Self::Word(_, _)) => {
                let (l1, r1) = a.split_prod();
                let (l2, r2) = b.split_prod();
                Self::pair(Self::meet(&l1, &l2), Self::meet(&r1, &r2))
            }
            (Self::InjL(c1), Self::InjL(c2)) => Self::injl(Self::meet(c1, c2)),
            (Self::InjR(c1), Self::InjR(c2)) => Self::injr(Self::meet(c1, c2)),
            _ => Self::unknown(),
        }
    }

    pub fn split_prod(&self) -> (Arc<Self>, Arc<Self>) {
        match self {
            Self::Pair(l, r) => (l.clone(), r.clone()),
            Self::Domain2(m) => {
                let hi = if (m & 0b1100) == 0 {
                    Self::bit(false)
                } else if (m & 0b0011) == 0 {
                    Self::bit(true)
                } else {
                    Self::unknown()
                };
                let lo = if (m & 0b1010) == 0 {
                    Self::bit(false)
                } else if (m & 0b0101) == 0 {
                    Self::bit(true)
                } else {
                    Self::unknown()
                };
                (hi, lo)
            }
            Self::Word(n, bits) if *n > 0 => {
                let half = bits.len() / 2;
                (
                    Self::word(n - 1, bits[..half].to_vec()),
                    Self::word(n - 1, bits[half..].to_vec()),
                )
            }
            _ => (Self::unknown(), Self::unknown()),
        }
    }

    pub fn as_sum_branch(&self) -> Option<(bool, Arc<Self>)> {
        match self {
            Self::InjL(c) => Some((false, c.clone())),
            Self::InjR(c) => Some((true, c.clone())),
            Self::Word(0, bits) => Some((bits[0], Self::unit())),
            _ => None,
        }
    }

    pub fn contains_known_bit(&self, target: bool) -> bool {
        match self {
            Self::Unknown | Self::Unit => false,
            Self::Domain2(m) => {
                // True iff ALL possible u2 values in `m` contain `target` in at least one bit position
                // OR (soundly) a fixed bit position equals `target`.
                let (hi, lo) = self.split_prod();
                hi.contains_known_bit(target) || lo.contains_known_bit(target) || {
                    let _ = m;
                    false
                }
            }
            Self::Word(_, bits) => bits.contains(&target),
            Self::Pair(l, r) => l.contains_known_bit(target) || r.contains_known_bit(target),
            Self::InjL(c) => {
                if matches!(c.as_ref(), Self::Unit) {
                    !target
                } else {
                    c.contains_known_bit(target)
                }
            }
            Self::InjR(c) => {
                if matches!(c.as_ref(), Self::Unit) {
                    target
                } else {
                    c.contains_known_bit(target)
                }
            }
        }
    }

    /// True if two partial values provably disagree at some bit position.
    pub fn provably_neq(&self, other: &Self) -> bool {
        if matches!(self, Self::Domain2(_)) || matches!(other, Self::Domain2(_)) {
            if let (Some(m1), Some(m2)) = (self.to_domain2_mask(), other.to_domain2_mask()) {
                return (m1 & m2) == 0;
            }
        }
        match (self, other) {
            (Self::Unknown, _) | (_, Self::Unknown) => false,
            (Self::Word(n1, b1), Self::Word(n2, b2)) if n1 == n2 => {
                b1.iter().zip(b2.iter()).any(|(x, y)| x != y)
            }
            (Self::Pair(l1, r1), Self::Pair(l2, r2)) => {
                l1.provably_neq(l2) || r1.provably_neq(r2)
            }
            (Self::Word(_, _), Self::Pair(_, _)) | (Self::Pair(_, _), Self::Word(_, _)) => {
                let (l1, r1) = self.split_prod();
                let (l2, r2) = other.split_prod();
                l1.provably_neq(&l2) || r1.provably_neq(&r2)
            }
            (a, b) => match (a.as_sum_branch(), b.as_sum_branch()) {
                (Some((ra, ca)), Some((rb, cb))) => ra != rb || ca.provably_neq(&cb),
                _ => false,
            },
        }
    }

    pub fn from_word(w: &Word) -> Arc<Self> {
        let n = w.n() as u8;
        if n > MAX_WORD_LOG2 {
            return Self::unknown();
        }
        Self::word(n, w.iter().collect())
    }

    pub fn to_word(&self) -> Option<Word> {
        match self {
            Self::Word(_, bits) => bits_to_value(bits).to_word(),
            Self::InjL(c) if matches!(c.as_ref(), Self::Unit) => Value::u1(0).to_word(),
            Self::InjR(c) if matches!(c.as_ref(), Self::Unit) => Value::u1(1).to_word(),
            _ => None,
        }
    }

    pub fn to_value(&self, ty: &FinalType) -> Option<Value> {
        match self {
            Self::Unknown | Self::Domain2(_) => None,
            Self::Unit => {
                if ty.is_unit() {
                    Some(Value::unit())
                } else {
                    None
                }
            }
            Self::Word(_, bits) => {
                if ty.bit_width() == bits.len() {
                    Some(bits_to_value(bits))
                } else {
                    None
                }
            }
            Self::Pair(l, r) => {
                let (lt, rt) = ty.as_product()?;
                Some(Value::product(l.to_value(lt)?, r.to_value(rt)?))
            }
            Self::InjL(c) => {
                let (lt, rt) = ty.as_sum()?;
                Some(Value::left(c.to_value(lt)?, rt.clone()))
            }
            Self::InjR(c) => {
                let (lt, rt) = ty.as_sum()?;
                Some(Value::right(lt.clone(), c.to_value(rt)?))
            }
        }
    }

    pub fn from_value(val: &Value, ty: &FinalType) -> Arc<Self> {
        if ty.is_unit() {
            return Self::unit();
        }
        if ty.bit_width() <= (1usize << MAX_WORD_LOG2) {
            if let Some(w) = val.to_word() {
                if w.n() <= MAX_WORD_LOG2 as usize {
                    return Self::from_word(&w);
                }
            }
        }
        if let Some((lt, rt)) = ty.as_product() {
            if let Some((lv, rv)) = val.as_product() {
                return Self::pair(
                    Self::from_value(&lv.to_value(), lt),
                    Self::from_value(&rv.to_value(), rt),
                );
            }
        }
        if let Some((lt, rt)) = ty.as_sum() {
            if let Some(lv) = val.as_left() {
                return Self::injl(Self::from_value(&lv.to_value(), lt));
            }
            if let Some(rv) = val.as_right() {
                return Self::injr(Self::from_value(&rv.to_value(), rt));
            }
        }
        Self::unknown()
    }
}

fn bits_to_value(bits: &[bool]) -> Value {
    if bits.len() == 1 {
        Value::u1(bits[0] as u8)
    } else {
        let half = bits.len() / 2;
        Value::product(bits_to_value(&bits[..half]), bits_to_value(&bits[half..]))
    }
}

/// Emit a concrete DAG node computing `pv : src -> ty` when `pv` is fully known.
fn emit_pval(ir: &mut DagIr, src: Arc<FinalType>, ty: &Arc<FinalType>, pv: &PVal) -> Option<NodeId> {
    if ty.bit_width() > (1usize << MAX_WORD_LOG2) {
        return None;
    }
    match pv {
        PVal::Unknown | PVal::Domain2(_) => None,
        PVal::Unit => {
            if ty.is_unit() {
                Some(ir.unit(src))
            } else {
                None
            }
        }
        PVal::Word(_, bits) => {
            if ty.bit_width() != bits.len() {
                return None;
            }
            let w = bits_to_value(bits).to_word()?;
            Some(ir.const_word(src, w))
        }
        PVal::Pair(l, r) => {
            let (lt, rt) = ty.as_product()?;
            let ln = emit_pval(ir, src.clone(), lt, l)?;
            let rn = emit_pval(ir, src, rt, r)?;
            Some(ir.pair(ln, rn))
        }
        PVal::InjL(c) => {
            let (lt, rt) = ty.as_sum()?;
            if lt.is_unit() && rt.is_unit() {
                return Some(ir.const_word(src, Value::u1(0).to_word()?));
            }
            let cn = emit_pval(ir, src, lt, c)?;
            Some(ir.injl(cn, rt.clone()))
        }
        PVal::InjR(c) => {
            let (lt, rt) = ty.as_sum()?;
            if lt.is_unit() && rt.is_unit() {
                return Some(ir.const_word(src, Value::u1(1).to_word()?));
            }
            let cn = emit_pval(ir, src, rt, c)?;
            Some(ir.injr(lt.clone(), cn))
        }
    }
}

/// Cached `BitMachine` evaluator for pure total Core jets.
struct JetEvalCache {
    cache: HashMap<(Elements, Arc<PVal>), Arc<PVal>>,
}

impl JetEvalCache {
    fn new() -> Self {
        Self {
            cache: HashMap::new(),
        }
    }

    fn eval_jet(&mut self, jet: Elements, arg: &Arc<PVal>) -> Arc<PVal> {
        let jname = jet.to_string();
        let short = jname.rsplit("::").next().unwrap_or(&jname);

        // Partial bit folding works even when `arg` is NOT fully known!
        if short.starts_with("all_") && arg.contains_known_bit(false) {
            return PVal::bit(false);
        }
        if short.starts_with("some_") && arg.contains_known_bit(true) {
            return PVal::bit(true);
        }
        if short.starts_with("is_zero_") && arg.contains_known_bit(true) {
            return PVal::bit(false);
        }
        if short.starts_with("eq_") {
            let (l, r) = arg.split_prod();
            if l.provably_neq(&r) {
                return PVal::bit(false);
            }
        }
        if short == "and_1" || short == "and_8" || short == "and_16" || short == "and_32" || short == "and_64" {
            let (l, r) = arg.split_prod();
            if let Some(lw) = l.to_word() {
                if lw.iter().all(|b| !b) {
                    return l;
                }
                if lw.iter().all(|b| b) && r.has_any_const() {
                    return r;
                }
            }
            if let Some(rw) = r.to_word() {
                if rw.iter().all(|b| !b) {
                    return r;
                }
                if rw.iter().all(|b| b) && l.has_any_const() {
                    return l;
                }
            }
        }
        if short == "or_1" || short == "or_8" || short == "or_16" || short == "or_32" || short == "or_64" {
            let (l, r) = arg.split_prod();
            if let Some(lw) = l.to_word() {
                if lw.iter().all(|b| b) {
                    return l;
                }
                if lw.iter().all(|b| !b) && r.has_any_const() {
                    return r;
                }
            }
            if let Some(rw) = r.to_word() {
                if rw.iter().all(|b| b) {
                    return r;
                }
                if rw.iter().all(|b| !b) && l.has_any_const() {
                    return l;
                }
            }
        }
        if short == "xor_1" || short == "xor_8" || short == "xor_16" || short == "xor_32" || short == "xor_64" {
            let (l, r) = arg.split_prod();
            if let Some(lw) = l.to_word() {
                if lw.iter().all(|b| !b) && r.has_any_const() {
                    return r;
                }
            }
            if let Some(rw) = r.to_word() {
                if rw.iter().all(|b| !b) && l.has_any_const() {
                    return l;
                }
            }
        }
        if matches!(short, "add_8" | "add_16" | "add_32" | "add_64") {
            let (l, r) = arg.split_prod();
            if let Some(lw) = l.to_word() {
                if lw.iter().all(|b| !b) && r.has_any_const() {
                    return PVal::pair(PVal::bit(false), r);
                }
            }
            if let Some(rw) = r.to_word() {
                if rw.iter().all(|b| !b) && l.has_any_const() {
                    return PVal::pair(PVal::bit(false), l);
                }
            }
        }
        if matches!(short, "subtract_8" | "subtract_16" | "subtract_32" | "subtract_64") {
            let (l, r) = arg.split_prod();
            if let Some(rw) = r.to_word() {
                if rw.iter().all(|b| !b) && l.has_any_const() {
                    return PVal::pair(PVal::bit(false), l);
                }
            }
        }
        if matches!(
            short,
            "left_shift_8" | "left_shift_16" | "left_shift_32" | "left_shift_64"
                | "right_shift_8" | "right_shift_16" | "right_shift_32" | "right_shift_64"
        ) {
            let (sh, val) = arg.split_prod();
            if let Some(sw) = sh.to_word() {
                if sw.iter().all(|b| !b) && val.has_any_const() {
                    return val;
                }
            }
        }
        if short == "eq_1" {
            let (l, r) = arg.split_prod();
            if let Some((true, _)) = l.as_sum_branch() {
                if r.has_any_const() {
                    return r;
                }
            }
            if let Some((true, _)) = r.as_sum_branch() {
                if l.has_any_const() {
                    return l;
                }
            }
        }
        if let Some(rest) = short.strip_prefix("left_pad_low_") {
            if arg.has_any_const() && !arg.is_fully_known() {
                let mut it = rest.split('_');
                if let (Some(ms), Some(ns)) = (it.next(), it.next()) {
                    if let (Ok(mut w), Ok(target)) = (ms.parse::<usize>(), ns.parse::<usize>()) {
                        if w.is_power_of_two() && target.is_power_of_two() && w < target && target <= 1024 {
                            let mut cur = arg.clone();
                            while w < target {
                                let log2 = w.trailing_zeros() as u8;
                                cur = PVal::pair(PVal::word(log2, vec![false; w]), cur);
                                w *= 2;
                            }
                            return cur;
                        }
                    }
                }
            }
        }

        if !arg.is_fully_known() {
            return PVal::unknown();
        }
        let key = (jet, arg.clone());
        if let Some(res) = self.cache.get(&key) {
            return res.clone();
        }
        let src_ty = jet.source_ty().to_final();
        let tgt_ty = jet.target_ty().to_final();
        let res = (|| {
            let arg_val = arg.to_value(&src_ty)?;
            let mut tmp_ir = DagIr::new();
            let jn = tmp_ir.jet(jet);
            let redeem = tmp_ir.to_redeem(jn).ok()?;
            let env = simplicityhl::dummy_env::dummy();
            let mut mac = BitMachine::for_program(&redeem).ok()?;
            mac.input(&arg_val).ok()?;
            let out_val = mac.exec(&redeem, &env).ok()?;
            Some(PVal::from_value(&out_val, &tgt_ty))
        })()
        .unwrap_or_else(PVal::unknown);
        if self.cache.len() < 50_000 {
            self.cache.insert(key, res.clone());
        }
        res
    }
}

/// Mask of useful input leaf positions along a binary product tree.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum UseMask {
    None,
    All,
    SumTag(Box<UseMask>),
    Prod(Box<UseMask>, Box<UseMask>),
}

impl UseMask {
    fn from_path(path: &[bool]) -> Self {
        if path.is_empty() {
            Self::All
        } else if !path[0] {
            Self::Prod(Box::new(Self::from_path(&path[1..])), Box::new(Self::None))
        } else {
            Self::Prod(Box::new(Self::None), Box::new(Self::from_path(&path[1..])))
        }
    }

    fn join(a: Self, b: Self) -> Self {
        match (a, b) {
            (Self::All, _) | (_, Self::All) => Self::All,
            (Self::None, x) | (x, Self::None) => x,
            (Self::SumTag(x), Self::SumTag(y)) => Self::SumTag(Box::new(Self::join(*x, *y))),
            (Self::SumTag(x), Self::Prod(l, r)) | (Self::Prod(l, r), Self::SumTag(x)) => {
                // Conservative join between sum-tag mask and product mask
                let _ = (x, l, r);
                Self::All
            }
            (Self::Prod(l1, r1), Self::Prod(l2, r2)) => {
                Self::Prod(Box::new(Self::join(*l1, *l2)), Box::new(Self::join(*r1, *r2)))
            }
        }
    }

    fn split_prod(&self) -> (Self, Self) {
        match self {
            Self::All => (Self::All, Self::All),
            Self::None => (Self::None, Self::None),
            Self::SumTag(_) => (Self::All, Self::All),
            Self::Prod(l, r) => ((**l).clone(), (**r).clone()),
        }
    }

    fn apply(&self, pv: &Arc<PVal>) -> Arc<PVal> {
        match self {
            Self::None => PVal::unknown(),
            Self::All => pv.clone(),
            Self::SumTag(inner) => match pv.as_ref() {
                PVal::InjL(c) => PVal::injl(inner.apply(c)),
                PVal::InjR(c) => PVal::injr(inner.apply(c)),
                PVal::Word(0, _) => pv.clone(),
                _ => PVal::unknown(),
            },
            Self::Prod(lm, rm) => {
                if !pv.has_any_const() {
                    return PVal::unknown();
                }
                let (l, r) = pv.split_prod();
                PVal::pair(lm.apply(&l), rm.apply(&r))
            }
        }
    }
}

/// Return a selector path (`false`=Take/left, `true`=Drop/right) to the first known bit
/// equal to `target` in `pv`.
fn first_known_bit_path(pv: &PVal, target: bool, path: &mut Vec<bool>) -> bool {
    match pv {
        PVal::Unknown | PVal::Unit | PVal::Domain2(_) => false,
        PVal::Word(0, bits) => bits[0] == target,
        PVal::Word(_, bits) => {
            if let Some(pos) = bits.iter().position(|&b| b == target) {
                let n = bits.len().trailing_zeros() as usize;
                for i in (0..n).rev() {
                    path.push(((pos >> i) & 1) == 1);
                }
                true
            } else {
                false
            }
        }
        PVal::Pair(l, r) => {
            path.push(false);
            if first_known_bit_path(l, target, path) {
                return true;
            }
            path.pop();
            path.push(true);
            if first_known_bit_path(r, target, path) {
                return true;
            }
            path.pop();
            false
        }
        PVal::InjL(c) => matches!(c.as_ref(), PVal::Unit) && !target,
        PVal::InjR(c) => matches!(c.as_ref(), PVal::Unit) && target,
    }
}

/// Return a pair of selector paths `(pl, pr)` witnessing `l != r` at a single bit/tag.
fn first_diff_bit_paths(l: &PVal, r: &PVal, cur: &mut Vec<bool>) -> Option<(Vec<bool>, Vec<bool>)> {
    if let (Some(m1), Some(m2)) = (l.to_domain2_mask(), r.to_domain2_mask()) {
        if (m1 & m2) == 0 {
            return Some((cur.clone(), cur.clone()));
        }
    }
    match (l, r) {
        (PVal::Unknown, _) | (_, PVal::Unknown) => None,
        (PVal::Word(0, b1), PVal::Word(0, b2)) => {
            if b1[0] != b2[0] {
                Some((cur.clone(), cur.clone()))
            } else {
                None
            }
        }
        (PVal::Word(n1, b1), PVal::Word(n2, b2)) if n1 == n2 => {
            let pos = b1.iter().zip(b2.iter()).position(|(x, y)| x != y)?;
            let n = *n1 as usize;
            let mut p = cur.clone();
            for i in (0..n).rev() {
                p.push(((pos >> i) & 1) == 1);
            }
            Some((p.clone(), p))
        }
        (PVal::Pair(l1, r1), PVal::Pair(l2, r2)) => {
            cur.push(false);
            if let Some(res) = first_diff_bit_paths(l1, l2, cur) {
                cur.pop();
                return Some(res);
            }
            cur.pop();
            cur.push(true);
            let res = first_diff_bit_paths(r1, r2, cur);
            cur.pop();
            res
        }
        (PVal::Word(_, _), PVal::Pair(_, _)) | (PVal::Pair(_, _), PVal::Word(_, _)) => {
            let (l1, r1) = l.split_prod();
            let (l2, r2) = r.split_prod();
            cur.push(false);
            if let Some(res) = first_diff_bit_paths(&l1, &l2, cur) {
                cur.pop();
                return Some(res);
            }
            cur.pop();
            cur.push(true);
            let res = first_diff_bit_paths(&r1, &r2, cur);
            cur.pop();
            res
        }
        (a, b) => match (a.as_sum_branch(), b.as_sum_branch()) {
            (Some((ra, _)), Some((rb, _))) if ra != rb => Some((cur.clone(), cur.clone())),
            _ => None,
        },
    }
}

/// Unified demand-driven, value-aware useful-constant mask.
///
/// Handles all four combinations of `(env: Option<&Arc<PVal>>, out_mask: UseMask)` in one
/// function:
/// - `UseMask::None`: still scans internal `Case`/`AssertL`/`AssertR`/`verify`/`left_shift_*`/
///   `right_shift_*` so dead-output assertions keep their constant inputs, while passive jets
///   (`sha_256_block`, `sha_256_ctx_8_add_*`, `add_32`) demand `None`.
/// - `UseMask::SumTag(inner)`: propagates strictly through `InjL`/`InjR`/`Comp`/`Case`/`Take`/`Drop`
///   without escalating to `All` (so `hash_loop`'s `sha_256_ctx_8_add_1(ctx, byte)` in `Right(new_ctx)`
///   keeps `byte` masked out!).
/// - `Op::Comp(l, r)`: always joins `ml_self` (`l` under `None`) with `ml_from_r` (`l` under `mr`).
/// - Value-aware short-circuiting on `all_*`/`some_*`/`is_zero_*`/`eq_*` and taken `Case` arms.
struct UsefulMaskCtx<'a> {
    jets: &'a mut JetEvalCache,
    eval_memo: &'a mut HashMap<(NodeId, Arc<PVal>), Arc<PVal>>,
    memo: &'a mut HashMap<(NodeId, Option<Arc<PVal>>, UseMask), UseMask>,
}

impl UsefulMaskCtx<'_> {
    fn compute(
        &mut self,
        ir: &DagIr,
        body: NodeId,
        env: Option<&Arc<PVal>>,
        out_mask: &UseMask,
        depth: usize,
    ) -> UseMask {
        let active_env = env.filter(|e| e.has_any_const());
        if depth > 256 || self.memo.len() > 100_000 {
            return if matches!(out_mask, UseMask::None) {
                UseMask::None
            } else {
                UseMask::All
            };
        }
        let key = (body, active_env.cloned(), out_mask.clone());
        if let Some(cached) = self.memo.get(&key) {
            return cached.clone();
        }
        let res = match ir.get(body).op {
            Op::Unit | Op::Word(_) | Op::Witness { .. } | Op::Fail(_) => UseMask::None,
            Op::Iden => out_mask.clone(),
            Op::Jet(j) => {
                let jname = j.to_string();
                let short = jname.rsplit("::").next().unwrap_or(&jname);
                if short == "verify" {
                    UseMask::All
                } else if matches!(out_mask, UseMask::None) {
                    if short.starts_with("left_shift_") || short.starts_with("right_shift_") {
                        UseMask::Prod(Box::new(UseMask::All), Box::new(UseMask::None))
                    } else {
                        UseMask::None
                    }
                } else if let Some(e) = active_env {
                    if short.starts_with("all_") {
                        let mut p = Vec::new();
                        if first_known_bit_path(e, false, &mut p) {
                            UseMask::from_path(&p)
                        } else {
                            UseMask::All
                        }
                    } else if short.starts_with("some_") || short.starts_with("is_zero_") {
                        let mut p = Vec::new();
                        if first_known_bit_path(e, true, &mut p) {
                            UseMask::from_path(&p)
                        } else {
                            UseMask::All
                        }
                    } else if short.starts_with("eq_") {
                        let (l, r) = e.split_prod();
                        let mut cur = Vec::new();
                        if let Some((pl, pr)) = first_diff_bit_paths(&l, &r, &mut cur) {
                            UseMask::Prod(
                                Box::new(UseMask::from_path(&pl)),
                                Box::new(UseMask::from_path(&pr)),
                            )
                        } else {
                            UseMask::All
                        }
                    } else {
                        UseMask::All
                    }
                } else {
                    UseMask::All
                }
            }
            Op::Take(c) => {
                let ce = active_env.map(|e| e.split_prod().0);
                let mc = self.compute(ir, c, ce.as_ref(), out_mask, depth + 1);
                if matches!(mc, UseMask::None) {
                    UseMask::None
                } else {
                    UseMask::Prod(Box::new(mc), Box::new(UseMask::None))
                }
            }
            Op::Drop(c) => {
                let ce = active_env.map(|e| e.split_prod().1);
                let mc = self.compute(ir, c, ce.as_ref(), out_mask, depth + 1);
                if matches!(mc, UseMask::None) {
                    UseMask::None
                } else {
                    UseMask::Prod(Box::new(UseMask::None), Box::new(mc))
                }
            }
            Op::Pair(l, r) => {
                let (lm, rm) = match out_mask {
                    UseMask::Prod(a, b) => (a.as_ref(), b.as_ref()),
                    UseMask::SumTag(_) => {
                        return UseMask::join(
                            self.compute(ir, l, active_env, &UseMask::All, depth + 1),
                            self.compute(ir, r, active_env, &UseMask::All, depth + 1),
                        );
                    }
                    _ => (out_mask, out_mask),
                };
                let ml = self.compute(ir, l, active_env, lm, depth + 1);
                let mr = self.compute(ir, r, active_env, rm, depth + 1);
                UseMask::join(ml, mr)
            }
            Op::InjL(c) | Op::InjR(c) => {
                let inner = match out_mask {
                    UseMask::SumTag(m) => m.as_ref(),
                    _ => out_mask,
                };
                self.compute(ir, c, active_env, inner, depth + 1)
            }
            Op::Comp(l, r) => {
                let ml_self = self.compute(ir, l, active_env, &UseMask::None, depth + 1);
                let lv_opt = active_env.map(|e| {
                    let empty_ov = HashMap::new();
                    eval_with_env_shallow(ir, l, e, &empty_ov, self.jets, self.eval_memo, 0)
                });
                let mr = self.compute(ir, r, lv_opt.as_ref(), out_mask, depth + 1);
                let ml_from_r = if matches!(mr, UseMask::None) {
                    UseMask::None
                } else {
                    self.compute(ir, l, active_env, &mr, depth + 1)
                };
                UseMask::join(ml_self, ml_from_r)
            }
            Op::Case(l, r) => {
                let split_e = active_env.map(|e| e.split_prod());
                let branch = split_e.as_ref().and_then(|(ab, _)| ab.as_sum_branch());
                match branch {
                    Some((false, av)) => {
                        let c_val = split_e.unwrap().1;
                        let le = PVal::pair(av, c_val);
                        let ml = self.compute(ir, l, Some(&le), out_mask, depth + 1);
                        let (al, cl) = ml.split_prod();
                        let tag_m = if matches!(al, UseMask::None) {
                            UseMask::SumTag(Box::new(UseMask::None))
                        } else {
                            UseMask::All
                        };
                        UseMask::Prod(Box::new(tag_m), Box::new(cl))
                    }
                    Some((true, bv)) => {
                        let c_val = split_e.unwrap().1;
                        let re = PVal::pair(bv, c_val);
                        let mr = self.compute(ir, r, Some(&re), out_mask, depth + 1);
                        let (ar, cr) = mr.split_prod();
                        let tag_m = if matches!(ar, UseMask::None) {
                            UseMask::SumTag(Box::new(UseMask::None))
                        } else {
                            UseMask::All
                        };
                        UseMask::Prod(Box::new(tag_m), Box::new(cr))
                    }
                    None => {
                        let le = split_e.as_ref().map(|(_, c)| PVal::pair(PVal::unknown(), c.clone()));
                        let re = split_e.as_ref().map(|(_, c)| PVal::pair(PVal::unknown(), c.clone()));
                        let ml = self.compute(ir, l, le.as_ref(), out_mask, depth + 1);
                        let mr = self.compute(ir, r, re.as_ref(), out_mask, depth + 1);
                        let (al, cl) = ml.split_prod();
                        let (ar, cr) = mr.split_prod();
                        let tag_m = if matches!(al, UseMask::None) && matches!(ar, UseMask::None) {
                            UseMask::SumTag(Box::new(UseMask::None))
                        } else {
                            UseMask::All
                        };
                        UseMask::Prod(Box::new(tag_m), Box::new(UseMask::join(cl, cr)))
                    }
                }
            }
            Op::AssertL(l, _) => {
                let le = active_env.map(|e| {
                    let (ab, c) = e.split_prod();
                    let av = match ab.as_sum_branch() {
                        Some((false, v)) => v,
                        _ => PVal::unknown(),
                    };
                    PVal::pair(av, c)
                });
                let ml = self.compute(ir, l, le.as_ref(), out_mask, depth + 1);
                let (al, cl) = ml.split_prod();
                let tag_m = if matches!(al, UseMask::None) {
                    UseMask::SumTag(Box::new(UseMask::None))
                } else {
                    UseMask::All
                };
                UseMask::Prod(Box::new(tag_m), Box::new(cl))
            }
            Op::AssertR(_, r) => {
                let re = active_env.map(|e| {
                    let (ab, c) = e.split_prod();
                    let bv = match ab.as_sum_branch() {
                        Some((true, v)) => v,
                        _ => PVal::unknown(),
                    };
                    PVal::pair(bv, c)
                });
                let mr = self.compute(ir, r, re.as_ref(), out_mask, depth + 1);
                let (ar, cr) = mr.split_prod();
                let tag_m = if matches!(ar, UseMask::None) {
                    UseMask::SumTag(Box::new(UseMask::None))
                } else {
                    UseMask::All
                };
                UseMask::Prod(Box::new(tag_m), Box::new(cr))
            }
            Op::Disconnect(_, _) => {
                if matches!(out_mask, UseMask::None) {
                    UseMask::None
                } else {
                    UseMask::All
                }
            }
        };
        self.memo.insert(key, res.clone());
        res
    }
}

fn compute_useful_mask_unified(
    ir: &DagIr,
    body: NodeId,
    env: Option<&Arc<PVal>>,
    out_mask: &UseMask,
    ctx: &mut UsefulMaskCtx<'_>,
) -> UseMask {
    ctx.compute(ir, body, env, out_mask, 0)
}

/// Phase A: Zero-duplication global partial-constant propagation.
fn run_phase_a(
    ir: &mut DagIr,
    root: NodeId,
    mode: ConstFoldMode,
    jets: &mut JetEvalCache,
) -> (NodeId, usize) {
    let order = ir.post_order(root);
    let mut env_in: HashMap<NodeId, Arc<PVal>> = HashMap::new();
    let root_env = if ir.get(root).src.is_unit() {
        PVal::unit()
    } else {
        PVal::unknown()
    };
    env_in.insert(root, root_env);

    // 1. Propagate intrinsic constant outputs bottom-up first (input-independent constants).
    let mut out_val: HashMap<NodeId, Arc<PVal>> = HashMap::new();
    for &id in &order {
        let info = ir.get(id);
        let ov = match &info.op {
            Op::Unit => PVal::unit(),
            Op::Word(w) => PVal::from_word(w),
            Op::Pair(l, r) => {
                let lv = out_val.get(l).cloned().unwrap_or_else(PVal::unknown);
                let rv = out_val.get(r).cloned().unwrap_or_else(PVal::unknown);
                PVal::pair(lv, rv)
            }
            Op::InjL(c) => {
                let cv = out_val.get(c).cloned().unwrap_or_else(PVal::unknown);
                PVal::injl(cv)
            }
            Op::InjR(c) => {
                let cv = out_val.get(c).cloned().unwrap_or_else(PVal::unknown);
                PVal::injr(cv)
            }
            Op::Take(c) | Op::Drop(c) => out_val.get(c).cloned().unwrap_or_else(PVal::unknown),
            Op::Comp(l, r) => {
                let lv = out_val.get(l).cloned().unwrap_or_else(PVal::unknown);
                let rv = out_val.get(r).cloned().unwrap_or_else(PVal::unknown);
                if rv.has_any_const() {
                    rv
                } else if matches!(ir.get(*r).op, Op::Jet(_)) && ir.get(*r).effects.is_pure_total() && lv.has_any_const() {
                    if let Op::Jet(j) = ir.get(*r).op {
                        jets.eval_jet(j, &lv)
                    } else {
                        PVal::unknown()
                    }
                } else {
                    PVal::unknown()
                }
            }
            Op::Jet(j) if info.src.is_unit() && info.effects.is_pure_total() => {
                jets.eval_jet(*j, &PVal::unit())
            }
            _ => PVal::unknown(),
        };
        out_val.insert(id, ov);
    }

    // 2. Top-down meet-lattice propagation of incoming environments (reverse post-order).
    let mut reachable: HashSet<NodeId> = HashSet::new();
    reachable.insert(root);
    let mut eval_memo: HashMap<(NodeId, Arc<PVal>), Arc<PVal>> = HashMap::new();
    let push_env = |env_in: &mut HashMap<NodeId, Arc<PVal>>,
                        reachable: &mut HashSet<NodeId>,
                        child: NodeId,
                        val: Arc<PVal>| {
        if !reachable.insert(child) {
            let old = env_in.get(&child).cloned().unwrap_or_else(PVal::unknown);
            env_in.insert(child, PVal::meet(&old, &val));
        } else {
            env_in.insert(child, val);
        }
    };

    for &id in order.iter().rev() {
        if !reachable.contains(&id) {
            continue;
        }
        let ein = env_in.get(&id).cloned().unwrap_or_else(PVal::unknown);
        let op = ir.get(id).op.clone();
        match op {
            Op::Take(c) => push_env(&mut env_in, &mut reachable, c, ein.split_prod().0),
            Op::Drop(c) => push_env(&mut env_in, &mut reachable, c, ein.split_prod().1),
            Op::Pair(l, r) => {
                push_env(&mut env_in, &mut reachable, l, ein.clone());
                push_env(&mut env_in, &mut reachable, r, ein);
            }
            Op::InjL(c) | Op::InjR(c) => push_env(&mut env_in, &mut reachable, c, ein),
            Op::Comp(l, r) => {
                push_env(&mut env_in, &mut reachable, l, ein.clone());
                let lv = eval_with_env_shallow(ir, l, &ein, &out_val, jets, &mut eval_memo, 0);
                push_env(&mut env_in, &mut reachable, r, lv);
            }
            Op::Case(l, r) => {
                let (ab, c_val) = ein.split_prod();
                match ab.as_sum_branch() {
                    Some((false, av)) => {
                        push_env(&mut env_in, &mut reachable, l, PVal::pair(av, c_val));
                    }
                    Some((true, bv)) => {
                        push_env(&mut env_in, &mut reachable, r, PVal::pair(bv, c_val));
                    }
                    None => {
                        push_env(&mut env_in, &mut reachable, l, PVal::pair(PVal::unknown(), c_val.clone()));
                        push_env(&mut env_in, &mut reachable, r, PVal::pair(PVal::unknown(), c_val));
                    }
                }
            }
            Op::AssertL(l, _) => {
                let (ab, c_val) = ein.split_prod();
                let av = match ab.as_sum_branch() {
                    Some((false, v)) => v,
                    _ => PVal::unknown(),
                };
                push_env(&mut env_in, &mut reachable, l, PVal::pair(av, c_val));
            }
            Op::AssertR(_, r) => {
                let (ab, c_val) = ein.split_prod();
                let bv = match ab.as_sum_branch() {
                    Some((true, v)) => v,
                    _ => PVal::unknown(),
                };
                push_env(&mut env_in, &mut reachable, r, PVal::pair(bv, c_val));
            }
            Op::Disconnect(l, r) => {
                push_env(&mut env_in, &mut reachable, l, PVal::unknown());
                push_env(&mut env_in, &mut reachable, r, PVal::unknown());
            }
            _ => {}
        }
    }

    // 3. Rewrite DAG 1-to-1 bottom-up using `(env_in, out_val)` with zero duplication.
    let mut memo: HashMap<NodeId, NodeId> = HashMap::new();
    let mut val_memo: HashMap<NodeId, Arc<PVal>> = HashMap::new();
    let mut changes = 0usize;

    for &id in &order {
        let info = ir.get(id).clone();
        let ein = env_in.get(&id).cloned().unwrap_or_else(PVal::unknown);
        let is_root = id == root;
        let orig_cost = cost_of(ir, id);
        let is_sel_op = matches!(info.op, Op::Iden | Op::Take(_) | Op::Drop(_));

        let (mut rebuilt, ov): (NodeId, Arc<PVal>) = match info.op {
            Op::Iden => (id, ein.clone()),
            Op::Unit => (id, PVal::unit()),
            Op::Word(w) => (id, PVal::from_word(&w)),
            Op::Pair(l, r) => {
                let l2 = *memo.get(&l).unwrap_or(&l);
                let r2 = *memo.get(&r).unwrap_or(&r);
                let lv = val_memo.get(&l).cloned().unwrap_or_else(PVal::unknown);
                let rv = val_memo.get(&r).cloned().unwrap_or_else(PVal::unknown);
                let node = ir.pair(l2, r2);
                (node, PVal::pair(lv, rv))
            }
            Op::InjL(c) => {
                let c2 = *memo.get(&c).unwrap_or(&c);
                let (_, rt) = info.tgt.as_sum().unwrap();
                let cv = val_memo.get(&c).cloned().unwrap_or_else(PVal::unknown);
                let node = ir.injl(c2, rt.clone());
                (node, PVal::injl(cv))
            }
            Op::InjR(c) => {
                let c2 = *memo.get(&c).unwrap_or(&c);
                let (lt, _) = info.tgt.as_sum().unwrap();
                let cv = val_memo.get(&c).cloned().unwrap_or_else(PVal::unknown);
                let node = ir.injr(lt.clone(), c2);
                (node, PVal::injr(cv))
            }
            Op::Take(c) => {
                let c2 = *memo.get(&c).unwrap_or(&c);
                let (_, rt) = info.src.as_product().unwrap();
                let cv = eval_with_env_shallow(ir, c, &ein.split_prod().0, &out_val, jets, &mut eval_memo, 0);
                (ir.take(c2, rt.clone()), cv)
            }
            Op::Drop(c) => {
                let c2 = *memo.get(&c).unwrap_or(&c);
                let (lt, _) = info.src.as_product().unwrap();
                let cv = eval_with_env_shallow(ir, c, &ein.split_prod().1, &out_val, jets, &mut eval_memo, 0);
                (ir.drop_(lt.clone(), c2), cv)
            }
            Op::Comp(l, r) => {
                let l2 = *memo.get(&l).unwrap_or(&l);
                let r2 = *memo.get(&r).unwrap_or(&r);
                let lv = val_memo.get(&l).cloned().unwrap_or_else(PVal::unknown);
                let rv = val_memo.get(&r).cloned().unwrap_or_else(PVal::unknown);
                let orig = ir.comp(l2, r2);

                // Static Case / Assert elimination from known `lv` tag!
                let (tag, _ctx_v) = lv.split_prod();
                let static_elim: Option<NodeId> = match ir.get(r2).op.clone() {
                    Op::Case(cl, cr) => match tag.as_sum_branch() {
                        Some((false, _)) => Some(strip_sum_tag_comp(ir, l2, false, cl)),
                        Some((true, _)) => Some(strip_sum_tag_comp(ir, l2, true, cr)),
                        None => None,
                    },
                    Op::AssertL(cl, _) => match tag.as_sum_branch() {
                        Some((false, _)) => Some(strip_sum_tag_comp(ir, l2, false, cl)),
                        _ => None,
                    },
                    Op::AssertR(_, cr) => match tag.as_sum_branch() {
                        Some((true, _)) => Some(strip_sum_tag_comp(ir, l2, true, cr)),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(elim) = static_elim {
                    if ty_eq(&ir.get(elim).src, &ir.get(orig).src)
                        && ty_eq(&ir.get(elim).tgt, &ir.get(orig).tgt)
                        && cost_of(ir, elim) < cost_of(ir, orig)
                    {
                        changes += 1;
                        (elim, rv)
                    } else {
                        (orig, rv)
                    }
                } else if let Op::Jet(j) = ir.get(r2).op {
                    if ir.get(r2).effects.is_pure_total() && lv.has_any_const() {
                        let res_v = jets.eval_jet(j, &lv);
                        if !(is_root && mode == ConstFoldMode::SubExpr)
                            && ir.get(l2).effects.is_droppable()
                            && res_v.is_fully_known()
                        {
                            let l2_src = ir.get(l2).src.clone();
                            let r2_tgt = ir.get(r2).tgt.clone();
                            if let Some(c) = emit_pval(ir, l2_src, &r2_tgt, &res_v) {
                                if cost_of(ir, c) < cost_of(ir, orig) {
                                    changes += 1;
                                    (c, res_v)
                                } else {
                                    (orig, res_v)
                                }
                            } else {
                                (orig, res_v)
                            }
                        } else {
                            (orig, res_v)
                        }
                    } else {
                        (orig, rv)
                    }
                } else {
                    (orig, rv)
                }
            }
            Op::Case(l, r) => {
                let l2 = *memo.get(&l).unwrap_or(&l);
                let r2 = *memo.get(&r).unwrap_or(&r);
                let lv = val_memo.get(&l).cloned().unwrap_or_else(PVal::unknown);
                let rv = val_memo.get(&r).cloned().unwrap_or_else(PVal::unknown);
                let node = ir.case(l2, r2);
                let ov = if reachable.contains(&l) && !reachable.contains(&r) {
                    lv
                } else if reachable.contains(&r) && !reachable.contains(&l) {
                    rv
                } else {
                    PVal::meet(&lv, &rv)
                };
                (node, ov)
            }
            Op::AssertL(l, cmr) => {
                let l2 = *memo.get(&l).unwrap_or(&l);
                let (ab, _) = info.src.as_product().unwrap();
                let (_, b) = ab.as_sum().unwrap();
                let lv = val_memo.get(&l).cloned().unwrap_or_else(PVal::unknown);
                (ir.assertl(l2, b.clone(), cmr), lv)
            }
            Op::AssertR(cmr, r) => {
                let r2 = *memo.get(&r).unwrap_or(&r);
                let (ab, _) = info.src.as_product().unwrap();
                let (a, _) = ab.as_sum().unwrap();
                let rv = val_memo.get(&r).cloned().unwrap_or_else(PVal::unknown);
                (ir.assertr(a.clone(), cmr, r2), rv)
            }
            Op::Disconnect(l, r) => {
                let l2 = *memo.get(&l).unwrap_or(&l);
                let r2 = *memo.get(&r).unwrap_or(&r);
                (ir.disconnect(l2, r2), PVal::unknown())
            }
            Op::Jet(j) => {
                let ov = if info.effects.is_pure_total() && ein.has_any_const() {
                    jets.eval_jet(j, &ein)
                } else {
                    PVal::unknown()
                };
                (id, ov)
            }
            _ => (id, PVal::unknown()),
        };

        // Fold any droppable node whose output is fully known.
        // For selector/Iden nodes reading a narrower constant from a wider input frame,
        // permit a tiny local cost slack (+210 mWU) so breaking the input dependency unlocks
        // const_fold word-coalescing and env_narrow frame compaction.
        if !(is_root && mode == ConstFoldMode::SubExpr)
            && ov.is_fully_known()
            && !matches!(ir.get(rebuilt).op, Op::Unit | Op::Word(_))
            && ir.get(rebuilt).effects.is_droppable()
            && ir.get(rebuilt).tgt.bit_width() <= 256
        {
            let rsrc = ir.get(rebuilt).src.clone();
            let rtgt = ir.get(rebuilt).tgt.clone();
            let is_selector_dep = is_sel_op
                && rsrc.bit_width() > rtgt.bit_width();
            if let Some(c) = emit_pval(ir, rsrc, &rtgt, &ov) {
                let cc = cost_of(ir, c);
                if cc < cost_of(ir, rebuilt) || (is_selector_dep && cc <= orig_cost.saturating_add(210)) {
                    changes += 1;
                    rebuilt = c;
                }
            }
        }

        memo.insert(id, rebuilt);
        val_memo.insert(id, ov);
    }

    (*memo.get(&root).unwrap_or(&root), changes)
}

fn eval_with_env_shallow(
    ir: &DagIr,
    id: NodeId,
    ein: &Arc<PVal>,
    out_val: &HashMap<NodeId, Arc<PVal>>,
    jets: &mut JetEvalCache,
    memo: &mut HashMap<(NodeId, Arc<PVal>), Arc<PVal>>,
    depth: usize,
) -> Arc<PVal> {
    if depth > 256 || memo.len() >= 120_000 {
        return out_val.get(&id).cloned().unwrap_or_else(PVal::unknown);
    }
    if let Some(ov) = out_val.get(&id) {
        if ov.is_fully_known() {
            return ov.clone();
        }
    }
    let key = (id, ein.clone());
    if let Some(cached) = memo.get(&key) {
        return cached.clone();
    }
    let res = match &ir.get(id).op {
        Op::Unit => PVal::unit(),
        Op::Word(w) => PVal::from_word(w),
        Op::Iden => ein.clone(),
        Op::Take(c) => eval_with_env_shallow(ir, *c, &ein.split_prod().0, out_val, jets, memo, depth + 1),
        Op::Drop(c) => eval_with_env_shallow(ir, *c, &ein.split_prod().1, out_val, jets, memo, depth + 1),
        Op::Pair(l, r) => PVal::pair(
            eval_with_env_shallow(ir, *l, ein, out_val, jets, memo, depth + 1),
            eval_with_env_shallow(ir, *r, ein, out_val, jets, memo, depth + 1),
        ),
        Op::InjL(c) => {
            let v = eval_with_env_shallow(ir, *c, ein, out_val, jets, memo, depth + 1);
            PVal::injl(v)
        }
        Op::InjR(c) => {
            let v = eval_with_env_shallow(ir, *c, ein, out_val, jets, memo, depth + 1);
            PVal::injr(v)
        }
        Op::Comp(l, r) => {
            let lv = eval_with_env_shallow(ir, *l, ein, out_val, jets, memo, depth + 1);
            eval_with_env_shallow(ir, *r, &lv, out_val, jets, memo, depth + 1)
        }
        Op::Case(l, r) => {
            let (ab, c_val) = ein.split_prod();
            match ab.as_sum_branch() {
                Some((false, av)) => {
                    eval_with_env_shallow(ir, *l, &PVal::pair(av, c_val), out_val, jets, memo, depth + 1)
                }
                Some((true, bv)) => {
                    eval_with_env_shallow(ir, *r, &PVal::pair(bv, c_val), out_val, jets, memo, depth + 1)
                }
                None => {
                    let lv = eval_with_env_shallow(ir, *l, &PVal::pair(PVal::unknown(), c_val.clone()), out_val, jets, memo, depth + 1);
                    let rv = eval_with_env_shallow(ir, *r, &PVal::pair(PVal::unknown(), c_val), out_val, jets, memo, depth + 1);
                    PVal::meet(&lv, &rv)
                }
            }
        }
        Op::AssertL(l, _) => {
            let (ab, c_val) = ein.split_prod();
            let av = match ab.as_sum_branch() {
                Some((false, v)) => v,
                _ => PVal::unknown(),
            };
            eval_with_env_shallow(ir, *l, &PVal::pair(av, c_val), out_val, jets, memo, depth + 1)
        }
        Op::AssertR(_, r) => {
            let (ab, c_val) = ein.split_prod();
            let bv = match ab.as_sum_branch() {
                Some((true, v)) => v,
                _ => PVal::unknown(),
            };
            eval_with_env_shallow(ir, *r, &PVal::pair(bv, c_val), out_val, jets, memo, depth + 1)
        }
        Op::Jet(j) if ir.get(id).effects.is_pure_total() && ein.has_any_const() => {
            jets.eval_jet(*j, ein)
        }
        _ => out_val.get(&id).cloned().unwrap_or_else(PVal::unknown),
    };
    if memo.len() < 120_000 {
        memo.insert(key, res.clone());
    }
    res
}

/// Rewrite `comp l (case arm _)` when `l`'s left product slot is statically known to be `InjL`/`InjR`.
fn strip_sum_tag_comp(ir: &mut DagIr, l: NodeId, is_right: bool, arm: NodeId) -> NodeId {
    if let Op::Pair(tag_expr, ctx_expr) = ir.get(l).op.clone() {
        let te = ir.get(tag_expr).effects;
        if let Op::InjL(x) = ir.get(tag_expr).op.clone() {
            if !is_right {
                let p = ir.pair(x, ctx_expr);
                return ir.comp(p, arm);
            }
        }
        if let Op::InjR(x) = ir.get(tag_expr).op.clone() {
            if is_right {
                let p = ir.pair(x, ctx_expr);
                return ir.comp(p, arm);
            }
        }
        if te.is_droppable() {
            if let Some(w) = ir.is_const_word(tag_expr) {
                if w.n() == 0 {
                    let u = ir.unit(ir.get(tag_expr).src.clone());
                    let p = ir.pair(u, ctx_expr);
                    return ir.comp(p, arm);
                }
            }
        }
        // Keep `tag_expr` as a unit guard if it has effects!
        let (arm_a, _) = ir.get(arm).src.as_product().unwrap();
        let arm_a = arm_a.clone();
        if arm_a.is_unit() && te.is_droppable() {
            let u = ir.unit(ir.get(tag_expr).src.clone());
            let p = ir.pair(u, ctx_expr);
            return ir.comp(p, arm);
        }
    }
    // Safe fallback: leave original intact via identity check (caller compares cost!).
    let mid = ir.get(l).tgt.clone();
    let (ab, c_ty) = mid.as_product().unwrap();
    let (_, _) = ab.as_sum().unwrap();
    let dummy_cmr = simplicity::Cmr::unit();
    let assert_node = if is_right {
        ir.assertr(ab.as_sum().unwrap().0.clone(), dummy_cmr, arm)
    } else {
        ir.assertl(arm, ab.as_sum().unwrap().1.clone(), dummy_cmr)
    };
    let _ = c_ty;
    ir.comp(l, assert_node)
}

fn strip_sum_comp_arg(
    ir: &mut DagIr,
    l2: NodeId,
    is_right: bool,
    arm: NodeId,
    info_src: &Arc<FinalType>,
) -> Option<NodeId> {
    if let Op::Pair(tn, cn) = ir.get(l2).op.clone() {
        return match ir.get(tn).op.clone() {
            Op::InjL(x) if !is_right => Some(ir.pair(x, cn)),
            Op::InjR(x) if is_right => Some(ir.pair(x, cn)),
            _ if ir.get(tn).effects.is_droppable()
                && ir.get(arm).src.as_product().is_some_and(|(a, _)| a.is_unit()) =>
            {
                let u = ir.unit(info_src.clone());
                Some(ir.pair(u, cn))
            }
            _ => None,
        };
    }
    if let Op::Comp(a, b) = ir.get(l2).op {
        if let Op::Pair(tn, cn) = ir.get(b).op.clone() {
            match ir.get(tn).op.clone() {
                Op::InjL(x) if !is_right => {
                    let pb = ir.pair(x, cn);
                    return Some(inline_comp(ir, a, pb));
                }
                Op::InjR(x) if is_right => {
                    let pb = ir.pair(x, cn);
                    return Some(inline_comp(ir, a, pb));
                }
                _ => {}
            }
        }
    }
    if ir.get(arm).src.as_product().is_some_and(|(a, _)| a.is_unit()) {
        let (ab_ty, c_ty) = ir.get(l2).tgt.as_product()?;
        let ab_ty = ab_ty.clone();
        let c_ty = c_ty.clone();
        let id_c = ir.iden(c_ty);
        let dr = ir.drop_(ab_ty, id_c);
        let ctx_node = inline_comp(ir, l2, dr);
        let u = ir.unit(info_src.clone());
        return Some(ir.pair(u, ctx_node));
    }
    None
}

type SpecMemo = HashMap<(NodeId, Arc<PVal>, UseMask), (NodeId, Arc<PVal>)>;
type RawSpecResult = (
    NodeId,
    usize,
    usize,
    Option<HashSet<NodeId>>,
    Option<HashMap<NodeId, Option<NodeId>>>,
);

/// Phase B: Smart value-sensitive specialization with `filter_useful_consts`.
struct SpecCtx<'a> {
    jets: &'a mut JetEvalCache,
    mask_memo: HashMap<(NodeId, Option<Arc<PVal>>, UseMask), UseMask>,
    eval_memo: HashMap<(NodeId, Arc<PVal>), Arc<PVal>>,
    spec_memo: SpecMemo,
    steps: usize,
    max_steps: usize,
    new_nodes: usize,
    max_new_nodes: usize,
    mode: ConstFoldMode,
    base_nodes: Option<HashSet<NodeId>>,
    orig_map: Option<HashMap<NodeId, Option<NodeId>>>,
}

/// If `node` is an input-independent constant (`Unit`, `Word`, `Comp(Unit, Word)`,
/// or `InjL`/`InjR` of `Unit`), return it retargeted to `new_src`.
fn retarget_const(ir: &mut DagIr, node: NodeId, new_src: Arc<FinalType>) -> Option<NodeId> {
    match ir.get(node).op.clone() {
        Op::Unit => Some(ir.unit(new_src)),
        Op::Word(w) => Some(ir.const_word(new_src, w)),
        Op::InjL(c) if matches!(ir.get(c).op, Op::Unit) => {
            let (_, rt) = ir.get(node).tgt.as_sum()?;
            let rt = rt.clone();
            let u = ir.unit(new_src);
            Some(ir.injl(u, rt))
        }
        Op::InjR(c) if matches!(ir.get(c).op, Op::Unit) => {
            let (lt, _) = ir.get(node).tgt.as_sum()?;
            let lt = lt.clone();
            let u = ir.unit(new_src);
            Some(ir.injr(lt, u))
        }
        Op::Comp(u, w) if matches!(ir.get(u).op, Op::Unit) => {
            if let Op::Word(wv) = ir.get(w).op.clone() {
                Some(ir.const_word(new_src, wv))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn inline_comp(ir: &mut DagIr, l: NodeId, r: NodeId) -> NodeId {
    if matches!(ir.get(l).op, Op::Iden) {
        return r;
    }
    if matches!(ir.get(r).op, Op::Iden) {
        return l;
    }
    if matches!(ir.get(r).op, Op::Unit) && ir.get(l).effects.is_droppable() {
        return ir.unit(ir.get(l).src.clone());
    }
    // Canonical sum-hoisting during specialization so `for_while`'s `InjR` floats up immediately!
    if let Op::InjL(b) = ir.get(r).op {
        let (_, rt) = ir.get(r).tgt.as_sum().unwrap();
        let rt = rt.clone();
        let inner = inline_comp(ir, l, b);
        return ir.injl(inner, rt);
    }
    if let Op::InjR(b) = ir.get(r).op {
        let (lt, _) = ir.get(r).tgt.as_sum().unwrap();
        let lt = lt.clone();
        let inner = inline_comp(ir, l, b);
        return ir.injr(lt, inner);
    }
    // Reassociate `Comp(Comp(a, Pair(_, _)), Take/Drop)` so projections cancel on the fly!
    if let Op::Comp(a, b) = ir.get(l).op {
        if matches!(ir.get(b).op, Op::Pair(_, _))
            && matches!(ir.get(r).op, Op::Take(_) | Op::Drop(_))
        {
            let bc = inline_comp(ir, b, r);
            if bc != ir.comp(b, r) {
                return inline_comp(ir, a, bc);
            }
        }
    }
    // Hoist `Take`/`Drop` outward when `r` is pure wiring or `l`'s inner is `Iden`
    if let Op::Take(a) = ir.get(l).op {
        if matches!(ir.get(a).op, Op::Iden) || ir.is_pure_wiring(r) {
            let (_, rt) = ir.get(l).src.as_product().unwrap();
            let rt = rt.clone();
            let orig_n = ir.comp(l, r);
            let orig_c = cost_of(ir, orig_n);
            let inner = inline_comp(ir, a, r);
            let cand = ir.take(inner, rt);
            if matches!(ir.get(a).op, Op::Iden) || cost_of(ir, cand) <= orig_c {
                return cand;
            }
        }
    }
    if let Op::Drop(a) = ir.get(l).op {
        if matches!(ir.get(a).op, Op::Iden) || ir.is_pure_wiring(r) {
            let (lt, _) = ir.get(l).src.as_product().unwrap();
            let lt = lt.clone();
            let orig_n = ir.comp(l, r);
            let orig_c = cost_of(ir, orig_n);
            let inner = inline_comp(ir, a, r);
            let cand = ir.drop_(lt, inner);
            if matches!(ir.get(a).op, Op::Iden) || cost_of(ir, cand) <= orig_c {
                return cand;
            }
        }
    }
    if let Op::Pair(f, g) = ir.get(l).op {
        let l_src = ir.get(l).src.clone();
        match ir.get(r).op.clone() {
            Op::Take(h) if ir.get(g).effects.is_droppable() => {
                return inline_comp(ir, f, h);
            }
            Op::Drop(h) if ir.get(f).effects.is_droppable() => {
                return inline_comp(ir, g, h);
            }
            Op::Pair(rl, rr) => match (ir.get(rl).op.clone(), ir.get(rr).op.clone()) {
                (Op::Take(h), Op::Drop(k)) => {
                    let fh = inline_comp(ir, f, h);
                    let gk = inline_comp(ir, g, k);
                    return ir.pair(fh, gk);
                }
                (Op::Drop(k), Op::Take(h))
                    if !ir.get(f).effects.has_witness && !ir.get(g).effects.has_witness =>
                {
                    let gk = inline_comp(ir, g, k);
                    let fh = inline_comp(ir, f, h);
                    return ir.pair(gk, fh);
                }
                (Op::Drop(h), Op::Drop(k)) if ir.get(f).effects.is_droppable() => {
                    let hk = ir.pair(h, k);
                    return inline_comp(ir, g, hk);
                }
                (Op::Take(h), Op::Take(k)) if ir.get(g).effects.is_droppable() => {
                    let hk = ir.pair(h, k);
                    return inline_comp(ir, f, hk);
                }
                (_, Op::Drop(k)) if ir.get(f).effects.is_droppable() => {
                    if let Some(rc) = retarget_const(ir, rl, l_src) {
                        let gk = inline_comp(ir, g, k);
                        return ir.pair(rc, gk);
                    }
                }
                (Op::Take(h), _) if ir.get(g).effects.is_droppable() => {
                    if let Some(rc) = retarget_const(ir, rr, l_src) {
                        let fh = inline_comp(ir, f, h);
                        return ir.pair(fh, rc);
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
    if ir.get(l).effects.is_droppable() {
        if let Op::Pair(rl, rr) = ir.get(r).op.clone() {
            let l_src = ir.get(l).src.clone();
            let orig_n = ir.comp(l, r);
            let orig_c = cost_of(ir, orig_n);
            if let Some(rc) = retarget_const(ir, rl, l_src.clone()) {
                let sub = inline_comp(ir, l, rr);
                let cand = ir.pair(rc, sub);
                if cost_of(ir, cand) <= orig_c {
                    return cand;
                }
            }
            if let Some(rc) = retarget_const(ir, rr, l_src) {
                let sub = inline_comp(ir, l, rl);
                let cand = ir.pair(sub, rc);
                if cost_of(ir, cand) <= orig_c {
                    return cand;
                }
            }
        }
    }
    ir.comp(l, r)
}

fn worth_splitting_arm(ir: &DagIr, orig: NodeId, spec: NodeId) -> bool {
    if spec == orig {
        return false;
    }
    let co = cost_of(ir, orig);
    let cs = cost_of(ir, spec);
    cs < co && (co - cs >= 300 || (cs as u64) * 100 < (co as u64) * 90)
}

#[inline]
fn is_bit_ty(ty: &FinalType) -> bool {
    ty.as_sum().is_some_and(|(a, b)| a.is_unit() && b.is_unit())
}

#[inline]
fn is_u2_ty(ty: &FinalType) -> bool {
    ty.as_product().is_some_and(|(a, b)| is_bit_ty(a) && is_bit_ty(b))
}

/// Extract a pure selector path reading a single `u1`/bit from input `X`, plus whether
/// it is inverted by `complement_1`.
fn extract_pure_bit_sel_path(ir: &DagIr, mut node: NodeId) -> Option<(Vec<bool>, bool)> {
    let mut flipped = false;
    let mut path = Vec::new();
    for _ in 0..32 {
        match ir.get(node).op.clone() {
            Op::Iden => {
                return if is_bit_ty(&ir.get(node).tgt) {
                    Some((path, flipped))
                } else {
                    None
                };
            }
            Op::Take(c) => {
                path.push(false);
                node = c;
            }
            Op::Drop(c) => {
                path.push(true);
                node = c;
            }
            Op::Comp(l, r) => {
                if let Op::Jet(j) = ir.get(r).op {
                    let jn = j.to_string();
                    let short = jn.rsplit("::").next().unwrap_or(&jn);
                    if short == "complement_1" {
                        flipped = !flipped;
                        node = l;
                        continue;
                    }
                }
                return None;
            }
            _ => return None,
        }
    }
    None
}

/// Extract a pure selector path reading a word of any width (e.g. `u2`, `u8`) from input `X`.
fn extract_pure_sel_path(ir: &DagIr, mut node: NodeId) -> Option<(Vec<bool>, usize)> {
    let mut path = Vec::new();
    for _ in 0..32 {
        match ir.get(node).op.clone() {
            Op::Iden => {
                let tgt = &ir.get(node).tgt;
                let w = tgt.bit_width();
                return if w == 2 && !is_u2_ty(tgt) {
                    None
                } else {
                    Some((path, w))
                };
            }
            Op::Take(c) => {
                path.push(false);
                node = c;
            }
            Op::Drop(c) => {
                path.push(true);
                node = c;
            }
            Op::Pair(l, r) => {
                if let (Some(w), true) = (ir.is_const_word(l), ir.get(l).effects.is_droppable()) {
                    if w.iter().all(|b| !b) {
                        node = r;
                        continue;
                    }
                }
                return None;
            }
            Op::Comp(l, r) => {
                if let Op::Jet(j) = ir.get(r).op {
                    let jn = j.to_string();
                    let short = jn.rsplit("::").next().unwrap_or(&jn);
                    if short.starts_with("left_pad_low_") {
                        node = l;
                        continue;
                    }
                }
                return None;
            }
            _ => return None,
        }
    }
    None
}

fn word_to_u8(pv: &PVal) -> Option<u8> {
    let w = pv.to_word()?;
    if w.iter().count() > 8 {
        return None;
    }
    let mut v = 0u8;
    for b in w.iter() {
        v = (v << 1) | (b as u8);
    }
    Some(v)
}

/// Extract `(env_if_false, env_if_true)` when `cond` is a pure bit selector, `complement_1`,
/// or a `u2` equality check (`eq_8`/`eq_2`/`is_zero_8`/`is_one_8` on a `u2` selector).
fn extract_pure_cond_refine(
    ir: &DagIr,
    cond: NodeId,
    env: &Arc<PVal>,
    jets: &mut JetEvalCache,
) -> Option<(Arc<PVal>, Arc<PVal>)> {
    if let Some((path, flipped)) = extract_pure_bit_sel_path(ir, cond) {
        let e_f = PVal::refine_bit(env, &path, flipped);
        let e_t = PVal::refine_bit(env, &path, !flipped);
        return Some((e_f, e_t));
    }
    let mut eval_memo = HashMap::new();
    let empty_ov = HashMap::new();
    if let Op::Comp(l, r) = ir.get(cond).op {
        if let Op::Jet(j) = ir.get(r).op {
            let jn = j.to_string();
            let short = jn.rsplit("::").next().unwrap_or(&jn);
            if short == "is_zero_8" {
                if let Some((path, 2)) = extract_pure_sel_path(ir, l) {
                    return Some((PVal::exclude_u2(env, &path, 0), PVal::restrict_u2(env, &path, 0)));
                }
            }
            if short == "is_one_8" {
                if let Some((path, 2)) = extract_pure_sel_path(ir, l) {
                    return Some((PVal::exclude_u2(env, &path, 1), PVal::restrict_u2(env, &path, 1)));
                }
            }
            if short == "eq_8" || short == "eq_2" {
                if let Op::Pair(a, b) = ir.get(l).op {
                    let av = eval_with_env_shallow(ir, a, env, &empty_ov, jets, &mut eval_memo, 0);
                    let bv = eval_with_env_shallow(ir, b, env, &empty_ov, jets, &mut eval_memo, 0);
                    if let (Some(c), Some((path, 2))) = (word_to_u8(&av), extract_pure_sel_path(ir, b)) {
                        if c < 4 {
                            return Some((PVal::exclude_u2(env, &path, c), PVal::restrict_u2(env, &path, c)));
                        }
                    }
                    if let (Some(c), Some((path, 2))) = (word_to_u8(&bv), extract_pure_sel_path(ir, a)) {
                        if c < 4 {
                            return Some((PVal::exclude_u2(env, &path, c), PVal::restrict_u2(env, &path, c)));
                        }
                    }
                }
            }
        }
        // Direct 2-bit Case dispatch emitted by `jet_opt::emit_eq_u2_const`:
        // `Comp(base_u2, Case(Case(c0, c1), Case(c2, c3)))` (or `Comp(Pair(sel, base_u2), Case(..))`)!
        if let Op::Case(cl, cr) = ir.get(r).op {
            if let Op::Pair(tn, cn) = ir.get(l).op {
                if let Some((e_f, e_t)) = extract_pure_cond_refine(ir, tn, env, jets) {
                    let c_l = eval_with_env_shallow(ir, cn, &e_f, &empty_ov, jets, &mut eval_memo, 0);
                    let c_r = eval_with_env_shallow(ir, cn, &e_t, &empty_ov, jets, &mut eval_memo, 0);
                    let (ll, lt) = refine_env_on_sum_opt(ir, cl, &PVal::pair(PVal::unit(), c_l), jets, 0);
                    let (rl, rt) = refine_env_on_sum_opt(ir, cr, &PVal::pair(PVal::unit(), c_r), jets, 0);
                    let mut pull_c = |o: Option<Arc<PVal>>, base: &Arc<PVal>, em: &mut HashMap<(NodeId, Arc<PVal>), Arc<PVal>>| {
                        o.map(|x| pull_back_pval(ir, cn, base, &x.split_prod().1, jets, em, 0))
                    };
                    let ef_all = opt_meet(
                        pull_c(ll, &e_f, &mut eval_memo),
                        pull_c(rl, &e_t, &mut eval_memo),
                    )?;
                    let et_all = opt_meet(
                        pull_c(lt, &e_f, &mut eval_memo),
                        pull_c(rt, &e_t, &mut eval_memo),
                    )?;
                    return Some((ef_all, et_all));
                }
            }
        }
    }
    None
}

fn opt_meet(a: Option<Arc<PVal>>, b: Option<Arc<PVal>>) -> Option<Arc<PVal>> {
    match (a, b) {
        (Some(x), Some(y)) => Some(PVal::meet(&x, &y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

/// Propagate `InjL` / `InjR` postconditions back onto incoming `env` (used for `for_while`
/// `u2` counter exhaustion: when `f` exits `InjL` on `n == c`, `InjR` refines `n` to exclude `c`!).
fn refine_env_on_sum(
    ir: &DagIr,
    f: NodeId,
    env: &Arc<PVal>,
    jets: &mut JetEvalCache,
    depth: usize,
) -> (Arc<PVal>, Arc<PVal>) {
    let (ol, or) = refine_env_on_sum_opt(ir, f, env, jets, depth);
    (ol.unwrap_or_else(|| env.clone()), or.unwrap_or_else(|| env.clone()))
}

/// Pull tightened `Domain2`/bit constraints in `refined_out` back through pure
/// `Iden`/`Take`/`Drop`/`Pair`/`Comp` wiring `w` onto `env`.
fn pull_back_pval(
    ir: &DagIr,
    w: NodeId,
    env: &Arc<PVal>,
    refined_out: &Arc<PVal>,
    jets: &mut JetEvalCache,
    eval_memo: &mut HashMap<(NodeId, Arc<PVal>), Arc<PVal>>,
    depth: usize,
) -> Arc<PVal> {
    if depth > 16 || !refined_out.has_any_const() {
        return env.clone();
    }
    match ir.get(w).op.clone() {
        Op::Iden => PVal::intersect(env, refined_out),
        Op::Take(c) => {
            let (le, re) = env.split_prod();
            let nl = pull_back_pval(ir, c, &le, refined_out, jets, eval_memo, depth + 1);
            PVal::pair(nl, re)
        }
        Op::Drop(c) => {
            let (le, re) = env.split_prod();
            let nr = pull_back_pval(ir, c, &re, refined_out, jets, eval_memo, depth + 1);
            PVal::pair(le, nr)
        }
        Op::Pair(l, r) => {
            let (rl, rr) = refined_out.split_prod();
            let e1 = pull_back_pval(ir, l, env, &rl, jets, eval_memo, depth + 1);
            pull_back_pval(ir, r, &e1, &rr, jets, eval_memo, depth + 1)
        }
        Op::Comp(l, r) => {
            let empty_ov = HashMap::new();
            let lv = eval_with_env_shallow(ir, l, env, &empty_ov, jets, eval_memo, 0);
            let r_in = pull_back_pval(ir, r, &lv, refined_out, jets, eval_memo, depth + 1);
            if r_in == lv {
                env.clone()
            } else {
                pull_back_pval(ir, l, env, &r_in, jets, eval_memo, depth + 1)
            }
        }
        _ => env.clone(),
    }
}

/// Single-environment type-exact backward refinement for `InjL` / `InjR` postconditions.
/// Invariant: every returned `Some(pv)` has the exact input type of `f`.
fn refine_env_on_sum_opt(
    ir: &DagIr,
    f: NodeId,
    env: &Arc<PVal>,
    jets: &mut JetEvalCache,
    depth: usize,
) -> (Option<Arc<PVal>>, Option<Arc<PVal>>) {
    if depth > 12 {
        return (Some(env.clone()), Some(env.clone()));
    }
    match ir.get(f).op.clone() {
        Op::InjL(_) => (Some(env.clone()), None),
        Op::InjR(_) => (None, Some(env.clone())),
        Op::Word(w) if w.n() == 0 => {
            if w.iter().next().unwrap_or(false) {
                (None, Some(env.clone()))
            } else {
                (Some(env.clone()), None)
            }
        }
        Op::Take(c) => {
            let (le, re) = env.split_prod();
            let (cl, cr) = refine_env_on_sum_opt(ir, c, &le, jets, depth + 1);
            (
                cl.map(|x| PVal::pair(x, re.clone())),
                cr.map(|x| PVal::pair(x, re)),
            )
        }
        Op::Drop(c) => {
            let (le, re) = env.split_prod();
            let (cl, cr) = refine_env_on_sum_opt(ir, c, &re, jets, depth + 1);
            (
                cl.map(|x| PVal::pair(le.clone(), x)),
                cr.map(|x| PVal::pair(le, x)),
            )
        }
        Op::Comp(l, r) => {
            let mut eval_memo = HashMap::new();
            let empty_ov = HashMap::new();
            let lv = eval_with_env_shallow(ir, l, env, &empty_ov, jets, &mut eval_memo, 0);
            if let Op::Case(cl, cr) = ir.get(r).op {
                if let Some((is_right, av)) = lv.split_prod().0.as_sum_branch() {
                    let arm = if is_right { cr } else { cl };
                    let (al, ar) = refine_env_on_sum_opt(
                        ir,
                        arm,
                        &PVal::pair(av, lv.split_prod().1),
                        jets,
                        depth + 1,
                    );
                    let mut map_arm = |ao: Option<Arc<PVal>>| {
                        ao.map(|x| {
                            let (ra, rc) = x.split_prod();
                            let r_in = PVal::pair(
                                if is_right { PVal::injr(ra) } else { PVal::injl(ra) },
                                rc,
                            );
                            if r_in == lv {
                                env.clone()
                            } else {
                                pull_back_pval(ir, l, env, &r_in, jets, &mut eval_memo, 0)
                            }
                        })
                    };
                    return (map_arm(al), map_arm(ar));
                }
                if let Op::Pair(tn, cn) = ir.get(l).op {
                    // Subcase 1: bool condition with exact branch refinement on `env`
                    if is_bit_ty(&ir.get(tn).tgt) {
                        if let Some((e_f, e_t)) = extract_pure_cond_refine(ir, tn, env, jets) {
                            let c_l = eval_with_env_shallow(ir, cn, &e_f, &empty_ov, jets, &mut eval_memo, 0);
                            let c_r = eval_with_env_shallow(ir, cn, &e_t, &empty_ov, jets, &mut eval_memo, 0);
                            let (ll, lr) = refine_env_on_sum_opt(ir, cl, &PVal::pair(PVal::unit(), c_l), jets, depth + 1);
                            let (rl, rr) = refine_env_on_sum_opt(ir, cr, &PVal::pair(PVal::unit(), c_r), jets, depth + 1);
                            let mut pull_c = |o: Option<Arc<PVal>>, base: &Arc<PVal>| {
                                o.map(|x| pull_back_pval(ir, cn, base, &x.split_prod().1, jets, &mut eval_memo, 0))
                            };
                            let l_out = opt_meet(pull_c(ll, &e_f), pull_c(rl, &e_t));
                            let r_out = opt_meet(pull_c(lr, &e_f), pull_c(rr, &e_t));
                            return (l_out, r_out);
                        }
                    } else if ir.get(tn).tgt.as_sum().is_some() {
                        // Subcase 2: nested `for_while_0(for_while_0(adapt_f f))` (non-bool sum)
                        let (el_opt, er_opt) = refine_env_on_sum_opt(ir, tn, env, jets, depth + 1);
                        let (ll, lr) = if let Some(el) = el_opt {
                            let c_l = eval_with_env_shallow(ir, cn, &el, &empty_ov, jets, &mut eval_memo, 0);
                            let (a, b) = refine_env_on_sum_opt(ir, cl, &PVal::pair(PVal::unknown(), c_l), jets, depth + 1);
                            (
                                a.map(|x| pull_back_pval(ir, cn, &el, &x.split_prod().1, jets, &mut eval_memo, 0)),
                                b.map(|x| pull_back_pval(ir, cn, &el, &x.split_prod().1, jets, &mut eval_memo, 0)),
                            )
                        } else {
                            (None, None)
                        };
                        let (rl, rr) = if let Some(er) = er_opt {
                            let c_r = eval_with_env_shallow(ir, cn, &er, &empty_ov, jets, &mut eval_memo, 0);
                            let (a, b) = refine_env_on_sum_opt(ir, cr, &PVal::pair(PVal::unknown(), c_r), jets, depth + 1);
                            (
                                a.map(|x| pull_back_pval(ir, cn, &er, &x.split_prod().1, jets, &mut eval_memo, 0)),
                                b.map(|x| pull_back_pval(ir, cn, &er, &x.split_prod().1, jets, &mut eval_memo, 0)),
                            )
                        } else {
                            (None, None)
                        };
                        return (opt_meet(ll, rl), opt_meet(lr, rr));
                    }
                }
            }
            // Pull tightened `Domain2`/bit constraints back through `l` onto `env`.
            let (rl_opt, rr_opt) = refine_env_on_sum_opt(ir, r, &lv, jets, depth + 1);
            let mut map_back = |ro: Option<Arc<PVal>>, em: &mut HashMap<(NodeId, Arc<PVal>), Arc<PVal>>| {
                ro.map(|r_ref| {
                    if r_ref == lv {
                        env.clone()
                    } else {
                        pull_back_pval(ir, l, env, &r_ref, jets, em, 0)
                    }
                })
            };
            (map_back(rl_opt, &mut eval_memo), map_back(rr_opt, &mut eval_memo))
        }
        Op::Case(cl, cr) => {
            let (ab, c_val) = env.split_prod();
            match ab.as_sum_branch() {
                Some((false, av)) => {
                    let (ll, lr) = refine_env_on_sum_opt(ir, cl, &PVal::pair(av, c_val), jets, depth + 1);
                    let wrap = |o: Option<Arc<PVal>>| {
                        o.map(|x| {
                            let (a, c) = x.split_prod();
                            PVal::pair(PVal::injl(a), c)
                        })
                    };
                    (wrap(ll), wrap(lr))
                }
                Some((true, bv)) => {
                    let (rl, rr) = refine_env_on_sum_opt(ir, cr, &PVal::pair(bv, c_val), jets, depth + 1);
                    let wrap = |o: Option<Arc<PVal>>| {
                        o.map(|x| {
                            let (b, c) = x.split_prod();
                            PVal::pair(PVal::injr(b), c)
                        })
                    };
                    (wrap(rl), wrap(rr))
                }
                None => {
                    let (ll, lr) = refine_env_on_sum_opt(ir, cl, &PVal::pair(PVal::unknown(), c_val.clone()), jets, depth + 1);
                    let (rl, rr) = refine_env_on_sum_opt(ir, cr, &PVal::pair(PVal::unknown(), c_val), jets, depth + 1);
                    let wrap_l = |o: Option<Arc<PVal>>| {
                        o.map(|x| {
                            let (a, c) = x.split_prod();
                            PVal::pair(PVal::injl(a), c)
                        })
                    };
                    let wrap_r = |o: Option<Arc<PVal>>| {
                        o.map(|x| {
                            let (b, c) = x.split_prod();
                            PVal::pair(PVal::injr(b), c)
                        })
                    };
                    (opt_meet(wrap_l(ll), wrap_r(rl)), opt_meet(wrap_l(lr), wrap_r(rr)))
                }
            }
        }
        _ => (Some(env.clone()), Some(env.clone())),
    }
}

impl<'a> SpecCtx<'a> {
    fn filter_useful(&mut self, ir: &DagIr, body: NodeId, env: &Arc<PVal>, out_mask: &UseMask) -> Arc<PVal> {
        if !env.has_any_const() {
            return PVal::unknown();
        }
        if self.eval_memo.len() >= 90_000 {
            self.eval_memo.clear();
        }
        if self.mask_memo.len() >= 85_000 {
            self.mask_memo.retain(|(_, env, _), _| env.is_none());
            if self.mask_memo.len() >= 85_000 {
                self.mask_memo.clear();
            }
        }
        let mut uctx = UsefulMaskCtx {
            jets: self.jets,
            eval_memo: &mut self.eval_memo,
            memo: &mut self.mask_memo,
        };
        let mask = compute_useful_mask_unified(ir, body, Some(env), out_mask, &mut uctx);
        mask.apply(env)
    }

    fn spec(&mut self, ir: &mut DagIr, node: NodeId, env: &Arc<PVal>, out_mask: &UseMask, is_root: bool) -> (NodeId, Arc<PVal>) {
        // Never specialize nodes containing witnesses or `Disconnect` nodes.
        // (`AssertL`/`AssertR` set `has_hidden = true`, but specializing them without dropping them is sound!)
        let info = ir.get(node).clone();
        if info.effects.has_witness || matches!(info.op, Op::Disconnect(_, _)) {
            return (node, PVal::unknown());
        }
        // Fast O(1) leaf handling even when `env` is Unknown.
        if !env.has_any_const() {
            match &info.op {
                Op::Unit => return (node, PVal::unit()),
                Op::Word(w) => return (node, PVal::from_word(w)),
                Op::Iden | Op::Witness { .. } | Op::Fail(_) => return (node, PVal::unknown()),
                Op::Jet(j) => {
                    if info.src.is_unit() && info.effects.is_pure_total() {
                        return (node, self.jets.eval_jet(*j, &PVal::unit()));
                    }
                    return (node, PVal::unknown());
                }
                _ => {}
            }
        }
        if self.steps >= self.max_steps || self.new_nodes >= self.max_new_nodes {
            return (node, PVal::unknown());
        }

        let key = (node, env.clone(), out_mask.clone());
        if let Some(res) = self.spec_memo.get(&key) {
            return res.clone();
        }

        self.steps += 1;
        let before_len = ir.len();
        let out = self.spec_inner(ir, node, &info, env, out_mask, is_root);

        // If `out.0` isn't strictly cheaper when `node` is pure and `out.1` is fully known, try direct constant!
        let mut final_node = out.0;
        let final_val = out.1;
        if !(is_root && self.mode == ConstFoldMode::SubExpr)
            && final_val.is_fully_known()
            && !matches!(ir.get(final_node).op, Op::Unit | Op::Word(_))
            && ir.get(final_node).effects.is_droppable()
            && ir.get(final_node).tgt.bit_width() <= (1usize << MAX_WORD_LOG2)
        {
            if let Some(c) = emit_pval(ir, info.src.clone(), &info.tgt, &final_val) {
                let cc = cost_of(ir, c);
                let fc = cost_of(ir, final_node);
                let is_sel_detach = !matches!(out_mask, UseMask::None)
                    && matches!(info.op, Op::Iden | Op::Take(_) | Op::Drop(_))
                    && info.tgt.bit_width() <= 32
                    && info.src.bit_width() > info.tgt.bit_width();
                if cc < fc || (is_sel_detach && cc <= fc.saturating_add(210)) {
                    final_node = c;
                }
            }
        }
        if final_node != node && !is_pure_wiring_or_const(ir, final_node) {
            self.new_nodes = self.new_nodes.saturating_add(1);
        }

        // Guard: only store result if same `(src, tgt)`.
        if !ty_eq(&ir.get(final_node).src, &info.src)
            || !ty_eq(&ir.get(final_node).tgt, &info.tgt)
        {
            return (node, PVal::unknown());
        }

        if final_node != node && !info.effects.has_witness {
            if let (Some(map), Some(base)) = (self.orig_map.as_mut(), self.base_nodes.as_ref()) {
                if !base.contains(&final_node) {
                    use std::collections::hash_map::Entry;
                    if is_pure_wiring_or_const(ir, final_node) {
                        map.insert(final_node, None);
                    } else if (final_node.0 as usize) >= before_len {
                        match map.entry(final_node) {
                            Entry::Vacant(e) => {
                                e.insert(Some(node));
                            }
                            Entry::Occupied(mut e) => {
                                if *e.get() != Some(node) {
                                    *e.get_mut() = None;
                                }
                            }
                        }
                    } else {
                        match map.entry(final_node) {
                            Entry::Vacant(e) => {
                                e.insert(None);
                            }
                            Entry::Occupied(mut e) => {
                                if *e.get() != Some(node) {
                                    *e.get_mut() = None;
                                }
                            }
                        }
                    }
                }
            }
        }

        self.spec_memo.insert(key, (final_node, final_val.clone()));
        (final_node, final_val)
    }

    fn spec_inner(
        &mut self,
        ir: &mut DagIr,
        node: NodeId,
        info: &crate::ir::NodeInfo,
        env: &Arc<PVal>,
        out_mask: &UseMask,
        is_root: bool,
    ) -> (NodeId, Arc<PVal>) {
        match info.op.clone() {
            Op::Unit => (node, PVal::unit()),
            Op::Word(w) => (node, PVal::from_word(&w)),
            Op::Iden => {
                if !(is_root && self.mode == ConstFoldMode::SubExpr) && env.is_fully_known() {
                    if let Some(c) = emit_pval(ir, info.src.clone(), &info.tgt, env) {
                        if cost_of(ir, c) < cost_of(ir, node) {
                            return (c, env.clone());
                        }
                    }
                }
                (node, env.clone())
            }
            Op::Jet(j) => {
                let jname = j.to_string();
                let short = jname.rsplit("::").next().unwrap_or(&jname);
                if short == "verify" && env.as_sum_branch().is_some_and(|(is_right, _)| is_right) {
                    return (ir.unit(info.src.clone()), PVal::unit());
                }
                if info.effects.is_pure_total() {
                    let out_v = self.jets.eval_jet(j, env);
                    if !(is_root && self.mode == ConstFoldMode::SubExpr) && out_v.is_fully_known() {
                        if let Some(c) = emit_pval(ir, info.src.clone(), &info.tgt, &out_v) {
                            if cost_of(ir, c) < cost_of(ir, node) {
                                return (c, out_v);
                            }
                        }
                    }
                    (node, out_v)
                } else {
                    (node, PVal::unknown())
                }
            }
            Op::Take(c) => {
                let (le, _) = env.split_prod();
                let (c2, cv) = self.spec(ir, c, &le, out_mask, false);
                if c2 == c {
                    (node, cv)
                } else {
                    let (_, rt) = info.src.as_product().unwrap();
                    let rebuilt = if cv.is_fully_known() && ir.get(c2).effects.is_droppable() {
                        emit_pval(ir, info.src.clone(), &info.tgt, &cv)
                            .unwrap_or_else(|| ir.take(c2, rt.clone()))
                    } else {
                        ir.take(c2, rt.clone())
                    };
                    (rebuilt, cv)
                }
            }
            Op::Drop(c) => {
                let (_, re) = env.split_prod();
                let (c2, cv) = self.spec(ir, c, &re, out_mask, false);
                if c2 == c {
                    (node, cv)
                } else {
                    let (lt, _) = info.src.as_product().unwrap();
                    let rebuilt = if cv.is_fully_known() && ir.get(c2).effects.is_droppable() {
                        emit_pval(ir, info.src.clone(), &info.tgt, &cv)
                            .unwrap_or_else(|| ir.drop_(lt.clone(), c2))
                    } else {
                        ir.drop_(lt.clone(), c2)
                    };
                    (rebuilt, cv)
                }
            }
            Op::Pair(l, r) => {
                let (lm, rm) = out_mask.split_prod();
                let (l2, lv) = self.spec(ir, l, env, &lm, false);
                let (r2, rv) = self.spec(ir, r, env, &rm, false);
                let pv = PVal::pair(lv, rv);
                if l2 == l && r2 == r {
                    (node, pv)
                } else {
                    (ir.pair(l2, r2), pv)
                }
            }
            Op::InjL(c) => {
                let inner_m = match out_mask { UseMask::SumTag(m) => m.as_ref(), _ => out_mask };
                let (c2, cv) = self.spec(ir, c, env, inner_m, false);
                let (_, rt) = info.tgt.as_sum().unwrap();
                let ov = PVal::injl(cv);
                if c2 == c {
                    (node, ov)
                } else {
                    (ir.injl(c2, rt.clone()), ov)
                }
            }
            Op::InjR(c) => {
                let inner_m = match out_mask { UseMask::SumTag(m) => m.as_ref(), _ => out_mask };
                let (c2, cv) = self.spec(ir, c, env, inner_m, false);
                let (lt, _) = info.tgt.as_sum().unwrap();
                let ov = PVal::injr(cv);
                if c2 == c {
                    (node, ov)
                } else {
                    (ir.injr(lt.clone(), c2), ov)
                }
            }
            Op::Comp(l, r) => {
                if self.eval_memo.len() >= 90_000 {
                    self.eval_memo.clear();
                }
                if self.mask_memo.len() >= 85_000 {
                    self.mask_memo.retain(|(_, env, _), _| env.is_none());
                    if self.mask_memo.len() >= 85_000 {
                        self.mask_memo.clear();
                    }
                }
                let mut uctx = UsefulMaskCtx {
                    jets: self.jets,
                    eval_memo: &mut self.eval_memo,
                    memo: &mut self.mask_memo,
                };
                let l_out = compute_useful_mask_unified(ir, r, None, out_mask, &mut uctx);
                let (l2, lv) = self.spec(ir, l, env, &l_out, false);
                // 1. Check static Case / AssertL / AssertR branch elimination BEFORE specializing `r`!
                let (tag_v, ctx_v) = lv.split_prod();
                if let Some((is_right, av)) = tag_v.as_sum_branch() {
                    let arm_opt = match ir.get(r).op {
                        Op::Case(cl, cr) => Some(if is_right { cr } else { cl }),
                        Op::AssertL(cl, _) if !is_right => Some(cl),
                        Op::AssertR(_, cr) if is_right => Some(cr),
                        _ => None,
                    };
                    if let Some(arm) = arm_opt {
                        let arm_env = PVal::pair(av, ctx_v);
                        if let Some(p) = strip_sum_comp_arg(ir, l2, is_right, arm, &info.src) {
                            let (a2, av_out) = self.spec(ir, arm, &arm_env, out_mask, false);
                            let cand = inline_comp(ir, p, a2);
                            if ty_eq(&ir.get(cand).src, &info.src)
                                && ty_eq(&ir.get(cand).tgt, &info.tgt)
                                && cost_of(ir, cand) <= cost_of(ir, node)
                            {
                                return (cand, av_out);
                            }
                        }
                    }
                }

                // 1b. Path-sensitive refinement when `r` is `Case(cl, cr)` and `l2` is `Pair(cond, ctx_node)`!
                if !tag_v.has_any_const() {
                    if let (Op::Case(cl, cr), Op::Pair(cond_n, ctx_n)) = (ir.get(r).op.clone(), ir.get(l2).op.clone()) {
                        let cond_tgt = ir.get(cond_n).tgt.clone();
                        let mut refined_pair: Option<(Arc<PVal>, Arc<PVal>)> = None;
                        if cond_tgt.as_sum().is_some_and(|(a, b)| a.is_unit() && b.is_unit()) {
                            // Case A: Direct bit selector / eq_u2 condition
                            refined_pair = extract_pure_cond_refine(ir, cond_n, env, self.jets);
                        } else if cond_tgt.as_sum().is_some() {
                            // Case B: `for_while` sum-postcondition propagation (e.g. `u2` counter exhaustion!)
                            let (el, er) = refine_env_on_sum(ir, cond_n, env, self.jets, 0);
                            if el != *env || er != *env {
                                refined_pair = Some((el, er));
                            }
                        }
                        if let Some((env_l, env_r)) = refined_pair {
                            if env_l != *env || env_r != *env {
                                let mut em = HashMap::new();
                                let empty_ov = HashMap::new();
                                let ctx_l = eval_with_env_shallow(ir, ctx_n, &env_l, &empty_ov, self.jets, &mut em, 0);
                                let ctx_r = eval_with_env_shallow(ir, ctx_n, &env_r, &empty_ov, self.jets, &mut em, 0);
                                let (av_l, av_r) = match cond_tgt.as_sum() {
                                    Some((a, b)) if a.is_unit() && b.is_unit() => (PVal::unit(), PVal::unit()),
                                    _ => (PVal::unknown(), PVal::unknown()),
                                };
                                let fl = PVal::pair(av_l, ctx_l);
                                let fr = PVal::pair(av_r, ctx_r);
                                let fl_u = if cost_of(ir, cl) >= 1_500 { self.filter_useful(ir, cl, &fl, out_mask) } else { fl };
                                let fr_u = if cost_of(ir, cr) >= 1_500 { self.filter_useful(ir, cr, &fr, out_mask) } else { fr };
                                let (cl2, lv_out) = self.spec(ir, cl, &fl_u, out_mask, false);
                                let (cr2, rv_out) = self.spec(ir, cr, &fr_u, out_mask, false);
                                let keep_l = if worth_splitting_arm(ir, cl, cl2) { cl2 } else { cl };
                                let keep_r = if worth_splitting_arm(ir, cr, cr2) { cr2 } else { cr };
                                let ov = PVal::meet(&lv_out, &rv_out);
                                if keep_l != cl || keep_r != cr || l2 != l {
                                    let r2 = ir.case(keep_l, keep_r);
                                    let cand = inline_comp(ir, l2, r2);
                                    if ty_eq(&ir.get(cand).src, &info.src)
                                        && ty_eq(&ir.get(cand).tgt, &info.tgt)
                                        && cost_of(ir, cand) <= cost_of(ir, node)
                                    {
                                        return (cand, ov);
                                    }
                                }
                            }
                        }
                    }
                }

                // 2. Apply value-aware useful-const masking at `Comp` boundaries so pure wiring
                //    keeps propagating constants while passive hash loops stay 100% shared!
                let lv_for_r = if cost_of(ir, r) >= 1_500 {
                    self.filter_useful(ir, r, &lv, out_mask)
                } else {
                    lv.clone()
                };
                let (r2, rv) = self.spec(ir, r, &lv_for_r, out_mask, false);
                if l2 == l && r2 == r {
                    (node, rv)
                } else {
                    let cand = inline_comp(ir, l2, r2);
                    if ty_eq(&ir.get(cand).src, &info.src)
                        && ty_eq(&ir.get(cand).tgt, &info.tgt)
                        && cost_of(ir, cand) <= cost_of(ir, node)
                    {
                        (cand, rv)
                    } else {
                        (node, rv)
                    }
                }
            }
            Op::Case(l, r) => {
                let (ab, c_val) = env.split_prod();
                match ab.as_sum_branch() {
                    Some((false, av)) => {
                        let (l2, lv) = self.spec(ir, l, &PVal::pair(av, c_val), out_mask, false);
                        // Still have type `(A + B) * C`, wrap as `case`? Actually caller (`Comp`) eliminates `Case`.
                        // Returning `case(l2, r)` preserves exact `(A + B) * C -> D` type!
                        if l2 == l {
                            (node, lv)
                        } else {
                            (ir.case(l2, r), lv)
                        }
                    }
                    Some((true, bv)) => {
                        let (r2, rv) = self.spec(ir, r, &PVal::pair(bv, c_val), out_mask, false);
                        if r2 == r {
                            (node, rv)
                        } else {
                            (ir.case(l, r2), rv)
                        }
                    }
                    None => {
                        let (l2, lv) = self.spec(ir, l, &PVal::pair(PVal::unknown(), c_val.clone()), out_mask, false);
                        let (r2, rv) = self.spec(ir, r, &PVal::pair(PVal::unknown(), c_val), out_mask, false);
                        let keep_l = if worth_splitting_arm(ir, l, l2) { l2 } else { l };
                        let keep_r = if worth_splitting_arm(ir, r, r2) { r2 } else { r };
                        let ov = PVal::meet(&lv, &rv);
                        if keep_l == l && keep_r == r {
                            (node, ov)
                        } else {
                            (ir.case(keep_l, keep_r), ov)
                        }
                    }
                }
            }
            Op::AssertL(l, cmr) => {
                let (ab, c_val) = env.split_prod();
                let av = match ab.as_sum_branch() {
                    Some((false, v)) => v,
                    _ => PVal::unknown(),
                };
                let (l2, lv) = self.spec(ir, l, &PVal::pair(av, c_val), out_mask, false);
                if l2 == l {
                    (node, lv)
                } else {
                    let (ab_ty, _) = info.src.as_product().unwrap();
                    let (_, b_ty) = ab_ty.as_sum().unwrap();
                    (ir.assertl(l2, b_ty.clone(), cmr), lv)
                }
            }
            Op::AssertR(cmr, r) => {
                let (ab, c_val) = env.split_prod();
                let bv = match ab.as_sum_branch() {
                    Some((true, v)) => v,
                    _ => PVal::unknown(),
                };
                let (r2, rv) = self.spec(ir, r, &PVal::pair(bv, c_val), out_mask, false);
                if r2 == r {
                    (node, rv)
                } else {
                    let (ab_ty, _) = info.src.as_product().unwrap();
                    let (a_ty, _) = ab_ty.as_sum().unwrap();
                    (ir.assertr(a_ty.clone(), cmr, r2), rv)
                }
            }
            _ => (node, PVal::unknown()),
        }
    }
}

/// Phase A only (zero DAG duplication) — fast enough for every fixpoint round.
pub fn run_const_prop_global(ir: &mut DagIr, root: NodeId, mode: ConstFoldMode) -> (NodeId, usize) {
    let mut jets = JetEvalCache::new();
    run_phase_a(ir, root, mode, &mut jets)
}

use crate::passes::{est_bytes, est_tx_wu};

fn improves_liquid_weight(
    base_cost: u32,
    base_bytes: usize,
    base_wit: usize,
    cand_cost: u32,
    cand_bytes: usize,
    cand_wit: usize,
) -> bool {
    if cand_cost >= base_cost {
        return false;
    }
    let bw = est_tx_wu(base_cost, base_bytes, base_wit);
    let cw = est_tx_wu(cand_cost, cand_bytes, cand_wit);
    cw < bw || (cw == bw && cand_cost < base_cost)
}

/// Run a 2-round quick cleanup + `size_opt` on a candidate specialization and measure it.
fn cleanup_and_size_cand(
    ir: &mut DagIr,
    cur: NodeId,
    mut cand: NodeId,
    base_cost: u32,
    base_bytes: usize,
    base_wit: usize,
    mode: ConstFoldMode,
) -> (NodeId, u32, usize, usize) {
    let mut cand_cost = base_cost;
    let mut cand_bytes = base_bytes;
    let mut cand_wit = base_wit;
    if cand != cur {
        for _ in 0..10 {
            let prev = cand;
            cand = crate::passes::algebraic::run_algebraic_once(ir, cand).0;
            cand = crate::passes::jet_opt::run_jet_opt(ir, cand).0;
            cand = crate::passes::env_narrow::run_env_narrow(ir, cand).0;
            cand = crate::passes::const_fold::run_const_fold(ir, cand, mode).0;
            if cand == prev {
                break;
            }
        }
        cand_cost = cost_of(ir, cand);
        if cand_cost < base_cost {
            if let Some((cb, cw)) = est_bytes(ir, cand) {
                cand_bytes = cb;
                cand_wit = cw;
                let (sized, sc) = crate::passes::size_opt::run_size_opt(ir, cand);
                if sc > 0 {
                    let s_cost = cost_of(ir, sized);
                    if let Some((sb, sw)) = est_bytes(ir, sized) {
                        let base_cand_wu = est_tx_wu(cand_cost, cb, cw);
                        let sized_wu = est_tx_wu(s_cost, sb, sw);
                        if sized_wu < base_cand_wu || (sized_wu == base_cand_wu && sb < cb) {
                            cand = sized;
                            cand_cost = s_cost;
                            cand_bytes = sb;
                            cand_wit = sw;
                        }
                    }
                }
            }
        }
    }
    (cand, cand_cost, cand_bytes, cand_wit)
}

/// Evaluate a single `(max_steps, max_new_nodes)` specialization budget with optional provenance.
#[allow(clippy::too_many_arguments)]
fn run_spec_raw(
    ir: &mut DagIr,
    cur: NodeId,
    jets: &mut JetEvalCache,
    mode: ConstFoldMode,
    max_steps: usize,
    max_new_nodes: usize,
    track_orig: bool,
) -> RawSpecResult {
    let base_nodes = if track_orig {
        Some(ir.post_order(cur).into_iter().collect())
    } else {
        None
    };
    let orig_map = if track_orig { Some(HashMap::new()) } else { None };
    let mut sctx = SpecCtx {
        jets,
        mask_memo: HashMap::new(),
        eval_memo: HashMap::new(),
        spec_memo: HashMap::new(),
        steps: 0,
        max_steps,
        new_nodes: 0,
        max_new_nodes,
        mode,
        base_nodes,
        orig_map,
    };
    let root_env = if ir.get(cur).src.is_unit() {
        PVal::unit()
    } else {
        PVal::unknown()
    };
    let raw = spec_top_down_witness_safe(&mut sctx, ir, cur, &root_env, true);
    (raw, sctx.steps, sctx.new_nodes, sctx.base_nodes, sctx.orig_map)
}

/// Evaluate a single `(max_steps, max_new_nodes)` specialization budget with cleanup + `size_opt`.
#[allow(clippy::too_many_arguments)]
fn eval_budget(
    ir: &mut DagIr,
    cur: NodeId,
    base_cost: u32,
    base_bytes: usize,
    base_wit: usize,
    jets: &mut JetEvalCache,
    mode: ConstFoldMode,
    max_steps: usize,
    max_new_nodes: usize,
) -> (NodeId, u32, usize, usize, usize, usize) {
    let (raw, steps, new_nodes, _, _) =
        run_spec_raw(ir, cur, jets, mode, max_steps, max_new_nodes, false);
    let (cand, cand_cost, cand_bytes, cand_wit) =
        cleanup_and_size_cand(ir, cur, raw, base_cost, base_bytes, base_wit, mode);
    (cand, cand_cost, cand_bytes, cand_wit, steps, new_nodes)
}

/// DAG-amortized Lagrangian ROI pruning over a saturated specialization `sat_raw`.
/// Keeps a specialized node `u` (with unique provenance `orig_map[u] = Some(orig)`) iff
/// `(cost(orig) - cost(u)) * exec_w[u] >= lambda * amortized_new_bytes(u)`.
fn prune_sat_by_lambda(
    ir: &mut DagIr,
    cur: NodeId,
    sat_raw: NodeId,
    base_nodes: &HashSet<NodeId>,
    orig_map: &HashMap<NodeId, Option<NodeId>>,
    base_wit: usize,
    lambda: f64,
) -> NodeId {
    if lambda <= 0.0 || sat_raw == cur {
        return sat_raw;
    }
    let order = ir.post_order(sat_raw);
    let mut in_edges: HashMap<NodeId, usize> = HashMap::with_capacity(order.len());
    let mut paths: HashMap<NodeId, u8> = HashMap::with_capacity(order.len());
    in_edges.insert(sat_raw, 1);
    paths.insert(sat_raw, 1);
    for &u in order.iter().rev() {
        let p = paths.get(&u).copied().unwrap_or(0);
        let add_p = |m: &mut HashMap<NodeId, u8>, c: NodeId| {
            let e = m.entry(c).or_insert(0);
            *e = (*e).saturating_add(p).min(2);
        };
        match ir.get(u).op {
            Op::Take(c) | Op::Drop(c) | Op::InjL(c) | Op::InjR(c) | Op::AssertL(c, _)
            | Op::AssertR(_, c) => {
                *in_edges.entry(c).or_insert(0) += 1;
                add_p(&mut paths, c);
            }
            Op::Pair(l, r) | Op::Comp(l, r) | Op::Disconnect(l, r) => {
                *in_edges.entry(l).or_insert(0) += 1;
                *in_edges.entry(r).or_insert(0) += 1;
                add_p(&mut paths, l);
                add_p(&mut paths, r);
            }
            Op::Case(l, r) => {
                *in_edges.entry(l).or_insert(0) += 1;
                *in_edges.entry(r).or_insert(0) += 1;
                add_p(&mut paths, l);
                if r != l {
                    add_p(&mut paths, r);
                }
            }
            Op::Iden | Op::Unit | Op::Witness { .. } | Op::Fail(_) | Op::Jet(_) | Op::Word(_) => {}
        }
    }

    let mut dead_prob: HashMap<NodeId, f64> = HashMap::with_capacity(order.len());
    dead_prob.insert(sat_raw, 0.0);
    let mut exec_w: HashMap<NodeId, f64> = HashMap::with_capacity(order.len());
    exec_w.insert(sat_raw, 1.0);
    for &u in order.iter().rev() {
        let p = 1.0 - dead_prob.get(&u).copied().unwrap_or(1.0);
        let ew = exec_w.get(&u).copied().unwrap_or(0.0);
        let reach = |m: &mut HashMap<NodeId, f64>, c: NodeId, ep: f64| {
            *m.entry(c).or_insert(1.0) *= (1.0 - ep).clamp(0.0, 1.0);
        };
        match ir.get(u).op {
            Op::Take(c) | Op::Drop(c) | Op::InjL(c) | Op::InjR(c) | Op::AssertL(c, _)
            | Op::AssertR(_, c) => {
                reach(&mut dead_prob, c, p);
                *exec_w.entry(c).or_insert(0.0) += ew;
            }
            Op::Pair(l, r) | Op::Comp(l, r) | Op::Disconnect(l, r) => {
                reach(&mut dead_prob, l, p);
                if r != l {
                    reach(&mut dead_prob, r, p);
                }
                *exec_w.entry(l).or_insert(0.0) += ew;
                *exec_w.entry(r).or_insert(0.0) += ew;
            }
            Op::Case(l, r) => {
                if base_wit > 0 && paths.get(&u).copied().unwrap_or(0) == 1 {
                    if l == r {
                        reach(&mut dead_prob, l, p);
                        *exec_w.entry(l).or_insert(0.0) += ew;
                    } else {
                        reach(&mut dead_prob, l, 0.5 * p);
                        reach(&mut dead_prob, r, 0.5 * p);
                        *exec_w.entry(l).or_insert(0.0) += 0.5 * ew;
                        *exec_w.entry(r).or_insert(0.0) += 0.5 * ew;
                    }
                } else {
                    reach(&mut dead_prob, l, p);
                    if r != l {
                        reach(&mut dead_prob, r, p);
                    }
                    if cost_of(ir, l) >= cost_of(ir, r) {
                        *exec_w.entry(l).or_insert(0.0) += ew;
                    } else {
                        *exec_w.entry(r).or_insert(0.0) += ew;
                    }
                }
            }
            Op::Iden | Op::Unit | Op::Witness { .. } | Op::Fail(_) | Op::Jet(_) | Op::Word(_) => {}
        }
    }

    let mut memo: HashMap<NodeId, NodeId> = HashMap::with_capacity(order.len());
    let mut sub_bytes: HashMap<NodeId, f64> = HashMap::with_capacity(order.len());
    let mut saved_mwu: HashMap<NodeId, u64> = HashMap::with_capacity(order.len());

    for &u in &order {
        let info = ir.get(u).clone();
        let (rebuilt_u, child_bytes, saved_u) = match info.op {
            Op::Comp(l, r) => {
                let nl = *memo.get(&l).unwrap_or(&l);
                let nr = *memo.get(&r).unwrap_or(&r);
                let cb = sub_bytes.get(&l).copied().unwrap_or(0.0)
                    / (in_edges.get(&l).copied().unwrap_or(1).max(1) as f64)
                    + sub_bytes.get(&r).copied().unwrap_or(0.0)
                        / (in_edges.get(&r).copied().unwrap_or(1).max(1) as f64);
                let sv = saved_mwu.get(&l).copied().unwrap_or(0)
                    + saved_mwu.get(&r).copied().unwrap_or(0);
                (ir.comp(nl, nr), cb, sv)
            }
            Op::Pair(l, r) => {
                let nl = *memo.get(&l).unwrap_or(&l);
                let nr = *memo.get(&r).unwrap_or(&r);
                let cb = sub_bytes.get(&l).copied().unwrap_or(0.0)
                    / (in_edges.get(&l).copied().unwrap_or(1).max(1) as f64)
                    + sub_bytes.get(&r).copied().unwrap_or(0.0)
                        / (in_edges.get(&r).copied().unwrap_or(1).max(1) as f64);
                let sv = saved_mwu.get(&l).copied().unwrap_or(0)
                    + saved_mwu.get(&r).copied().unwrap_or(0);
                (ir.pair(nl, nr), cb, sv)
            }
            Op::Disconnect(l, r) => {
                let nl = *memo.get(&l).unwrap_or(&l);
                let nr = *memo.get(&r).unwrap_or(&r);
                let cb = sub_bytes.get(&l).copied().unwrap_or(0.0)
                    / (in_edges.get(&l).copied().unwrap_or(1).max(1) as f64)
                    + sub_bytes.get(&r).copied().unwrap_or(0.0)
                        / (in_edges.get(&r).copied().unwrap_or(1).max(1) as f64);
                let sv = saved_mwu.get(&l).copied().unwrap_or(0)
                    + saved_mwu.get(&r).copied().unwrap_or(0);
                (ir.disconnect(nl, nr), cb, sv)
            }
            Op::Case(l, r) => {
                let nl = *memo.get(&l).unwrap_or(&l);
                let nr = *memo.get(&r).unwrap_or(&r);
                let cb = sub_bytes.get(&l).copied().unwrap_or(0.0)
                    / (in_edges.get(&l).copied().unwrap_or(1).max(1) as f64)
                    + sub_bytes.get(&r).copied().unwrap_or(0.0)
                        / (in_edges.get(&r).copied().unwrap_or(1).max(1) as f64);
                let cl_orig = cost_of(ir, nl) as u64;
                let cr_orig = cost_of(ir, nr) as u64;
                let cl = cl_orig.saturating_sub(saved_mwu.get(&l).copied().unwrap_or(0));
                let cr = cr_orig.saturating_sub(saved_mwu.get(&r).copied().unwrap_or(0));
                let orig_max = cl_orig.max(cr_orig);
                let new_branch = if base_wit > 0 && paths.get(&u).copied().unwrap_or(0) == 1 {
                    (cl + cr) / 2
                } else {
                    cl.max(cr)
                };
                (ir.case(nl, nr), cb, orig_max.saturating_sub(new_branch))
            }
            Op::InjL(c) => {
                let nc = *memo.get(&c).unwrap_or(&c);
                let cb = sub_bytes.get(&c).copied().unwrap_or(0.0)
                    / (in_edges.get(&c).copied().unwrap_or(1).max(1) as f64);
                let (_, rt) = info.tgt.as_sum().unwrap();
                (ir.injl(nc, rt.clone()), cb, saved_mwu.get(&c).copied().unwrap_or(0))
            }
            Op::InjR(c) => {
                let nc = *memo.get(&c).unwrap_or(&c);
                let cb = sub_bytes.get(&c).copied().unwrap_or(0.0)
                    / (in_edges.get(&c).copied().unwrap_or(1).max(1) as f64);
                let (lt, _) = info.tgt.as_sum().unwrap();
                (ir.injr(lt.clone(), nc), cb, saved_mwu.get(&c).copied().unwrap_or(0))
            }
            Op::Take(c) => {
                let nc = *memo.get(&c).unwrap_or(&c);
                let cb = sub_bytes.get(&c).copied().unwrap_or(0.0)
                    / (in_edges.get(&c).copied().unwrap_or(1).max(1) as f64);
                let (_, rt) = info.src.as_product().unwrap();
                (ir.take(nc, rt.clone()), cb, saved_mwu.get(&c).copied().unwrap_or(0))
            }
            Op::Drop(c) => {
                let nc = *memo.get(&c).unwrap_or(&c);
                let cb = sub_bytes.get(&c).copied().unwrap_or(0.0)
                    / (in_edges.get(&c).copied().unwrap_or(1).max(1) as f64);
                let (lt, _) = info.src.as_product().unwrap();
                (ir.drop_(lt.clone(), nc), cb, saved_mwu.get(&c).copied().unwrap_or(0))
            }
            Op::AssertL(l, cmr) => {
                let nl = *memo.get(&l).unwrap_or(&l);
                let cb = sub_bytes.get(&l).copied().unwrap_or(0.0)
                    / (in_edges.get(&l).copied().unwrap_or(1).max(1) as f64);
                let (ab, _) = info.src.as_product().unwrap();
                let (_, b) = ab.as_sum().unwrap();
                (ir.assertl(nl, b.clone(), cmr), cb, saved_mwu.get(&l).copied().unwrap_or(0))
            }
            Op::AssertR(cmr, r) => {
                let nr = *memo.get(&r).unwrap_or(&r);
                let cb = sub_bytes.get(&r).copied().unwrap_or(0.0)
                    / (in_edges.get(&r).copied().unwrap_or(1).max(1) as f64);
                let (ab, _) = info.src.as_product().unwrap();
                let (a, _) = ab.as_sum().unwrap();
                (ir.assertr(a.clone(), cmr, nr), cb, saved_mwu.get(&r).copied().unwrap_or(0))
            }
            Op::Iden | Op::Unit | Op::Witness { .. } | Op::Fail(_) | Op::Jet(_) | Op::Word(_) => {
                (u, 0.0, 0)
            }
        };

        let hidden_pen = if base_wit > 0
            && paths.get(&u).copied().unwrap_or(0) == 1
            && matches!(ir.get(rebuilt_u).op, Op::Case(_, _))
            && !base_nodes.contains(&rebuilt_u)
        {
            28.0 * (1.0 - dead_prob.get(&u).copied().unwrap_or(1.0))
        } else {
            0.0
        };
        let own = if base_nodes.contains(&rebuilt_u) {
            0.0
        } else {
            (crate::passes::node_own_bytes(ir, rebuilt_u) as f64) + hidden_pen
        };
        let cur_bytes = own + child_bytes;

        if let Some(Some(orig)) = orig_map.get(&u).copied() {
            if !info.effects.has_witness
                && !is_pure_wiring_or_const(ir, u)
                && ty_eq(&ir.get(orig).src, &ir.get(rebuilt_u).src)
                && ty_eq(&ir.get(orig).tgt, &ir.get(rebuilt_u).tgt)
            {
                let orig_c = cost_of(ir, orig) as f64;
                let new_c = (cost_of(ir, rebuilt_u) as u64).saturating_sub(saved_u) as f64;
                let delta_mwu = (orig_c - new_c) * exec_w.get(&u).copied().unwrap_or(1.0);
                if orig_c <= new_c || (cur_bytes > 0.0 && delta_mwu < lambda * cur_bytes) {
                    memo.insert(u, orig);
                    sub_bytes.insert(u, 0.0);
                    saved_mwu.insert(u, 0);
                    continue;
                }
            }
        }

        memo.insert(u, rebuilt_u);
        sub_bytes.insert(u, cur_bytes);
        saved_mwu.insert(u, saved_u);
    }

    *memo.get(&sat_raw).unwrap_or(&sat_raw)
}

fn is_pure_wiring_or_const(ir: &DagIr, root: NodeId) -> bool {
    let mut stack = vec![root];
    let mut seen = std::collections::HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        if seen.len() > 24 {
            return false;
        }
        match &ir.get(cur).op {
            Op::Iden | Op::Unit | Op::Word(_) => {}
            Op::Take(c) | Op::Drop(c) => stack.push(*c),
            Op::Pair(l, r) => {
                stack.push(*l);
                stack.push(*r);
            }
            Op::Comp(l, r)
                if matches!(ir.get(*l).op, Op::Unit)
                    && matches!(ir.get(*r).op, Op::Word(_)) => {}
            _ => return false,
        }
    }
    true
}

/// Run Pass 3B (`const_prop`): Phase A (zero-duplication global lattice propagation) +
/// Phase B (top-down budgeted value-sensitive specialization).
pub fn run_const_prop(ir: &mut DagIr, root: NodeId, mode: ConstFoldMode) -> (NodeId, usize) {
    run_const_prop_with_tail(ir, root, mode, |_, r| (r, 0))
}

/// Like `run_const_prop`, running `run_tail` inside a closed-loop bracketed damped-secant search
/// over specialization budgets to locate the exact post-tail `cost == size` Liquid weight knee.
pub fn run_const_prop_with_tail(
    ir: &mut DagIr,
    root: NodeId,
    mode: ConstFoldMode,
    mut run_tail: impl FnMut(&mut DagIr, NodeId) -> (NodeId, usize),
) -> (NodeId, usize) {
    let debug = std::env::var_os("SIMP_OPT_DEBUG").is_some();
    let mut jets = JetEvalCache::new();
    let (cur, total) = run_phase_a(ir, root, mode, &mut jets);

    let base_nodes = ir.post_order(cur).len();
    let base_cost = cost_of(ir, cur);
    let cost_bound = (base_cost / 1000) > (base_nodes as u32 * 3 + 500);
    let Some((base_bytes, base_wit)) = est_bytes(ir, cur) else {
        return (cur, total);
    };

    // Huge programs (e.g. `pq_lamport`) and size-bound programs use a single budget.
    if base_cost > 100_000_000 || !cost_bound {
        let (max_steps, max_new_nodes) = if base_cost > 100_000_000 {
            (4_500_000, 500_000)
        } else {
            (12_000, 600)
        };
        let (cand, cand_cost, cand_bytes, cand_wit, steps, new_nodes) = eval_budget(
            ir,
            cur,
            base_cost,
            base_bytes,
            base_wit,
            &mut jets,
            mode,
            max_steps,
            max_new_nodes,
        );
        let (exp_cost, exp_bytes, exp_wit) =
            crate::passes::est_pruned_metrics(ir, cand).unwrap_or((cand_cost, cand_bytes, cand_wit));
        let accepted = cand != cur
            && cand_cost < base_cost
            && improves_liquid_weight(base_cost, base_bytes, base_wit, exp_cost, exp_bytes, exp_wit);
        if debug {
            eprintln!(
                "[const_prop] budget=({max_steps},{max_new_nodes}) used=({steps},{new_nodes}) cost={base_cost}->{cand_cost}(exp={exp_cost}) progB={base_bytes}->{cand_bytes}(exp={exp_bytes}) witB={base_wit}->{exp_wit} wu={}->{} accepted={accepted}",
                est_tx_wu(base_cost, base_bytes, base_wit),
                est_tx_wu(exp_cost, exp_bytes, exp_wit),
            );
        }
        if accepted {
            let (r_tail, c_tail) = run_tail(ir, cand);
            return (r_tail, total + 1 + c_tail);
        }
        if cur != root {
            let (r_tail, c_tail) = run_tail(ir, cur);
            return (r_tail, total + c_tail);
        }
        return (root, total);
    }

    // Single saturated specialization WITH alias-free `before_len` provenance,
    // followed by DAG-amortized Lagrangian ROI (`λ`) pruning + post-tail damped-secant search.
    let (sat_raw, sat_steps, sat_nodes, sat_base_opt, sat_orig_opt) =
        run_spec_raw(ir, cur, &mut jets, mode, 400_000, 80_000, true);
    let (sat_cand, sat_cost, sat_bytes, sat_wit) =
        cleanup_and_size_cand(ir, cur, sat_raw, base_cost, base_bytes, base_wit, mode);
    if debug {
        let (sat_exp_cost, sat_exp_bytes, sat_exp_wit) =
            crate::passes::est_pruned_metrics(ir, sat_cand).unwrap_or((sat_cost, sat_bytes, sat_wit));
        eprintln!(
            "[const_prop] budget=(400000,80000) used=({sat_steps},{sat_nodes}) cost={base_cost}->{sat_cost}(exp={sat_exp_cost}) progB={base_bytes}->{sat_bytes}(exp={sat_exp_bytes}) witB={base_wit}->{sat_exp_wit} wu={}->{} orig_entries={}",
            est_tx_wu(base_cost, base_bytes, base_wit),
            est_tx_wu(sat_exp_cost, sat_exp_bytes, sat_exp_wit),
            sat_orig_opt.as_ref().map_or(0, |m| m.len()),
        );
    }

    let mut best_lam: Option<(NodeId, usize, usize, u32, usize)> = None;
    if let (Some(sat_base), Some(sat_orig)) = (sat_base_opt.as_ref(), sat_orig_opt.as_ref()) {
        if sat_raw != cur && !sat_orig.is_empty() {
            let lam_grid: &[f64] = &[
                0.0, 20.0, 40.0, 60.0, 80.0, 100.0, 125.0, 150.0, 175.0, 210.0, 260.0, 320.0,
                450.0, 650.0, 1000.0, 1600.0, 2600.0, 4000.0,
            ];
            let mut lam_pts: Vec<(f64, NodeId, usize, u32)> = Vec::new();
            let mut seen_lam_cand: HashSet<NodeId> = HashSet::new();
            let mut first_reverted_lam: Option<f64> = None;
            for &lam in lam_grid {
                let raw_p = if lam <= 0.0 {
                    sat_raw
                } else {
                    prune_sat_by_lambda(ir, cur, sat_raw, sat_base, sat_orig, base_wit, lam)
                };
                if raw_p == cur {
                    if lam > 0.0 && !lam_pts.is_empty() && first_reverted_lam.is_none() {
                        first_reverted_lam = Some(lam);
                    }
                    continue;
                }
                let (cand, cc, cb, cw) =
                    cleanup_and_size_cand(ir, cur, raw_p, base_cost, base_bytes, base_wit, mode);
                if cand == cur || cc >= base_cost {
                    if lam > 0.0 && !lam_pts.is_empty() && first_reverted_lam.is_none() {
                        first_reverted_lam = Some(lam);
                    }
                    continue;
                }
                if !seen_lam_cand.insert(cand) {
                    continue;
                }
                let (ec, eb, ew) =
                    crate::passes::est_pruned_metrics(ir, cand).unwrap_or((cc, cb, cw));
                let pre_wu = est_tx_wu(ec, eb, ew);
                if debug {
                    eprintln!(
                        "[const_prop_lambda_pre] lam={lam:.0} exp_mwu={ec} exp_pb={eb} witB={ew} pre_wu={pre_wu}"
                    );
                }
                lam_pts.push((lam, cand, pre_wu, ec));
            }

            if !lam_pts.is_empty() {
                struct LambdaSearch {
                    debug: bool,
                    best: Option<(NodeId, usize, usize, u32, usize)>,
                    lo: Option<(f64, isize)>,
                    hi: Option<(f64, isize)>,
                    lo_cand: Option<NodeId>,
                    hi_cand: Option<NodeId>,
                    seen: HashSet<NodeId>,
                }
                impl LambdaSearch {
                    fn eval(
                        &mut self,
                        ir: &mut DagIr,
                        lam: f64,
                        cand: NodeId,
                        run_tail: &mut impl FnMut(&mut DagIr, NodeId) -> (NodeId, usize),
                    ) -> Option<isize> {
                        if !self.seen.insert(cand) {
                            return None;
                        }
                        let (r_tail, c_tail) = run_tail(ir, cand);
                        let raw_mwu = cost_of(ir, r_tail);
                        let (exp_mwu, exp_pb, wb) = crate::passes::est_pruned_metrics(ir, r_tail)?;
                        let cost_wu = (exp_mwu as usize).div_ceil(1000).saturating_sub(50);
                        let eff_size_wu = exp_pb + wb + 74;
                        let eff_tx_wu = eff_size_wu.max(cost_wu);
                        let gap = (cost_wu as isize) - (eff_size_wu as isize);
                        let replace = match self.best {
                            None => true,
                            Some((_, bw, bpb, bc, _)) => {
                                eff_tx_wu < bw
                                    || (eff_tx_wu == bw && exp_pb < bpb && exp_mwu <= bc)
                                    || (eff_tx_wu == bw && exp_mwu < bc && exp_pb <= bpb)
                            }
                        };
                        if replace {
                            self.best = Some((r_tail, eff_tx_wu, exp_pb, exp_mwu, c_tail));
                        }
                        // Monotonicity: smaller λ -> more unrolling (negative gap);
                        // larger λ -> less unrolling (positive gap).
                        if gap <= 0 {
                            if self.lo.is_none_or(|(ll, _)| lam > ll)
                                && self.hi.is_none_or(|(lh, _)| lam < lh)
                            {
                                self.lo = Some((lam, gap));
                                self.lo_cand = Some(cand);
                            }
                        } else if self.hi.is_none_or(|(lh, _)| lam < lh)
                            && self.lo.is_none_or(|(ll, _)| lam > ll)
                        {
                            self.hi = Some((lam, gap));
                            self.hi_cand = Some(cand);
                        }
                        if self.debug {
                            eprintln!(
                                "[const_prop_lambda] lam={lam:.1} raw_mwu={raw_mwu} exp_mwu={exp_mwu} cost_wu={cost_wu} exp_pb={exp_pb} size_wu={eff_size_wu} tx_wu={eff_tx_wu} gap={gap}"
                            );
                        }
                        Some(gap)
                    }
                }

                let mut ls = LambdaSearch {
                    debug,
                    best: None,
                    lo: None,
                    hi: None,
                    lo_cand: None,
                    hi_cand: None,
                    seen: HashSet::new(),
                };

                if let Some(idx0) = lam_pts
                    .iter()
                    .enumerate()
                    .min_by_key(|&(_, &(_, _, pre_wu, ec))| (pre_wu, ec))
                    .map(|(i, _)| i)
                {
                    let (lam0, cand0, _, _) = lam_pts[idx0];
                    if let Some(gap0) = ls.eval(ir, lam0, cand0, &mut run_tail) {
                        if gap0 > 0 {
                            // Need smaller λ (more specialization).
                            for j in (0..idx0).rev() {
                                let g = ls.eval(ir, lam_pts[j].0, lam_pts[j].1, &mut run_tail);
                                if g.is_some_and(|v| v <= 0) {
                                    break;
                                }
                            }
                        } else {
                            // Need larger λ (less specialization).
                            for &(lj, cj, _, _) in &lam_pts[idx0 + 1..] {
                                let g = ls.eval(ir, lj, cj, &mut run_tail);
                                if g.is_some_and(|v| v > 0) {
                                    break;
                                }
                            }
                        }
                    }
                }

                // If every evaluated λ had gap <= 0 and a larger λ reverted back to `cur`,
                // seed `ls.hi` at the revert cliff so the secant/bisection loop probes inside.
                if let (Some((lo_l, _)), None, Some(rev_l)) = (ls.lo, ls.hi, first_reverted_lam) {
                    if rev_l > lo_l {
                        ls.hi = Some((rev_l, 500));
                    }
                }

                // Damped-secant / bisection refinement over λ, duplicate-safe.
                let mut use_mid = false;
                for step in 0..6 {
                    let (Some((lo_l, lo_gap)), Some((hi_l, hi_gap))) = (ls.lo, ls.hi) else {
                        break;
                    };
                    if step >= 4 && hi_l - lo_l > 50.0 {
                        break;
                    }
                    if hi_l - lo_l <= 2.0 || (-lo_gap) <= 15 || hi_gap <= 15 {
                        break;
                    }
                    let span = hi_l - lo_l;
                    let denom = ((-lo_gap) as f64) + (hi_gap as f64);
                    let raw = if !use_mid && denom > 0.0 && hi_gap != 500 {
                        lo_l + span * ((-lo_gap) as f64) / denom
                    } else {
                        0.5 * (lo_l + hi_l)
                    };
                    use_mid = false;
                    let margin = (span * 0.15).max(1.0);
                    let next_l = raw.clamp(lo_l + margin, hi_l - margin);
                    let raw_p =
                        prune_sat_by_lambda(ir, cur, sat_raw, sat_base, sat_orig, base_wit, next_l);
                    if raw_p == cur {
                        ls.hi = Some((next_l, 500));
                        use_mid = true;
                        continue;
                    }
                    let (cand, cc, _, _) =
                        cleanup_and_size_cand(ir, cur, raw_p, base_cost, base_bytes, base_wit, mode);
                    if cand == cur || cc >= base_cost {
                        ls.hi = Some((next_l, 500));
                        use_mid = true;
                        continue;
                    }
                    if ls.lo_cand == Some(cand) {
                        ls.lo = Some((next_l, lo_gap));
                        use_mid = true;
                        continue;
                    }
                    if ls.hi_cand == Some(cand) {
                        ls.hi = Some((next_l, hi_gap));
                        use_mid = true;
                        continue;
                    }
                    if ls.eval(ir, next_l, cand, &mut run_tail).is_none() {
                        break;
                    }
                }
                best_lam = ls.best;
            }
        }
    }

    if let Some((r, _, _, _, ct)) = best_lam {
        return (r, total + 1 + ct);
    }
    if sat_cand != cur && sat_cost < base_cost {
        let (r_tail, c_tail) = run_tail(ir, sat_cand);
        return (r_tail, total + 1 + c_tail);
    }
    if cur != root {
        let (r_tail, c_tail) = run_tail(ir, cur);
        return (r_tail, total + c_tail);
    }
    (root, total)
}

/// Top-down specialization driver that safely walks through witness-containing top-level
/// wrappers (e.g., `comp witness::PROOF shrincs_verify`) without ever duplicating witnesses!
fn spec_top_down_witness_safe(
    sctx: &mut SpecCtx<'_>,
    ir: &mut DagIr,
    node: NodeId,
    env: &Arc<PVal>,
    is_root: bool,
) -> NodeId {
    let info = ir.get(node).clone();
    if !info.effects.has_witness && !matches!(info.op, Op::Disconnect(_, _)) {
        return sctx.spec(ir, node, env, &UseMask::None, is_root).0;
    }
    match info.op {
        Op::Comp(l, r) => {
            let l2 = spec_top_down_witness_safe(sctx, ir, l, env, false);
            let mut eval_memo = HashMap::new();
            let out_val = HashMap::new();
            let lv = eval_with_env_shallow(ir, l2, env, &out_val, sctx.jets, &mut eval_memo, 0);
            let r2 = spec_top_down_witness_safe(sctx, ir, r, &lv, false);
            if l2 == l && r2 == r {
                node
            } else {
                inline_comp(ir, l2, r2)
            }
        }
        Op::Pair(l, r) => {
            let l2 = spec_top_down_witness_safe(sctx, ir, l, env, false);
            let r2 = spec_top_down_witness_safe(sctx, ir, r, env, false);
            if l2 == l && r2 == r { node } else { ir.pair(l2, r2) }
        }
        Op::Case(l, r) => {
            let (ab, c_val) = env.split_prod();
            let l2 = spec_top_down_witness_safe(sctx, ir, l, &PVal::pair(PVal::unknown(), c_val.clone()), false);
            let r2 = spec_top_down_witness_safe(sctx, ir, r, &PVal::pair(PVal::unknown(), c_val), false);
            let _ = ab;
            if l2 == l && r2 == r { node } else { ir.case(l2, r2) }
        }
        Op::Take(c) => {
            let c2 = spec_top_down_witness_safe(sctx, ir, c, &env.split_prod().0, false);
            if c2 == c { node } else { ir.take(c2, info.src.as_product().unwrap().1.clone()) }
        }
        Op::Drop(c) => {
            let c2 = spec_top_down_witness_safe(sctx, ir, c, &env.split_prod().1, false);
            if c2 == c { node } else { ir.drop_(info.src.as_product().unwrap().0.clone(), c2) }
        }
        Op::InjL(c) => {
            let c2 = spec_top_down_witness_safe(sctx, ir, c, env, false);
            if c2 == c { node } else { ir.injl(c2, info.tgt.as_sum().unwrap().1.clone()) }
        }
        Op::InjR(c) => {
            let c2 = spec_top_down_witness_safe(sctx, ir, c, env, false);
            if c2 == c { node } else { ir.injr(info.tgt.as_sum().unwrap().0.clone(), c2) }
        }
        Op::AssertL(l, cmr) => {
            let (_, c_val) = env.split_prod();
            let l2 = spec_top_down_witness_safe(sctx, ir, l, &PVal::pair(PVal::unknown(), c_val), false);
            if l2 == l { node } else {
                let (ab, _) = info.src.as_product().unwrap();
                ir.assertl(l2, ab.as_sum().unwrap().1.clone(), cmr)
            }
        }
        Op::AssertR(cmr, r) => {
            let (_, c_val) = env.split_prod();
            let r2 = spec_top_down_witness_safe(sctx, ir, r, &PVal::pair(PVal::unknown(), c_val), false);
            if r2 == r { node } else {
                let (ab, _) = info.src.as_product().unwrap();
                ir.assertr(ab.as_sum().unwrap().0.clone(), cmr, r2)
            }
        }
        _ => node,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use simplicity::FailEntropy;

    fn eval(ir: &DagIr, root: NodeId, inp: &Value) -> Result<Value, String> {
        let redeem = ir.to_redeem(root)?;
        let env = simplicityhl::dummy_env::dummy();
        let mut mac = BitMachine::for_program(&redeem).map_err(|e| e.to_string())?;
        mac.input(inp).map_err(|e| e.to_string())?;
        mac.exec(&redeem, &env).map_err(|e| e.to_string())
    }

    #[test]
    fn partial_const_tuple_folds_branch_preserving_runtime() {
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let mut ir = DagIr::new();
        // Body: `(idx, x) -> if idx / 4 == 0 { x } else { x + 1 (wrap) }`
        let id_in = ir.iden(FinalType::product(u8_ty.clone(), u8_ty.clone()));
        let id_u8 = ir.iden(u8_ty.clone());
        let idx = ir.take(id_u8, u8_ty.clone());
        let x = ir.drop_(u8_ty.clone(), id_u8);
        let c4 = ir.const_word(ir.get(id_in).src.clone(), Value::u8(4).to_word().unwrap());
        let q_in = ir.pair(idx, c4);
        let div_j: Elements = "divide_8".parse().unwrap();
        let div_n = ir.jet(div_j);
        let q = ir.comp(q_in, div_n);
        let iz_j: Elements = "is_zero_8".parse().unwrap();
        let iz_n = ir.jet(iz_j);
        let cond = ir.comp(q, iz_n);
        let case_in = ir.pair(cond, x);
        let arm_src = FinalType::product(FinalType::unit(), u8_ty.clone());
        let arm_l = ir.drop_(FinalType::unit(), id_u8);
        let one = ir.const_word(arm_src, Value::u8(1).to_word().unwrap());
        let add_j: Elements = "add_8".parse().unwrap();
        let add_n = ir.jet(add_j);
        let arm_r_in = ir.pair(arm_l, one);
        let arm_r_sum = ir.comp(arm_r_in, add_n);
        let dr_carry = ir.drop_(FinalType::two_two_n(0).unwrap(), id_u8);
        let arm_r = ir.comp(arm_r_sum, dr_carry);
        let cs = ir.case(arm_l, arm_r);
        let body = ir.comp(case_in, cs);

        // Call site: `(2, x)` — `idx=2` is constant, `x` is runtime!
        let c2 = ir.const_word(u8_ty.clone(), Value::u8(2).to_word().unwrap());
        let x_id = ir.iden(u8_ty.clone());
        let call = ir.pair(c2, x_id);
        let orig = ir.comp(call, body);

        let (opt, ch) = run_const_prop(&mut ir, orig, ConstFoldMode::SubExpr);
        assert!(ch > 0, "expected partial constant specialization to fire");
        assert!(cost_of(&ir, opt) < cost_of(&ir, orig));
        for xv in [0u8, 1, 7, 42, 255] {
            let inp = Value::u8(xv);
            assert_eq!(eval(&ir, orig, &inp).unwrap(), eval(&ir, opt, &inp).unwrap());
            // `divide_8(2, 4) == 0`, `is_zero_8(0) == true (InjR)`, so `arm_r` returns `x + 1 (mod 256)`.
            assert_eq!(eval(&ir, opt, &inp).unwrap(), Value::u8(xv.wrapping_add(1)));
        }
    }

    #[test]
    fn never_duplicates_witness() {
        let u = FinalType::unit();
        let bit = FinalType::two_two_n(0).unwrap();
        let mut ir = DagIr::new();
        let w = ir.witness(u.clone(), Value::u1(1));
        let id_b = ir.iden(bit.clone());
        let c = ir.comp(w, id_b);
        let p = ir.pair(c, c);
        let (opt, _) = run_const_prop(&mut ir, p, ConstFoldMode::SubExpr);
        let orig_wits = ir.post_order(p).into_iter().filter(|&n| matches!(ir.get(n).op, Op::Witness { .. })).count();
        let opt_wits = ir.post_order(opt).into_iter().filter(|&n| matches!(ir.get(n).op, Op::Witness { .. })).count();
        assert_eq!(orig_wits, opt_wits);
    }

    #[test]
    fn never_drops_may_fail() {
        let u = FinalType::unit();
        let mut ir = DagIr::new();
        let f = ir.fail(u.clone(), u.clone(), FailEntropy::ZERO);
        let ok = ir.unit(u.clone());
        let p = ir.pair(f, ok);
        let id_u = ir.iden(u.clone());
        let dr = ir.drop_(u.clone(), id_u);
        let root = ir.comp(p, dr);
        let (opt, _) = run_const_prop(&mut ir, root, ConstFoldMode::SubExpr);
        assert!(eval(&ir, opt, &Value::unit()).is_err());
    }

    #[test]
    fn u2_domain2_exhaustion_drops_4th_arm() {
        let u = FinalType::unit();
        let b = FinalType::two_two_n(0).unwrap();
        let u2 = FinalType::two_two_n(1).unwrap();
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let mut ir = DagIr::new();

        // Build `is_eq(n, c) = comp (pair (zext_u2 n) c) eq_8` using `<(u4, (u2, u2))>::into((0, (0, n)))`
        let make_eq_u2 = |ir: &mut DagIr, n_node: NodeId, c: u8| -> NodeId {
            let src = ir.get(n_node).src.clone();
            let z2 = ir.const_word(src.clone(), Value::u2(0).to_word().unwrap());
            let z4 = ir.const_word(src.clone(), Value::u4(0).to_word().unwrap());
            let lo4 = ir.pair(z2, n_node);
            let zn = ir.pair(z4, lo4);
            let cw = ir.const_word(src, Value::u8(c).to_word().unwrap());
            let pr = ir.pair(zn, cw);
            let eq: Elements = "eq_8".parse().unwrap();
            let eq_n = ir.jet(eq);
            ir.comp(pr, eq_n)
        };

        // Nested 4-step exit ladder over `n : u2`:
        // if n == 0 { 10 } else if n == 1 { 20 } else if n == 2 { 30 } else if n == 3 { 40 } else { 99 }
        let mk_ret = |ir: &mut DagIr, src: Arc<FinalType>, v: u8| -> NodeId {
            ir.const_word(src, Value::u8(v).to_word().unwrap())
        };
        let arm_src = FinalType::product(u.clone(), u2.clone());
        let id_u2 = ir.iden(u2.clone());
        let n_in_arm = ir.drop_(u.clone(), id_u2);

        let fallback = mk_ret(&mut ir, arm_src.clone(), 99);
        let r3 = mk_ret(&mut ir, arm_src.clone(), 40);
        let c3 = make_eq_u2(&mut ir, n_in_arm, 3);
        let p3 = ir.pair(c3, n_in_arm);
        let k3 = ir.case(fallback, r3);
        let step3 = ir.comp(p3, k3);

        let r2 = mk_ret(&mut ir, arm_src.clone(), 30);
        let c2 = make_eq_u2(&mut ir, n_in_arm, 2);
        let p2 = ir.pair(c2, n_in_arm);
        let k2 = ir.case(step3, r2);
        let step2 = ir.comp(p2, k2);

        let r1 = mk_ret(&mut ir, arm_src.clone(), 20);
        let c1 = make_eq_u2(&mut ir, n_in_arm, 1);
        let p1 = ir.pair(c1, n_in_arm);
        let k1 = ir.case(step2, r1);
        let step1 = ir.comp(p1, k1);

        let r0 = mk_ret(&mut ir, u2.clone(), 10);
        let r0_arm = mk_ret(&mut ir, arm_src.clone(), 10);
        let _ = (r0, b);
        let c0 = make_eq_u2(&mut ir, id_u2, 0);
        let p0 = ir.pair(c0, id_u2);
        let k0 = ir.case(step1, r0_arm);
        let root = ir.comp(p0, k0);

        let (opt, ch) = run_const_prop(&mut ir, root, ConstFoldMode::SubExpr);
        assert!(ch > 0, "expected u2 exhaustion to fire");
        assert!(cost_of(&ir, opt) < cost_of(&ir, root));
        for v in 0u8..4 {
            let inp = Value::u2(v);
            assert_eq!(eval(&ir, root, &inp).unwrap(), eval(&ir, opt, &inp).unwrap());
            assert_eq!(eval(&ir, opt, &inp).unwrap(), Value::u8((v + 1) * 10));
        }
        let _ = u8_ty;
    }

    #[test]
    fn value_aware_all8_keeps_shared_tree() {
        let mut ir = DagIr::new();
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let id_u8 = ir.iden(u8_ty.clone());
        let all8: Elements = "all_8".parse().unwrap();
        let all8_n = ir.jet(all8);
        let body = ir.comp(id_u8, all8_n);
        let mut jets = JetEvalCache::new();
        let mut evm = HashMap::new();
        let mut mm = HashMap::new();
        // `byte = 0x7F` has MSB = 0, so `all_8` only depends on MSB (`Take^3`)!
        let v7f = PVal::from_word(&Value::u8(0x7F).to_word().unwrap());
        let mut uctx = UsefulMaskCtx {
            jets: &mut jets,
            eval_memo: &mut evm,
            memo: &mut mm,
        };
        let m = compute_useful_mask_unified(&ir, body, Some(&v7f), &UseMask::All, &mut uctx);
        assert_eq!(m, UseMask::from_path(&[false, false, false]));
        let v00 = PVal::from_word(&Value::u8(0x00).to_word().unwrap());
        assert_eq!(m.apply(&v00), m.apply(&v7f));
    }

    #[test]
    fn nested_array_fold_collapses_dead_halves() {
        // Synthetic N=4 nested lookup: for pos in 0..4, iterate idx in 0..4 returning a[pos].
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let arr_ty = FinalType::product(
            FinalType::product(u8_ty.clone(), u8_ty.clone()),
            FinalType::product(u8_ty.clone(), u8_ty.clone()),
        );
        let mut ir = DagIr::new();
        let id_arr = ir.iden(arr_ty.clone());
        let id_u8 = ir.iden(u8_ty.clone());

        let build_iter = |ir: &mut DagIr, el_sel: NodeId, pos_val: u8| -> NodeId {
            let ctx_ty = FinalType::product(u8_ty.clone(), u8_ty.clone()); // (idx, acc)
            let src = FinalType::product(arr_ty.clone(), ctx_ty);
            let a_sel = ir.take(el_sel, FinalType::product(u8_ty.clone(), u8_ty.clone()));
            let idx_t = ir.take(id_u8, u8_ty.clone());
            let idx_sel = ir.drop_(arr_ty.clone(), idx_t);
            let acc_d = ir.drop_(u8_ty.clone(), id_u8);
            let acc_sel = ir.drop_(arr_ty.clone(), acc_d);
            let pos_c = ir.const_word(src.clone(), Value::u8(pos_val).to_word().unwrap());
            let eq: Elements = "eq_8".parse().unwrap();
            let eq_n = ir.jet(eq);
            let eq_in = ir.pair(idx_sel, pos_c);
            let cond = ir.comp(eq_in, eq_n);
            let add: Elements = "add_8".parse().unwrap();
            let add_n = ir.jet(add);
            let one = ir.const_word(src.clone(), Value::u8(1).to_word().unwrap());
            let add_in = ir.pair(idx_sel, one);
            let add_out = ir.comp(add_in, add_n);
            let dr_c = ir.drop_(FinalType::two_two_n(0).unwrap(), id_u8);
            let next_idx = ir.comp(add_out, dr_c);
            let a_acc = ir.pair(a_sel, acc_sel);
            let case_in = ir.pair(cond, a_acc);
            let dr_acc = ir.drop_(u8_ty.clone(), id_u8);
            let c_l = ir.drop_(FinalType::unit(), dr_acc);
            let tk_a = ir.take(id_u8, u8_ty.clone());
            let c_r = ir.drop_(FinalType::unit(), tk_a);
            let cs = ir.case(c_l, c_r);
            let picked = ir.comp(case_in, cs);
            ir.pair(next_idx, picked)
        };

        let run_for_pos = |ir: &mut DagIr, pos_val: u8| -> NodeId {
            let p16 = FinalType::product(u8_ty.clone(), u8_ty.clone());
            let t0 = ir.take(id_u8, u8_ty.clone());
            let d0 = ir.drop_(u8_ty.clone(), id_u8);
            let sels = [
                ir.take(t0, p16.clone()),
                ir.take(d0, p16.clone()),
                ir.drop_(p16.clone(), t0),
                ir.drop_(p16.clone(), d0),
            ];
            let z0 = ir.const_word(arr_ty.clone(), Value::u8(0).to_word().unwrap());
            let mut cur_ctx = ir.pair(z0, z0);
            for s in sels {
                let step = build_iter(ir, s, pos_val);
                let step_in = ir.pair(id_arr, cur_ctx);
                cur_ctx = ir.comp(step_in, step);
            }
            let dr_res = ir.drop_(u8_ty.clone(), id_u8);
            ir.comp(cur_ctx, dr_res)
        };

        let r0 = run_for_pos(&mut ir, 0);
        let r1 = run_for_pos(&mut ir, 1);
        let r2 = run_for_pos(&mut ir, 2);
        let r3 = run_for_pos(&mut ir, 3);
        let p01 = ir.pair(r0, r1);
        let p23 = ir.pair(r2, r3);
        let root = ir.pair(p01, p23);

        let (opt, ch) = run_const_prop(&mut ir, root, ConstFoldMode::SubExpr);
        assert!(ch > 0);
        // After const_prop + algebraic + env_narrow, all dead arms vanish completely!
        let mut opt2 = opt;
        for _ in 0..4 {
            opt2 = crate::passes::algebraic::run_algebraic_once(&mut ir, opt2).0;
            opt2 = crate::passes::env_narrow::run_env_narrow(&mut ir, opt2).0;
        }
        assert!(
            cost_of(&ir, opt2) * 2 < cost_of(&ir, root),
            "expected >2x collapse, got {} -> {} (opt2={})",
            cost_of(&ir, root),
            cost_of(&ir, opt),
            cost_of(&ir, opt2)
        );
        let inp = Value::product(
            Value::product(Value::u8(11), Value::u8(22)),
            Value::product(Value::u8(33), Value::u8(44)),
        );
        assert_eq!(eval(&ir, root, &inp).unwrap(), eval(&ir, opt2, &inp).unwrap());
    }

    #[test]
    fn refine_env_drop_unknown_never_leaks_to_outer() {
        // Outer input: `(u256, (bool, u8))`. Inner body drops `u256`, branches on `bool`,
        // returning `InjL(unit)` when `bool == false` and `InjR(unit)` when `bool == true`.
        // Under `Unknown` outer env, `refine_env_on_sum` MUST keep the left `u256` slot `Unknown`
        // (never leak inner `bool` refinement onto `u256`!).
        let u256_ty = FinalType::two_two_n(8).unwrap();
        let bit_ty = FinalType::two_two_n(0).unwrap();
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let u_ty = FinalType::unit();
        let inner_ty = FinalType::product(bit_ty.clone(), u8_ty.clone());

        let mut ir = DagIr::new();
        let id_b = ir.iden(bit_ty.clone());
        let id_inner = ir.iden(inner_ty.clone());
        let sel_b = ir.take(id_b, u8_ty);
        let p = ir.pair(sel_b, id_inner);
        let arm_src = FinalType::product(u_ty.clone(), inner_ty);
        let uu = ir.unit(arm_src);
        let il = ir.injl(uu, u_ty.clone());
        let ir_n = ir.injr(u_ty, uu);
        let case_n = ir.case(il, ir_n);
        let body = ir.comp(p, case_n);
        let wrapped = ir.drop_(u256_ty, body);

        let mut jets = JetEvalCache::new();
        let (el, er) = refine_env_on_sum(&ir, wrapped, &PVal::unknown(), &mut jets, 0);
        // Left slot (`u256`) must remain `Unknown` in both branches!
        assert!(matches!(*el.split_prod().0, PVal::Unknown), "el left leaked: {el:?}");
        assert!(matches!(*er.split_prod().0, PVal::Unknown), "er left leaked: {er:?}");
        // Right slot (`(bool, u8)`) refines only its `bool` component!
        assert_eq!(el.split_prod().1.split_prod().0.as_sum_branch().map(|(b, _)| b), Some(false));
        assert_eq!(er.split_prod().1.split_prod().0.as_sum_branch().map(|(b, _)| b), Some(true));
        assert!(matches!(*el.split_prod().1.split_prod().1, PVal::Unknown));
        assert!(matches!(*er.split_prod().1.split_prod().1, PVal::Unknown));
    }

    #[test]
    fn domain2_never_corrupts_bool_u8_pair() {
        // `Pair(bit(false), Unknown)` represents `(bool, u8)`, NOT `u2`!
        let a = PVal::pair(PVal::bit(false), PVal::unknown());
        let b = PVal::pair(PVal::unknown(), PVal::bit(true));
        let met = PVal::meet(&a, &b);
        assert!(
            matches!(*met, PVal::Unknown),
            "meet of (false, Unknown) and (Unknown, true) must be Unknown, got {met:?}"
        );
        // Refining a bit inside the right `u8` child must never produce `Domain2(_)`.
        let ref_a = PVal::refine_bit(&a, &[true, false], true);
        assert!(
            matches!(*ref_a, PVal::Pair(_, _)) && !matches!(*ref_a, PVal::Domain2(_)),
            "refine_bit on (bool, u8) path must stay Pair, got {ref_a:?}"
        );
        // Refining `path = &[true]` on `(bool, bool)` coalesces to exact `Word(1, [false, true])`, not `Domain2`.
        let ref_u2 = PVal::refine_bit(&a, &[true], true);
        assert!(
            matches!(*ref_u2, PVal::Word(1, _)),
            "refine_bit on (bool, bool) must yield Word(1, _), got {ref_u2:?}"
        );
        let inter = PVal::intersect(&a, &b);
        assert!(
            matches!(*inter, PVal::Word(1, _)) || matches!(*inter, PVal::Pair(_, _)),
            "intersect must never collapse into Domain2, got {inter:?}"
        );
        assert!(!matches!(*inter, PVal::Domain2(_)));
        let pneq_a = PVal::pair(PVal::bit(false), PVal::unknown());
        let pneq_b = PVal::pair(PVal::unknown(), PVal::bit(true));
        assert!(
            !pneq_a.provably_neq(&pneq_b),
            "non-Domain2 Pair values must not trigger Domain2 mask inequality"
        );
    }

    #[test]
    fn inline_comp_splits_nested_const_pairs() {
        let mut ir = DagIr::new();
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let u32_ty = FinalType::two_two_n(5).unwrap();
        let src_ty = FinalType::product(u32_ty.clone(), u8_ty.clone());

        let id_u32 = ir.iden(u32_ty.clone());
        let el = ir.take(id_u32, u8_ty.clone());
        let id_u8 = ir.iden(u8_ty.clone());
        let ctx = ir.drop_(u32_ty.clone(), id_u8);
        let lhs = ir.pair(el, ctx);

        let ca = ir.const_word(src_ty.clone(), Value::u8(7).to_word().unwrap());
        let cb = ir.const_word(src_ty.clone(), Value::u8(9).to_word().unwrap());
        let dr = ir.drop_(u32_ty, id_u8);
        let inner = ir.pair(cb, dr);
        let rhs = ir.pair(ca, inner);

        let orig = ir.comp(lhs, rhs);
        let opt = inline_comp(&mut ir, lhs, rhs);
        assert!(
            matches!(ir.get(opt).op, Op::Pair(_, _)),
            "expected inline_comp to eliminate outer Comp into Pair"
        );
        assert!(cost_of(&ir, opt) < cost_of(&ir, orig));

        let orig_r = ir.to_redeem(orig).unwrap();
        let opt_r = ir.to_redeem(opt).unwrap();
        let env = simplicityhl::dummy_env::dummy();
        let inp = Value::product(Value::u32(0xdead_beef), Value::u8(42));
        let mut m1 = simplicity::bit_machine::BitMachine::for_program(&orig_r).unwrap();
        m1.input(&inp).unwrap();
        let mut m2 = simplicity::bit_machine::BitMachine::for_program(&opt_r).unwrap();
        m2.input(&inp).unwrap();
        assert_eq!(m1.exec(&orig_r, &env).unwrap(), m2.exec(&opt_r, &env).unwrap());
    }

    #[test]
    fn lambda_pruning_keeps_high_roi_and_reverts_low_roi() {
        // Two sequential sub-expressions specialized from shared original nodes:
        // - low_roi: non-const Jet expr saving ~600 mWU for ~9 B -> ROI ~67 mWU/B
        // - high_roi: non-const Jet expr saving ~1,800+ mWU for ~9 B -> ROI ~200+ mWU/B
        let u8_ty = FinalType::two_two_n(3).unwrap();
        let u256_ty = FinalType::two_two_n(8).unwrap();
        let src_ty = FinalType::product(u8_ty.clone(), u256_ty.clone());
        let mut ir = DagIr::new();

        let id_u8 = ir.iden(u8_ty.clone());
        let id_256 = ir.iden(u256_ty.clone());
        let sel_u8 = ir.take(id_u8, u256_ty.clone());
        let sel_256 = ir.drop_(u8_ty.clone(), id_256);

        let w1 = ir.const_word(src_ty.clone(), Value::u8(1).to_word().unwrap());
        let w2 = ir.const_word(src_ty.clone(), Value::u8(2).to_word().unwrap());
        let w4 = ir.const_word(src_ty.clone(), Value::u8(4).to_word().unwrap());
        let w8 = ir.const_word(src_ty.clone(), Value::u8(8).to_word().unwrap());
        let add8: Elements = "add_8".parse().unwrap();
        let add8_n = ir.jet(add8);
        let and8: Elements = "and_8".parse().unwrap();
        let and8_n = ir.jet(and8);
        let or8: Elements = "or_8".parse().unwrap();
        let or8_n = ir.jet(or8);
        let drop_carry8 = ir.drop_(FinalType::two_two_n(0).unwrap(), id_u8);

        // orig_low computes (1 + 2) + 1 = 4; spec_low computes (sel_u8 & 4) = 4 on input (5, _).
        let p_low_1 = ir.pair(w1, w2);
        let s_low_1 = ir.comp(p_low_1, add8_n);
        let v_three = ir.comp(s_low_1, drop_carry8);
        let p_low_2 = ir.pair(v_three, w1);
        let s_low_2 = ir.comp(p_low_2, add8_n);
        let orig_low = ir.comp(s_low_2, drop_carry8);
        let p_low_spec = ir.pair(sel_u8, w4);
        let spec_low = ir.comp(p_low_spec, and8_n);

        // orig_high computes eq_256 + case returning 9; spec_high computes (8 | 1) = 9.
        let eq256: Elements = "eq_256".parse().unwrap();
        let eq256_n = ir.jet(eq256);
        let p_high = ir.pair(sel_256, sel_256);
        let cmp_high = ir.comp(p_high, eq256_n);
        let u1_ty = FinalType::two_two_n(0).unwrap();
        let unit_ty = FinalType::unit();
        let id_u1 = ir.iden(u1_ty.clone());
        let u_p = ir.unit(u1_ty.clone());
        let p_unit = ir.pair(id_u1, u_p);
        let w_high = ir.const_word(unit_ty.clone(), Value::u8(9).to_word().unwrap());
        let uu_ty = FinalType::product(unit_ty.clone(), unit_ty.clone());
        let u_uu = ir.unit(uu_ty);
        let arm_h = ir.comp(u_uu, w_high);
        let case_h = ir.case(arm_h, arm_h);
        let cmp_u = ir.comp(cmp_high, p_unit);
        let orig_high = ir.comp(cmp_u, case_h);
        let p_high_spec = ir.pair(w8, w1);
        let spec_high = ir.comp(p_high_spec, or8_n);

        let orig_root = ir.pair(orig_low, orig_high);
        let sat_root = ir.pair(spec_low, spec_high);
        let base_nodes: HashSet<NodeId> = ir.post_order(orig_root).into_iter().collect();
        let mut orig_map: HashMap<NodeId, Option<NodeId>> = HashMap::new();
        orig_map.insert(spec_low, Some(orig_low));
        orig_map.insert(spec_high, Some(orig_high));

        assert!(!is_pure_wiring_or_const(&ir, spec_low));
        assert!(!is_pure_wiring_or_const(&ir, spec_high));

        let expected_mid = ir.pair(orig_low, spec_high);
        let pruned_mid = prune_sat_by_lambda(&mut ir, orig_root, sat_root, &base_nodes, &orig_map, 0, 120.0);
        let pruned_hi = prune_sat_by_lambda(&mut ir, orig_root, sat_root, &base_nodes, &orig_map, 0, 1_000_000.0);

        assert_eq!(pruned_hi, orig_root);
        assert_eq!(
            prune_sat_by_lambda(&mut ir, orig_root, sat_root, &base_nodes, &orig_map, 0, 0.0),
            sat_root
        );
        assert_ne!(pruned_mid, orig_root);
        assert_ne!(pruned_mid, sat_root);
        assert_eq!(pruned_mid, expected_mid);

        let inp = Value::product(Value::u8(5), Value::u256([0x42; 32]));
        let r_orig = ir.to_redeem(orig_root).unwrap();
        let r_mid = ir.to_redeem(pruned_mid).unwrap();
        let env = simplicityhl::dummy_env::dummy();
        let mut m1 = simplicity::bit_machine::BitMachine::for_program(&r_orig).unwrap();
        m1.input(&inp).unwrap();
        let mut m2 = simplicity::bit_machine::BitMachine::for_program(&r_mid).unwrap();
        m2.input(&inp).unwrap();
        assert_eq!(m1.exec(&r_orig, &env).unwrap(), m2.exec(&r_mid, &env).unwrap());
    }
}
