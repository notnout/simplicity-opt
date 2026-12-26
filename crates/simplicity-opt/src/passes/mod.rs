pub mod algebraic;
pub mod const_fold;
pub mod const_prop;
pub mod egraph;
pub mod env_narrow;
pub mod frame_opt;
pub mod jet_opt;
pub mod loop_opt;
pub mod outline_opt;
pub mod size_opt;
pub mod wiring_inline;

use std::collections::HashMap;

use crate::ir::{DagIr, NodeId, Op};
use const_fold::ConstFoldMode;

#[derive(Clone, Debug)]
pub struct OptConfig {
    pub enable_env_narrow: bool,
    pub enable_algebraic: bool,
    pub enable_wiring_inline: bool,
    pub enable_jet_opt: bool,
    pub enable_const_prop: bool,
    pub enable_frame_opt: bool,
    pub enable_egraph: bool,
    pub enable_loop_opt: bool,
    pub enable_const_fold: bool,
    pub const_fold_mode: ConstFoldMode,
    pub max_iters: usize,
}

impl Default for OptConfig {
    fn default() -> Self {
        Self {
            enable_env_narrow: true,
            enable_algebraic: true,
            enable_wiring_inline: true,
            enable_jet_opt: true,
            enable_const_prop: true,
            enable_frame_opt: true,
            enable_egraph: true,
            enable_loop_opt: true,
            enable_const_fold: true,
            const_fold_mode: ConstFoldMode::SubExpr,
            max_iters: 16,
        }
    }
}

fn run_fast_fixpoint(ir: &mut DagIr, mut root: NodeId, cfg: &OptConfig, rounds: usize) -> (NodeId, usize) {
    let mut total = 0usize;
    for _ in 0..rounds {
        let mut ic = 0usize;
        if cfg.enable_algebraic {
            let (r, c) = algebraic::run_algebraic_once(ir, root);
            root = r;
            ic += c;
        }
        if cfg.enable_jet_opt {
            let (r, c) = jet_opt::run_jet_opt(ir, root);
            root = r;
            ic += c;
        }
        if cfg.enable_wiring_inline {
            let (r, c) = wiring_inline::run_wiring_inline(ir, root);
            root = r;
            ic += c;
        }
        if cfg.enable_env_narrow {
            let (r, c) = env_narrow::run_env_narrow(ir, root);
            root = r;
            ic += c;
        }
        if cfg.enable_const_fold {
            let (r, c) = const_fold::run_const_fold(ir, root, cfg.const_fold_mode);
            root = r;
            ic += c;
        }
        if cfg.enable_const_prop {
            let before_c = ir_cost(ir, root);
            let (r, c) = const_prop::run_const_prop_global(ir, root, cfg.const_fold_mode);
            if c > 0 {
                let mut r2 = r;
                if cfg.enable_const_fold {
                    r2 = const_fold::run_const_fold(ir, r2, cfg.const_fold_mode).0;
                }
                if cfg.enable_algebraic {
                    r2 = algebraic::run_algebraic_once(ir, r2).0;
                }
                if cfg.enable_env_narrow {
                    r2 = env_narrow::run_env_narrow(ir, r2).0;
                }
                let after_c = ir_cost(ir, r2);
                if after_c <= before_c {
                    root = r2;
                    ic += c;
                }
            }
        }
        total += ic;
        if ic == 0 {
            break;
        }
    }
    (root, total)
}

pub(crate) fn ir_cost(ir: &DagIr, id: NodeId) -> u32 {
    ir.get(id)
        .bounds
        .cost
        .to_string()
        .parse::<u32>()
        .unwrap_or(u32::MAX)
}

#[inline]
pub(crate) fn ty_eq(a: &simplicity::types::Final, b: &simplicity::types::Final) -> bool {
    a == b
}

pub(crate) fn est_tx_wu(cost_mwu: u32, prog_bytes: usize, wit_bytes: usize) -> usize {
    let cost_wu = (cost_mwu as usize).div_ceil(1000);
    let size_wu = prog_bytes + wit_bytes + 74;
    size_wu.max(cost_wu.saturating_sub(50))
}

fn static_wit_bits(ty: &simplicity::types::Final) -> usize {
    if ty.is_unit() {
        0
    } else if let Some((l, r)) = ty.as_product() {
        static_wit_bits(l) + static_wit_bits(r)
    } else if let Some((l, r)) = ty.as_sum() {
        1 + (static_wit_bits(l) + static_wit_bits(r)) / 2
    } else {
        0
    }
}

fn static_wit_bytes(ir: &DagIr, root: NodeId) -> usize {
    let bits: usize = ir
        .post_order(root)
        .into_iter()
        .filter_map(|u| match ir.get(u).op {
            Op::Witness { .. } => Some(static_wit_bits(&ir.get(u).tgt)),
            _ => None,
        })
        .sum();
    bits.div_ceil(8)
}

pub(crate) fn est_bytes(ir: &DagIr, id: NodeId) -> Option<(usize, usize)> {
    let redeem = ir.to_redeem(id).ok()?;
    let (p_bits, _w_bits) = crate::cost::encoded_bit_lengths(&redeem);
    Some((p_bits.div_ceil(8), static_wit_bytes(ir, id)))
}

pub(crate) fn is_size_bound(ir: &DagIr, id: NodeId) -> bool {
    let c_root = ir_cost(ir, id);
    est_bytes(ir, id).is_some_and(|(pb, wb)| {
        let cost_wu = (c_root as usize).div_ceil(1000);
        let size_wu = pb + wb + 74;
        cost_wu.saturating_sub(50) <= size_wu
    })
}

/// Liquid `tx_weight_wu`-aware non-regression guard.
/// Prevents `const_prop` / `loop_opt` from over-unrolling past the `cost == size` crossover!
fn accept_if_better_wu(ir: &DagIr, before: NodeId, after: NodeId) -> NodeId {
    if before == after {
        return before;
    }
    let cb = ir_cost(ir, before);
    let ca = ir_cost(ir, after);
    if ca > cb {
        return before;
    }
    let nb = ir.post_order(before).len();
    let na = ir.post_order(after).len();
    // Fast path: didn't grow DAG node count and cost strictly improved (or equal with fewer nodes).
    if na <= nb && (ca < cb || na < nb) {
        return after;
    }
    // Slow path (only when node count grew): check exact wire `(prog_bytes, wit_bytes)` vs `est_tx_wu`.
    if let (Some((bb, wb_wit)), Some((ba, wa_wit))) = (est_bytes(ir, before), est_bytes(ir, after)) {
        if ba <= bb && ca < cb {
            return after;
        }
        let wb = est_tx_wu(cb, bb, wb_wit);
        let wa = est_tx_wu(ca, ba, wa_wit);
        if wa < wb || (wa == wb && ca < cb) || (wa == wb && ca == cb && ba < bb) {
            return after;
        }
    }
    before
}

pub(crate) fn node_own_bytes(ir: &DagIr, id: NodeId) -> usize {
    match &ir.get(id).op {
        Op::Word(w) => 2 + (1usize << w.n()).div_ceil(8),
        Op::AssertL(_, _) | Op::AssertR(_, _) => 33,
        Op::Jet(_) => 3,
        _ => 2,
    }
}

/// First-principles expected pruned `(cost_mwu, prog_bytes, wit_bytes)` estimate.
/// Accounts for single-execution `Case(l, r)` pruning (`Hidden(cmr)` replacing the untaken arm):
/// - expected cost saving `|cost(l) - cost(r)| / 2` propagated bottom-up;
/// - expected deduplicated `Hidden(cmr)` byte cost minus half of exclusively-owned arm bytes.
pub(crate) fn est_pruned_metrics(ir: &DagIr, root: NodeId) -> Option<(u32, usize, usize)> {
    let (prog_bytes, wit_bytes) = est_bytes(ir, root)?;
    let raw_cost = ir_cost(ir, root);
    if wit_bytes == 0 {
        return Some((raw_cost, prog_bytes, 0));
    }

    let order = ir.post_order(root);
    let mut paths: HashMap<NodeId, u8> = HashMap::with_capacity(order.len());
    paths.insert(root, 1);
    for &u in order.iter().rev() {
        let p = paths.get(&u).copied().unwrap_or(0);
        let add = |m: &mut HashMap<NodeId, u8>, c: NodeId| {
            let e = m.entry(c).or_insert(0);
            *e = (*e).saturating_add(p).min(2);
        };
        match ir.get(u).op {
            Op::Take(c) | Op::Drop(c) | Op::InjL(c) | Op::InjR(c) | Op::AssertL(c, _)
            | Op::AssertR(_, c) => add(&mut paths, c),
            Op::Pair(l, r) | Op::Comp(l, r) | Op::Disconnect(l, r) => {
                add(&mut paths, l);
                add(&mut paths, r);
            }
            Op::Case(l, r) => {
                add(&mut paths, l);
                if r != l {
                    add(&mut paths, r);
                }
            }
            Op::Iden | Op::Unit | Op::Witness { .. } | Op::Fail(_) | Op::Jet(_) | Op::Word(_) => {}
        }
    }

    let single_cases: Vec<(NodeId, NodeId)> = order
        .iter()
        .filter_map(|&u| {
            if paths.get(&u).copied().unwrap_or(0) == 1 {
                if let Op::Case(l, r) = ir.get(u).op {
                    return Some((l, r));
                }
            }
            None
        })
        .collect();
    if single_cases.is_empty() {
        return Some((raw_cost, prog_bytes, wit_bytes));
    }

    let mut saved: HashMap<NodeId, u64> = HashMap::with_capacity(order.len());
    for &u in &order {
        let s = match ir.get(u).op {
            Op::Take(c) | Op::Drop(c) | Op::InjL(c) | Op::InjR(c) | Op::AssertL(c, _)
            | Op::AssertR(_, c) => saved.get(&c).copied().unwrap_or(0),
            Op::Pair(l, r) | Op::Comp(l, r) | Op::Disconnect(l, r) => {
                saved.get(&l).copied().unwrap_or(0) + saved.get(&r).copied().unwrap_or(0)
            }
            Op::Case(l, r) => {
                let cl_orig = ir_cost(ir, l) as u64;
                let cr_orig = ir_cost(ir, r) as u64;
                let cl = cl_orig.saturating_sub(saved.get(&l).copied().unwrap_or(0));
                let cr = cr_orig.saturating_sub(saved.get(&r).copied().unwrap_or(0));
                let orig_max = cl_orig.max(cr_orig);
                let new_branch = if paths.get(&u).copied().unwrap_or(0) == 1 {
                    (cl + cr) / 2
                } else {
                    cl.max(cr)
                };
                orig_max.saturating_sub(new_branch)
            }
            Op::Iden | Op::Unit | Op::Witness { .. } | Op::Fail(_) | Op::Jet(_) | Op::Word(_) => 0,
        };
        saved.insert(u, s);
    }
    let exp_cost_mwu = (raw_cost as u64).saturating_sub(saved.get(&root).copied().unwrap_or(0)) as u32;

    let mut dead_prob: HashMap<NodeId, f64> = HashMap::with_capacity(order.len());
    dead_prob.insert(root, 0.0);
    for &u in order.iter().rev() {
        let p = 1.0 - dead_prob.get(&u).copied().unwrap_or(1.0);
        let reach = |m: &mut HashMap<NodeId, f64>, c: NodeId, ep: f64| {
            *m.entry(c).or_insert(1.0) *= (1.0 - ep).clamp(0.0, 1.0);
        };
        match ir.get(u).op {
            Op::Take(c) | Op::Drop(c) | Op::InjL(c) | Op::InjR(c) | Op::AssertL(c, _)
            | Op::AssertR(_, c) => reach(&mut dead_prob, c, p),
            Op::Pair(l, r) | Op::Comp(l, r) | Op::Disconnect(l, r) => {
                reach(&mut dead_prob, l, p);
                if r != l {
                    reach(&mut dead_prob, r, p);
                }
            }
            Op::Case(l, r) => {
                if paths.get(&u).copied().unwrap_or(0) == 1 {
                    if l == r {
                        reach(&mut dead_prob, l, p);
                    } else {
                        reach(&mut dead_prob, l, 0.5 * p);
                        reach(&mut dead_prob, r, 0.5 * p);
                    }
                } else {
                    reach(&mut dead_prob, l, p);
                    if r != l {
                        reach(&mut dead_prob, r, p);
                    }
                }
            }
            Op::Iden | Op::Unit | Op::Witness { .. } | Op::Fail(_) | Op::Jet(_) | Op::Word(_) => {}
        }
    }

    #[derive(Hash, PartialEq, Eq)]
    enum CmrKey {
        Iden,
        Unit,
        Witness,
        Fail(simplicity::FailEntropy),
        Jet(simplicity::jet::Elements),
        Word(Vec<bool>),
        Take(u32),
        Drop(u32),
        InjL(u32),
        InjR(u32),
        Comp(u32, u32),
        Pair(u32, u32),
        Case(u32, u32),
        Disconnect(u32, u32),
        AssertL(u32, simplicity::Cmr),
        AssertR(simplicity::Cmr, u32),
    }

    let mut cmr_intern: HashMap<CmrKey, u32> = HashMap::with_capacity(order.len());
    let mut cmr_id: HashMap<NodeId, u32> = HashMap::with_capacity(order.len());
    for &u in &order {
        let key = match &ir.get(u).op {
            Op::Iden => CmrKey::Iden,
            Op::Unit => CmrKey::Unit,
            Op::Witness { .. } => CmrKey::Witness,
            Op::Fail(e) => CmrKey::Fail(*e),
            Op::Jet(j) => CmrKey::Jet(*j),
            Op::Word(w) => CmrKey::Word(w.iter().collect()),
            Op::Take(c) => CmrKey::Take(cmr_id[c]),
            Op::Drop(c) => CmrKey::Drop(cmr_id[c]),
            Op::InjL(c) => CmrKey::InjL(cmr_id[c]),
            Op::InjR(c) => CmrKey::InjR(cmr_id[c]),
            Op::Comp(l, r) => CmrKey::Comp(cmr_id[l], cmr_id[r]),
            Op::Pair(l, r) => CmrKey::Pair(cmr_id[l], cmr_id[r]),
            Op::Case(l, r) => CmrKey::Case(cmr_id[l], cmr_id[r]),
            Op::Disconnect(l, r) => CmrKey::Disconnect(cmr_id[l], cmr_id[r]),
            Op::AssertL(c, h) => CmrKey::AssertL(cmr_id[c], *h),
            Op::AssertR(h, c) => CmrKey::AssertR(*h, cmr_id[c]),
        };
        let next = cmr_intern.len() as u32;
        let cid = *cmr_intern.entry(key).or_insert(next);
        cmr_id.insert(u, cid);
    }

    let mut hidden_not_emitted: HashMap<u32, f64> = HashMap::new();
    for &u in &order {
        if paths.get(&u).copied().unwrap_or(0) == 1 {
            if let Op::Case(l, r) = ir.get(u).op {
                let p_u = 1.0 - dead_prob.get(&u).copied().unwrap_or(1.0);
                let kl = cmr_id[&l];
                let kr = cmr_id[&r];
                if kl == kr {
                    *hidden_not_emitted.entry(kl).or_insert(1.0) *= (1.0 - p_u).clamp(0.0, 1.0);
                } else {
                    *hidden_not_emitted.entry(kl).or_insert(1.0) *=
                        (1.0 - 0.5 * p_u).clamp(0.0, 1.0);
                    *hidden_not_emitted.entry(kr).or_insert(1.0) *=
                        (1.0 - 0.5 * p_u).clamp(0.0, 1.0);
                }
            }
        }
    }
    let added_hidden_bytes: f64 = hidden_not_emitted.values().map(|&np| 32.0 * (1.0 - np)).sum();

    let total_w: f64 = order.iter().map(|&x| node_own_bytes(ir, x) as f64).sum();
    let scale = if total_w > 0.0 {
        (prog_bytes as f64) / total_w
    } else {
        1.0
    };
    let removed_bytes: f64 = order
        .iter()
        .map(|&x| dead_prob.get(&x).copied().unwrap_or(1.0) * (node_own_bytes(ir, x) as f64) * scale)
        .sum();
    let exp_prog_bytes = ((prog_bytes as f64) + added_hidden_bytes - removed_bytes)
        .round()
        .max(1.0) as usize;
    Some((exp_cost_mwu, exp_prog_bytes, wit_bytes))
}

/// Liquid `tx_weight_wu` acceptance allowing a small `mWU` increase when `prog_bytes` shrinks
/// on a size-bound program (so `size_opt` and size-mode `egraph` can cut actual on-chain weight).
fn accept_if_better_wu_allow_cost_tradeoff(ir: &DagIr, before: NodeId, after: NodeId) -> NodeId {
    if before == after {
        return before;
    }
    let cb = ir_cost(ir, before);
    let ca = ir_cost(ir, after);
    if let (Some((bb, wb_wit)), Some((ba, wa_wit))) = (est_bytes(ir, before), est_bytes(ir, after)) {
        let wb = est_tx_wu(cb, bb, wb_wit);
        let wa = est_tx_wu(ca, ba, wa_wit);
        if wa < wb
            || (wa == wb && ba < bb && ca <= cb)
            || (wa == wb && ca < cb && ba <= bb)
        {
            return after;
        }
    }
    before
}

/// Same as `accept_if_better_wu_allow_cost_tradeoff`, using first-principles
/// `est_pruned_metrics` for expected post-prune cost and wire bytes.
fn accept_if_better_wu_with_prune(ir: &DagIr, before: NodeId, after: NodeId) -> NodeId {
    if before == after {
        return before;
    }
    if let (Some((cb, eb, wb_wit)), Some((ca, ea, wa_wit))) =
        (est_pruned_metrics(ir, before), est_pruned_metrics(ir, after))
    {
        let wb = est_tx_wu(cb, eb, wb_wit);
        let wa = est_tx_wu(ca, ea, wa_wit);
        if wa < wb
            || (wa == wb && ea < eb && ca <= cb)
            || (wa == wb && ca < cb && ea <= eb)
        {
            return after;
        }
    }
    before
}

fn run_frame_opt_fixpoint(
    ir: &mut DagIr,
    mut root: NodeId,
    cfg: &OptConfig,
    max_rounds: usize,
) -> (NodeId, usize) {
    let mut total = 0usize;
    for _ in 0..max_rounds {
        let before = root;
        let (r, c) = frame_opt::run_frame_opt(ir, root);
        if c == 0 {
            break;
        }
        let (r2, c2) = run_fast_fixpoint(ir, r, cfg, 4);
        let picked = accept_if_better_wu(ir, before, r2);
        if picked == before {
            break;
        }
        root = picked;
        total += c + c2;
    }
    (root, total)
}

fn run_post_const_prop_tail(
    ir: &mut DagIr,
    mut root: NodeId,
    cfg: &OptConfig,
    run_initial_fast: bool,
) -> (NodeId, usize) {
    let mut total_changes = 0usize;
    if run_initial_fast {
        let before = root;
        let (r2, c2) = run_fast_fixpoint(ir, root, cfg, 6);
        total_changes += c2;
        root = accept_if_better_wu(ir, before, r2);
    }
    if cfg.enable_frame_opt {
        let (r, c) = run_frame_opt_fixpoint(ir, root, cfg, 10);
        root = r;
        total_changes += c;
    }
    if cfg.enable_loop_opt {
        let before = root;
        let (r, c) = loop_opt::run_loop_opt(ir, root);
        let r_clean = if c > 0 {
            let (r2, c2) = run_fast_fixpoint(ir, r, cfg, 6);
            total_changes += c2;
            r2
        } else {
            r
        };
        let picked = accept_if_better_wu(ir, before, r_clean);
        if picked != before {
            root = picked;
            total_changes += c;
        }
    }
    if cfg.enable_egraph {
        let before = root;
        let (r, c) = egraph::run_egraph(ir, root);
        let r_clean = if c > 0 {
            let (r2, c2) = run_fast_fixpoint(ir, r, cfg, 4);
            total_changes += c2;
            r2
        } else {
            r
        };
        let picked = accept_if_better_wu(ir, before, r_clean);
        if picked != before {
            root = picked;
            total_changes += c;
        }
    }
    if cfg.enable_frame_opt {
        let (r, c) = run_frame_opt_fixpoint(ir, root, cfg, 10);
        root = r;
        total_changes += c;
    }
    if cfg.enable_egraph && is_size_bound(ir, root) {
        let before = root;
        let (r, c) = egraph::run_egraph_for_size(ir, root);
        if c > 0 {
            let picked = accept_if_better_wu_with_prune(ir, before, r);
            if picked != before {
                root = picked;
                total_changes += c;
            }
        }
    }
    if cfg.enable_algebraic {
        let before = root;
        let (r, c) = algebraic::run_cursor_hoist_over_const(ir, root);
        if c > 0 {
            let (r2, c2) = run_fast_fixpoint(ir, r, cfg, 4);
            let picked = accept_if_better_wu_with_prune(ir, before, r2);
            if picked != before {
                root = picked;
                total_changes += c + c2;
            }
        }
    }
    if cfg.enable_jet_opt {
        let before = root;
        let (r, c) = jet_opt::run_ctx8_to_block_opt(ir, root);
        if c > 0 {
            let (r2, c2) = run_fast_fixpoint(ir, r, cfg, 2);
            let (r3, c3) = size_opt::run_size_opt(ir, r2);
            let cand = accept_if_better_wu_allow_cost_tradeoff(ir, r2, r3);
            let picked = accept_if_better_wu_with_prune(ir, before, cand);
            if picked != before {
                root = picked;
                total_changes += c + c2 + c3;
            }
        }
    }
    {
        let before = root;
        let (r, c) = size_opt::run_size_opt(ir, root);
        if c > 0 {
            let picked = accept_if_better_wu_allow_cost_tradeoff(ir, before, r);
            if picked != before {
                root = picked;
                total_changes += c;
            }
        }
    }
    {
        let before = root;
        let (r, c) = outline_opt::run_outline_opt(ir, root);
        if c > 0 {
            let (r2, c2) = run_fast_fixpoint(ir, r, cfg, 2);
            let (r3, c3) = size_opt::run_size_opt(ir, r2);
            let cand = accept_if_better_wu_allow_cost_tradeoff(ir, r2, r3);
            let picked = accept_if_better_wu_with_prune(ir, before, cand);
            if picked != before {
                root = picked;
                total_changes += c + c2 + c3;
            }
        }
    }
    if cfg.enable_algebraic && ir.post_order(root).len() <= 600 {
        let before = root;
        let (r, c) = algebraic::run_cursor_hoist_over_const(ir, root);
        if c > 0 {
            let (mut cand, mut c_all) = run_fast_fixpoint(ir, r, cfg, 4);
            c_all += c;
            if cfg.enable_frame_opt {
                let (rf, cf) = run_frame_opt_fixpoint(ir, cand, cfg, 4);
                cand = rf;
                c_all += cf;
            }
            if cfg.enable_egraph && is_size_bound(ir, cand) {
                let (re, ce) = egraph::run_egraph_for_size(ir, cand);
                if ce > 0 {
                    cand = accept_if_better_wu_with_prune(ir, cand, re);
                    c_all += ce;
                }
            }
            let (rs, cs) = size_opt::run_size_opt(ir, cand);
            if cs > 0 {
                cand = accept_if_better_wu_allow_cost_tradeoff(ir, cand, rs);
                c_all += cs;
            }
            let picked = accept_if_better_wu_with_prune(ir, before, cand);
            if picked != before {
                root = picked;
                total_changes += c_all;
            }
        }
    }
    (root, total_changes)
}

/// Run the fixpoint pipeline of enabled optimization passes.
pub fn optimize_ir(ir: &mut DagIr, mut root: NodeId, cfg: &OptConfig) -> (NodeId, usize) {
    let (r, mut total_changes) = run_fast_fixpoint(ir, root, cfg, cfg.max_iters);
    root = r;
    if cfg.enable_frame_opt {
        let (r, c) = run_frame_opt_fixpoint(ir, root, cfg, 4);
        root = r;
        total_changes += c;
    }
    if cfg.enable_egraph {
        let before = root;
        let (r, c) = egraph::run_egraph(ir, root);
        let r_clean = if c > 0 {
            let (r2, c2) = run_fast_fixpoint(ir, r, cfg, 4);
            total_changes += c2;
            r2
        } else {
            r
        };
        let picked = accept_if_better_wu(ir, before, r_clean);
        if picked != before {
            root = picked;
            total_changes += c;
        }
    }
    if cfg.enable_const_prop {
        let before = root;
        let (base_tail, c_base) = run_post_const_prop_tail(ir, before, cfg, false);
        let (prop_tail, c_prop) = const_prop::run_const_prop_with_tail(
            ir,
            before,
            cfg.const_fold_mode,
            |ir, cand| run_post_const_prop_tail(ir, cand, cfg, true),
        );
        if prop_tail != before {
            let picked = accept_if_better_wu_with_prune(ir, base_tail, prop_tail);
            if picked != base_tail {
                root = picked;
                total_changes += c_prop;
            } else {
                root = base_tail;
                total_changes += c_base;
            }
        } else {
            root = base_tail;
            total_changes += c_base;
        }
    } else {
        let (r_tail, c_tail) = run_post_const_prop_tail(ir, root, cfg, false);
        root = r_tail;
        total_changes += c_tail;
    }
    (root, total_changes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use simplicity::jet::Elements;
    use simplicity::types::Final as FinalType;
    use simplicity::Value;
    use std::sync::Arc;

    fn build_sum_witness_program(wit_val: Value) -> Arc<simplicity::node::RedeemNode> {
        let mut ir = DagIr::new();
        let unit = ir.unit_ty.clone();
        let u32_ty = FinalType::two_two_n(5).unwrap();
        let u256_ty = FinalType::two_two_n(8).unwrap();

        let w = ir.witness(unit.clone(), wit_val);
        let u = ir.unit(unit.clone());
        let scrut = ir.pair(w, u);

        // Left arm: `(u32 * 1) -> 1` checks `is_zero_32` via a trivial non-failing fold.
        let id_l = ir.iden(u32_ty.clone());
        let take_l = ir.take(id_l, unit.clone());
        let is_z = ir.jet(Elements::IsZero32);
        let l_call = ir.comp(take_l, is_z);
        let l_ty = ir.get(l_call).tgt.clone();
        let l_unit = ir.unit(l_ty);
        let l_arm = ir.comp(l_call, l_unit);

        // Right arm: `(u256 * 1) -> 1` takes `u256`, drops to `1` through a redundant identity pair.
        let id_r = ir.iden(u256_ty.clone());
        let take_r = ir.take(id_r, unit.clone());
        let r_id = ir.iden(u256_ty.clone());
        let r_call = ir.comp(take_r, r_id);
        let r_unit = ir.unit(u256_ty);
        let r_arm = ir.comp(r_call, r_unit);

        let cas = ir.case(l_arm, r_arm);
        let root = ir.comp(scrut, cas);
        ir.to_redeem(root).expect("to_redeem")
    }

    #[test]
    fn optimize_is_witness_value_independent() {
        let cfg = OptConfig::default();
        let u32_ty = FinalType::two_two_n(5).unwrap();
        let u256_ty = FinalType::two_two_n(8).unwrap();
        let p_left = build_sum_witness_program(Value::left(Value::u32(0), u256_ty));
        let p_right = build_sum_witness_program(Value::right(u32_ty, Value::u256([0u8; 32])));

        assert_eq!(p_left.cmr(), p_right.cmr(), "input CMRs must match");

        let (mut ir1, r1) = DagIr::from_redeem(&p_left);
        let (or1, _) = optimize_ir(&mut ir1, r1, &cfg);
        let opt1 = ir1.to_redeem(or1).expect("opt1 to_redeem");

        let (mut ir2, r2) = DagIr::from_redeem(&p_right);
        let (or2, _) = optimize_ir(&mut ir2, r2, &cfg);
        let opt2 = ir2.to_redeem(or2).expect("opt2 to_redeem");

        assert_eq!(
            opt1.cmr(),
            opt2.cmr(),
            "optimized unpruned CMR must not depend on concrete witness values"
        );
    }
}
