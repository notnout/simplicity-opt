use std::collections::HashMap;
use std::sync::Arc;

use serde::{Deserialize, Serialize};
use simplicity::dag::{DagLike, InternalSharing};
use simplicity::jet::elements::ElementsEnv;
use simplicity::node::{CommitNode, Inner, RedeemNode};
use simplicity::{elements, Cost};

/// Complete exact consensus metrics for a Simplicity program (pruned or unpruned).
#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
pub struct ProgramMetrics {
    /// Unique DAG nodes under `MaxSharing` (matches wire `EncodeSharing`).
    pub dag_nodes: usize,
    /// Unpruned encoded program size (bits / bytes).
    pub unpruned_prog_bits: usize,
    pub unpruned_prog_bytes: usize,
    /// Pruned encoded program size (bits / bytes).
    pub prog_bits: usize,
    pub prog_bytes: usize,
    /// Pruned encoded witness size (bits / bytes).
    pub wit_bits: usize,
    pub wit_bytes: usize,
    /// Exact BitMachine static cost bound in milliweight units (mWU).
    pub cost_mwu: u32,
    /// Peak extra cells (bits) required by the BitMachine.
    pub extra_cells: usize,
    /// Peak total cells (`src + tgt + extra_cells`).
    pub total_cells: usize,
    /// Peak extra frames required by the BitMachine.
    pub extra_frames: usize,
    /// Minimal annex padding bytes needed to satisfy Liquid consensus budget (`0` if size-bound).
    pub annex_padding_bytes: usize,
    /// Total Taproot witness-stack serialized bytes (without annex).
    pub witness_stack_bytes: usize,
    /// Exact Liquid input witness weight in WU = `witness_stack_bytes + annex_total_bytes`.
    pub tx_weight_wu: u64,
    /// Irreducible jet cost floor on the executed max-cost path (mWU).
    pub jet_cost_floor_mwu: u32,
    /// Irreducible witness read cost floor on the executed max-cost path (mWU).
    pub witness_cost_floor_mwu: u32,
    /// Combinator overhead = `cost_mwu - jet_cost_floor_mwu - witness_cost_floor_mwu`.
    pub combinator_overhead_mwu: u32,
    /// Per-combinator breakdown of `cost_mwu` (critical-path attribution).
    pub breakdown: CostBreakdown,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
pub struct CostBreakdown {
    pub comp_mwu: u32,
    pub comp_width_mwu: u32,
    pub comp_count: u64,
    pub iden_mwu: u32,
    pub iden_width_mwu: u32,
    pub iden_count: u64,
    pub pair_mwu: u32,
    pub take_drop_mwu: u32,
    pub case_assert_mwu: u32,
    pub inj_unit_word_mwu: u32,
    pub disconnect_mwu: u32,
    pub witness_mwu: u32,
    pub jet_mwu: u32,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HotNode {
    pub kind: String,
    pub self_mwu: u32,
    pub subtree_mwu: u32,
    pub mid_or_ty_bits: usize,
    pub src_bits: usize,
    pub tgt_bits: usize,
    pub exec_count: u64,
    pub total_attributed_mwu: u64,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProfileReport {
    pub name: String,
    pub metrics: ProgramMetrics,
    pub top_hot_nodes: Vec<HotNode>,
}

/// CompactSize length matching Bitcoin/Elements witness serialization.
fn compact_size_len(n: usize) -> usize {
    match n {
        0..=252 => 1,
        253..=65_535 => 3,
        65_536..=0xFFFF_FFFF => 5,
        _ => 9,
    }
}

/// Standard Taproot witness stack for a Simplicity input: `[wit, prog, cmr(32), control_block(33)]`.
pub fn make_script_witness(prog_bytes: &[u8], wit_bytes: &[u8]) -> Vec<Vec<u8>> {
    vec![
        wit_bytes.to_vec(),
        prog_bytes.to_vec(),
        vec![0u8; 32],
        vec![0u8; 33],
    ]
}

pub fn serialized_witness_stack_bytes(stack: &[Vec<u8>]) -> usize {
    let mut len = compact_size_len(stack.len());
    for item in stack {
        len += compact_size_len(item.len()) + item.len();
    }
    len
}

/// Exact bit length of a witness-free `CommitNode` encoding.
pub fn encoded_commit_bit_length(commit: &CommitNode) -> usize {
    use simplicity::BitWriter;
    let mut p_buf = Vec::new();
    let mut bw = BitWriter::from(&mut p_buf as &mut dyn std::io::Write);
    simplicity::encode::encode_program(commit, &mut bw).expect("encode_program")
}

/// Exact bit lengths of program and witness encoding.
pub fn encoded_bit_lengths(redeem: &RedeemNode) -> (usize, usize) {
    use simplicity::dag::MaxSharing;
    use simplicity::BitWriter;
    let mut p_buf = Vec::new();
    let mut w_buf = Vec::new();
    let sharing_iter = redeem.post_order_iter::<MaxSharing<_>>();
    let p_bits = {
        let mut bw = BitWriter::from(&mut p_buf as &mut dyn std::io::Write);
        simplicity::encode::encode_program(redeem, &mut bw).expect("encode_program")
    };
    let w_bits = {
        let mut bw = BitWriter::from(&mut w_buf);
        simplicity::encode::encode_witness(sharing_iter.into_witnesses(), &mut bw)
            .expect("encode_witness")
    };
    (p_bits, w_bits)
}

/// Compute exact metrics for a `RedeemNode` under `env`.
pub fn measure_redeem(
    unpruned: &RedeemNode,
    env: &ElementsEnv<Arc<elements::Transaction>>,
) -> Result<(ProgramMetrics, Arc<RedeemNode>), String> {
    let (unpruned_prog_bits, _) = encoded_bit_lengths(unpruned);
    let unpruned_prog_bytes = unpruned_prog_bits.div_ceil(8);

    let pruned = unpruned.prune(env).map_err(|e| format!("prune: {e}"))?;
    let m = measure_pruned(&pruned, unpruned_prog_bits, unpruned_prog_bytes);
    Ok((m, pruned))
}

pub fn measure_pruned(
    pruned: &RedeemNode,
    unpruned_prog_bits: usize,
    unpruned_prog_bytes: usize,
) -> ProgramMetrics {
    let dag_nodes = pruned.post_order_iter::<InternalSharing>().count();
    let (prog_bits, wit_bits) = encoded_bit_lengths(pruned);
    let (prog_vec, wit_vec) = pruned.to_vec_with_witness();
    let prog_bytes = prog_vec.len();
    let wit_bytes = wit_vec.len();

    let bounds = pruned.bounds();
    let cost_mwu = u32::try_from(u64::from(
        bitcoin_weight_mwu(bounds.cost),
    ))
    .unwrap_or(u32::MAX);

    let src_bits = pruned.arrow().source.bit_width();
    let tgt_bits = pruned.arrow().target.bit_width();
    let total_cells = src_bits + tgt_bits + bounds.extra_cells;

    let stack = make_script_witness(&prog_vec, &wit_vec);
    let witness_stack_bytes = serialized_witness_stack_bytes(&stack);
    let annex_padding_bytes = bounds.cost.get_annex_padding_size(&stack).unwrap_or(0);
    let mut stack_with_annex = stack.clone();
    if annex_padding_bytes > 0 {
        stack_with_annex.push(vec![0u8; annex_padding_bytes]);
    }
    let tx_weight_wu = serialized_witness_stack_bytes(&stack_with_annex) as u64;

    let breakdown = attribute_cost(pruned);
    let jet_cost_floor_mwu = breakdown.jet_mwu;
    let witness_cost_floor_mwu = breakdown.witness_mwu;
    let combinator_overhead_mwu = cost_mwu
        .saturating_sub(jet_cost_floor_mwu)
        .saturating_sub(witness_cost_floor_mwu);

    ProgramMetrics {
        dag_nodes,
        unpruned_prog_bits,
        unpruned_prog_bytes,
        prog_bits,
        prog_bytes,
        wit_bits,
        wit_bytes,
        cost_mwu,
        extra_cells: bounds.extra_cells,
        total_cells,
        extra_frames: bounds.extra_frames,
        annex_padding_bytes,
        witness_stack_bytes,
        tx_weight_wu,
        jet_cost_floor_mwu,
        witness_cost_floor_mwu,
        combinator_overhead_mwu,
        breakdown,
    }
}

/// Extract exact milliweight integer from `Cost` via Display (Cost wraps private `u32`).
pub fn cost_to_mwu(c: Cost) -> u32 {
    c.to_string().parse::<u32>().unwrap_or(u32::MAX)
}

fn bitcoin_weight_mwu(c: Cost) -> u32 {
    cost_to_mwu(c)
}

/// Attribute `bounds.cost` along the max-cost execution tree using memoized DAG DP.
pub fn attribute_cost(root: &RedeemNode) -> CostBreakdown {
    let mut memo: HashMap<*const RedeemNode, CostBreakdown> = HashMap::new();
    let mut order: Vec<&RedeemNode> = Vec::new();
    for item in root.post_order_iter::<InternalSharing>() {
        order.push(item.node);
    }
    for &node in &order {
        let mut bd = CostBreakdown::default();
        let node_mwu = cost_to_mwu(node.bounds().cost);
        match node.inner() {
            Inner::Iden => {
                let w = node.arrow().source.bit_width() as u32;
                bd.iden_mwu = bd.iden_mwu.saturating_add(100 + w);
                bd.iden_width_mwu = bd.iden_width_mwu.saturating_add(w);
                bd.iden_count += 1;
            }
            Inner::Unit => {
                bd.inj_unit_word_mwu = bd.inj_unit_word_mwu.saturating_add(100);
            }
            Inner::Word(w) => {
                bd.inj_unit_word_mwu = bd.inj_unit_word_mwu.saturating_add(100 + w.len() as u32);
            }
            Inner::Witness(_) => {
                let w = node.arrow().target.bit_width() as u32;
                bd.witness_mwu = bd.witness_mwu.saturating_add(100 + w);
            }
            Inner::Jet(j) => {
                let jc = cost_to_mwu(j.cost());
                bd.jet_mwu = bd.jet_mwu.saturating_add(100 + jc);
            }
            Inner::Fail(_) => {}
            Inner::InjL(c) | Inner::InjR(c) => {
                add_bd(&mut bd, &memo[&(c.as_ref() as *const _)]);
                bd.inj_unit_word_mwu = bd.inj_unit_word_mwu.saturating_add(100);
            }
            Inner::Take(c) | Inner::Drop(c) => {
                add_bd(&mut bd, &memo[&(c.as_ref() as *const _)]);
                bd.take_drop_mwu = bd.take_drop_mwu.saturating_add(100);
            }
            Inner::AssertL(c, _) | Inner::AssertR(_, c) => {
                add_bd(&mut bd, &memo[&(c.as_ref() as *const _)]);
                bd.case_assert_mwu = bd.case_assert_mwu.saturating_add(100);
            }
            Inner::Comp(l, r) => {
                let mid = l.arrow().target.bit_width() as u32;
                add_bd(&mut bd, &memo[&(l.as_ref() as *const _)]);
                add_bd(&mut bd, &memo[&(r.as_ref() as *const _)]);
                bd.comp_mwu = bd.comp_mwu.saturating_add(100 + mid);
                bd.comp_width_mwu = bd.comp_width_mwu.saturating_add(mid);
                bd.comp_count += 1;
            }
            Inner::Pair(l, r) => {
                add_bd(&mut bd, &memo[&(l.as_ref() as *const _)]);
                add_bd(&mut bd, &memo[&(r.as_ref() as *const _)]);
                bd.pair_mwu = bd.pair_mwu.saturating_add(100);
            }
            Inner::Case(l, r) => {
                let lc = cost_to_mwu(l.bounds().cost);
                let rc = cost_to_mwu(r.bounds().cost);
                if lc >= rc {
                    add_bd(&mut bd, &memo[&(l.as_ref() as *const _)]);
                } else {
                    add_bd(&mut bd, &memo[&(r.as_ref() as *const _)]);
                }
                bd.case_assert_mwu = bd.case_assert_mwu.saturating_add(100);
            }
            Inner::Disconnect(l, r) => {
                let ls = l.arrow().source.bit_width() as u32;
                let lt = l.arrow().target.bit_width() as u32;
                let lb = lt.saturating_sub(r.arrow().source.bit_width() as u32);
                add_bd(&mut bd, &memo[&(l.as_ref() as *const _)]);
                add_bd(&mut bd, &memo[&(r.as_ref() as *const _)]);
                bd.disconnect_mwu = bd.disconnect_mwu.saturating_add(100 + ls + ls + lt + lb);
            }
        }
        let sum = bd.comp_mwu
            .saturating_add(bd.iden_mwu)
            .saturating_add(bd.pair_mwu)
            .saturating_add(bd.take_drop_mwu)
            .saturating_add(bd.case_assert_mwu)
            .saturating_add(bd.inj_unit_word_mwu)
            .saturating_add(bd.disconnect_mwu)
            .saturating_add(bd.witness_mwu)
            .saturating_add(bd.jet_mwu);
        debug_assert_eq!(sum, node_mwu, "breakdown mismatch at node");
        memo.insert(node as *const _, bd);
    }
    memo.remove(&(root as *const _)).unwrap_or_default()
}

fn add_bd(dst: &mut CostBreakdown, src: &CostBreakdown) {
    dst.comp_mwu = dst.comp_mwu.saturating_add(src.comp_mwu);
    dst.comp_width_mwu = dst.comp_width_mwu.saturating_add(src.comp_width_mwu);
    dst.comp_count = dst.comp_count.saturating_add(src.comp_count);
    dst.iden_mwu = dst.iden_mwu.saturating_add(src.iden_mwu);
    dst.iden_width_mwu = dst.iden_width_mwu.saturating_add(src.iden_width_mwu);
    dst.iden_count = dst.iden_count.saturating_add(src.iden_count);
    dst.pair_mwu = dst.pair_mwu.saturating_add(src.pair_mwu);
    dst.take_drop_mwu = dst.take_drop_mwu.saturating_add(src.take_drop_mwu);
    dst.case_assert_mwu = dst.case_assert_mwu.saturating_add(src.case_assert_mwu);
    dst.inj_unit_word_mwu = dst.inj_unit_word_mwu.saturating_add(src.inj_unit_word_mwu);
    dst.disconnect_mwu = dst.disconnect_mwu.saturating_add(src.disconnect_mwu);
    dst.witness_mwu = dst.witness_mwu.saturating_add(src.witness_mwu);
    dst.jet_mwu = dst.jet_mwu.saturating_add(src.jet_mwu);
}

/// Profile a pruned program and return the top 15 hottest DAG nodes along the critical path.
pub fn profile_program(
    name: &str,
    unpruned: &RedeemNode,
    env: &ElementsEnv<Arc<elements::Transaction>>,
) -> Result<ProfileReport, String> {
    let (metrics, pruned) = measure_redeem(unpruned, env)?;

    // Count critical-path execution multiplicities in reverse topological order (root -> leaves).
    let mut order: Vec<&RedeemNode> = Vec::new();
    for item in pruned.as_ref().post_order_iter::<InternalSharing>() {
        order.push(item.node);
    }
    let mut counts: HashMap<*const RedeemNode, u64> = HashMap::new();
    counts.insert(Arc::as_ptr(&pruned), 1);

    let mut hot: Vec<HotNode> = Vec::with_capacity(order.len());
    for &node in order.iter().rev() {
        let ptr = node as *const RedeemNode;
        let exec = *counts.get(&ptr).unwrap_or(&0);
        if exec == 0 {
            continue;
        }
        let (kind, self_mwu, mid_or_ty_bits) = match node.inner() {
            Inner::Comp(l, r) => {
                *counts.entry(l.as_ref() as *const _).or_insert(0) += exec;
                *counts.entry(r.as_ref() as *const _).or_insert(0) += exec;
                let mid = l.arrow().target.bit_width();
                ("Comp".to_string(), 100 + mid as u32, mid)
            }
            Inner::Pair(l, r) => {
                *counts.entry(l.as_ref() as *const _).or_insert(0) += exec;
                *counts.entry(r.as_ref() as *const _).or_insert(0) += exec;
                ("Pair".to_string(), 100, 0)
            }
            Inner::Case(l, r) => {
                let lc = cost_to_mwu(l.bounds().cost);
                let rc = cost_to_mwu(r.bounds().cost);
                if lc >= rc {
                    *counts.entry(l.as_ref() as *const _).or_insert(0) += exec;
                } else {
                    *counts.entry(r.as_ref() as *const _).or_insert(0) += exec;
                }
                ("Case".to_string(), 100, 0)
            }
            Inner::Disconnect(l, r) => {
                *counts.entry(l.as_ref() as *const _).or_insert(0) += exec;
                *counts.entry(r.as_ref() as *const _).or_insert(0) += exec;
                let ls = l.arrow().source.bit_width();
                let lt = l.arrow().target.bit_width();
                let lb = lt.saturating_sub(r.arrow().source.bit_width());
                ("Disconnect".to_string(), 100 + (2 * ls + lt + lb) as u32, lt)
            }
            Inner::Take(c) => {
                *counts.entry(c.as_ref() as *const _).or_insert(0) += exec;
                ("Take".to_string(), 100, 0)
            }
            Inner::Drop(c) => {
                *counts.entry(c.as_ref() as *const _).or_insert(0) += exec;
                ("Drop".to_string(), 100, 0)
            }
            Inner::InjL(c) => {
                *counts.entry(c.as_ref() as *const _).or_insert(0) += exec;
                ("InjL".to_string(), 100, 0)
            }
            Inner::InjR(c) => {
                *counts.entry(c.as_ref() as *const _).or_insert(0) += exec;
                ("InjR".to_string(), 100, 0)
            }
            Inner::AssertL(c, _) => {
                *counts.entry(c.as_ref() as *const _).or_insert(0) += exec;
                ("AssertL".to_string(), 100, 0)
            }
            Inner::AssertR(_, c) => {
                *counts.entry(c.as_ref() as *const _).or_insert(0) += exec;
                ("AssertR".to_string(), 100, 0)
            }
            Inner::Iden => {
                let w = node.arrow().source.bit_width();
                ("Iden".to_string(), 100 + w as u32, w)
            }
            Inner::Unit => ("Unit".to_string(), 100, 0),
            Inner::Word(w) => ("Word".to_string(), 100 + w.len() as u32, w.len()),
            Inner::Witness(_) => {
                let w = node.arrow().target.bit_width();
                ("Witness".to_string(), 100 + w as u32, w)
            }
            Inner::Jet(j) => (format!("Jet({j})"), 100 + cost_to_mwu(j.cost()), 0),
            Inner::Fail(_) => ("Fail".to_string(), 0, 0),
        };
        hot.push(HotNode {
            kind,
            self_mwu,
            subtree_mwu: cost_to_mwu(node.bounds().cost),
            mid_or_ty_bits,
            src_bits: node.arrow().source.bit_width(),
            tgt_bits: node.arrow().target.bit_width(),
            exec_count: exec,
            total_attributed_mwu: (self_mwu as u64).saturating_mul(exec),
        });
    }
    hot.sort_by_key(|a| std::cmp::Reverse(a.total_attributed_mwu));
    hot.truncate(15);

    Ok(ProfileReport {
        name: name.to_string(),
        metrics,
        top_hot_nodes: hot,
    })
}

pub fn format_metrics_brief(m: &ProgramMetrics) -> String {
    format!(
        "mWU={} B={} witB={} WU={} nodes={} cells={} frames={} pad={}B (jet={} wit={} ovh={})",
        m.cost_mwu,
        m.prog_bytes,
        m.wit_bytes,
        m.tx_weight_wu,
        m.dag_nodes,
        m.total_cells,
        m.extra_frames,
        m.annex_padding_bytes,
        m.jet_cost_floor_mwu,
        m.witness_cost_floor_mwu,
        m.combinator_overhead_mwu,
    )
}
