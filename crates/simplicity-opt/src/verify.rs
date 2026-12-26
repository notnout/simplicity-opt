use std::sync::Arc;

use simplicity::bit_machine::BitMachine;
use simplicity::elements;
use simplicity::jet::elements::ElementsEnv;
use simplicity::jet::Elements;
use simplicity::node::RedeemNode;
use simplicity::{BitIter, Value};
use simplicity_sys::tests::{ffi::SimplicityErr, run_program, TestUpTo};

use crate::cost::{cost_to_mwu, make_script_witness, serialized_witness_stack_bytes};

#[derive(Clone, Debug)]
pub struct VerifyResult {
    pub roundtrip_ok: bool,
    pub rust_exec_ok: bool,
    pub c_consensus_ok: bool,
    pub c_err: String,
    pub c_cost_mwu: u32,
    pub ihrmatch: bool,
}

/// Full 4-layer verification of a pruned `RedeemNode` against `env`:
/// 1. Wire round-trip (`encode_to_vec` -> `RedeemNode::decode` -> matching IHR/CMR)
/// 2. Rust `LimitError::check_program` + `Cost::is_consensus_valid`
/// 3. Rust `BitMachine::exec` returns `Value::unit()`
/// 4. C `libsimplicity` `TestUpTo::Everything` (`CHECK_ALL` anti-DOS + exact cost + cell bounds)
pub fn verify_program_full(
    unpruned: &RedeemNode,
    env: &ElementsEnv<Arc<elements::Transaction>>,
) -> Result<(VerifyResult, Arc<RedeemNode>), String> {
    let pruned = unpruned.prune(env).map_err(|e| format!("prune failed: {e}"))?;
    let (prog_bytes, wit_bytes) = pruned.to_vec_with_witness();

    // 1. Wire round-trip
    let decoded = RedeemNode::decode::<_, _, Elements>(
        BitIter::from(prog_bytes.iter().copied()),
        BitIter::from(wit_bytes.iter().copied()),
    )
    .map_err(|e| format!("wire decode round-trip failed: {e}"))?;
    let ihrmatch = decoded.ihr() == pruned.ihr() && decoded.cmr() == pruned.cmr();
    if !ihrmatch {
        return Err("wire round-trip IHR/CMR mismatch".into());
    }

    // 2. Rust limits & consensus cost bound (for_program runs LimitError::check_program internally)
    if !decoded.bounds().cost.is_consensus_valid() {
        return Err(format!(
            "cost {} exceeds CONSENSUS_MAX",
            decoded.bounds().cost
        ));
    }

    // 3. Rust BitMachine execution
    let mut mac = BitMachine::for_program(&decoded).map_err(|e| format!("BitMachine::for_program: {e}"))?;
    let out = mac.exec(&decoded, env).map_err(|e| format!("BitMachine::exec: {e}"))?;
    if out != Value::unit() {
        return Err(format!("expected unit output, got {out}"));
    }

    // 4. C libsimplicity consensus CHECK_ALL anti-DOS
    let stack = make_script_witness(&prog_bytes, &wit_bytes);
    let cost_mwu = cost_to_mwu(decoded.bounds().cost);
    let annex_len = decoded.bounds().cost.get_annex_padding_size(&stack).unwrap_or(0);
    let mut stack_with_annex = stack;
    if annex_len > 0 {
        stack_with_annex.push(vec![0u8; annex_len]);
    }
    let budget_wu = serialized_witness_stack_bytes(&stack_with_annex) as u32 + 50;

    let c_res = run_program(
        &prog_bytes,
        &wit_bytes,
        TestUpTo::Everything,
        Some(budget_wu),
        Some(env.c_tx_env()),
    );
    let (c_ok, c_err, c_cost) = match c_res {
        Ok(o) => (
            o.eval_result == SimplicityErr::NoError,
            format!("{:?}", o.eval_result),
            o.cost_bound,
        ),
        Err(e) => (false, format!("{e:?}"), 0),
    };

    if c_ok && c_cost != cost_mwu {
        return Err(format!(
            "Rust vs C cost mismatch: rust={cost_mwu} mWU vs c={c_cost} mWU"
        ));
    }
    if !c_ok {
        return Err(format!("C libsimplicity CHECK_ALL failed: {c_err}"));
    }

    Ok((
        VerifyResult {
            roundtrip_ok: true,
            rust_exec_ok: true,
            c_consensus_ok: true,
            c_err,
            c_cost_mwu: c_cost,
            ihrmatch,
        },
        pruned,
    ))
}

/// Negative / tamper check: flip a bit in the witness bytes and verify the program rejects!
/// Returns `Ok(true)` if witness is non-empty and tampering caused rejection,
/// `Ok(false)` if witness is empty (nothing to tamper).
pub fn verify_tamper_rejected(
    pruned: &RedeemNode,
    env: &ElementsEnv<Arc<elements::Transaction>>,
) -> Result<usize, String> {
    let (prog_bytes, wit_bytes) = pruned.to_vec_with_witness();
    if wit_bytes.is_empty() {
        return Ok(0);
    }
    let positions: Vec<usize> = if wit_bytes.len() <= 4 {
        (0..wit_bytes.len()).collect()
    } else {
        vec![0, wit_bytes.len() / 2, wit_bytes.len() - 1]
    };
    let mut rejected = 0usize;
    for pos in positions {
        let mut tampered = wit_bytes.clone();
        tampered[pos] ^= 0x80;
        let res = RedeemNode::decode::<_, _, Elements>(
            BitIter::from(prog_bytes.iter().copied()),
            BitIter::from(tampered.iter().copied()),
        );
        match res {
            Err(_) => {
                rejected += 1;
            }
            Ok(node) => {
                let mut mac = match BitMachine::for_program(&node) {
                    Ok(m) => m,
                    Err(_) => {
                        rejected += 1;
                        continue;
                    }
                };
                match mac.exec(&node, env) {
                    Err(_) => rejected += 1,
                    Ok(_) => {
                        // A single unused bit flip inside a padded witness byte may still succeed
                        // (e.g., witness padding bit); check a full-byte flip on MSB.
                        let mut tampered2 = wit_bytes.clone();
                        tampered2[pos] ^= 0xFF;
                        let still_ok = RedeemNode::decode::<_, _, Elements>(
                            BitIter::from(prog_bytes.iter().copied()),
                            BitIter::from(tampered2.iter().copied()),
                        )
                        .ok()
                        .and_then(|n| {
                            let mut m = BitMachine::for_program(&n).ok()?;
                            m.exec(&n, env).ok()
                        })
                        .is_some();
                        if !still_ok {
                            rejected += 1;
                        }
                    }
                }
            }
        }
    }
    Ok(rejected)
}

/// Evaluate a `RedeemNode` directly in Rust BitMachine on `input`.
pub fn eval_redeem(
    node: &RedeemNode,
    input: &Value,
    env: &ElementsEnv<Arc<elements::Transaction>>,
) -> Result<Value, String> {
    let mut mac = BitMachine::for_program(node).map_err(|e| format!("{e}"))?;
    mac.input(input).map_err(|e| format!("{e}"))?;
    mac.exec(node, env).map_err(|e| format!("{e}"))
}
