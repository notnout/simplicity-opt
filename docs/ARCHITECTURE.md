# Architecture

`simplicity-opt` is a compile-time combinator and e-graph optimizer for unpruned **Simplicity** and **SimplicityHL** DAGs. It targets the unfulfilled `OPT-1` slot described in `BlockstreamResearch/SimplicityHL`'s roadmap (`doc/roadmap/README.md`).

## 1. Problem

Straightforward compilation from `SimplicityHL` translates `let`, `match`, `array_fold`, and `for_while` into deep chains of `comp`, `pair`, `iden`, `take`, and `drop`:

```text
let x = e; body   =>  comp (pair e iden) body
match s { l | r } =>  comp (pair s iden) (case l r)
```

On real Liquid contracts, frame copying and redundant combinators often dominate BitMachine cost relative to the underlying jet and witness reads.

## 2. Pipeline Overview

Optimization runs strictly on witness-free or unpruned DAGs (`CommitNode` `f : P → 1` for SOF, or unpruned `RedeemNode` for the corpus benchmark harness). Neither `ElementsEnv` nor concrete witness values are consulted during optimization; when optimizing `RedeemNode` inputs, witnesses are carried through solely as opaque leaves so the result can be pruned and checked via C `libsimplicity` `CHECK_ALL` afterward.

1. **Typed Hash-Consed DAG IR (`src/ir.rs`):** Interned arena carrying exact finalized `(src, tgt)` types keyed in O(1) by 32-byte `Tmr`, `NodeBounds`, and shared child-remapping helpers (`rebuild_with`, `rebuild_node`). Supports both `from_commit_named`/`to_commit` (preserving witness names in `NoSharing` post order) and `from_redeem`/`to_redeem`, plus `lift_params_to_input` for lifting `param::` placeholders into an explicit right-nested parameter product `P`. `to_redeem` and `to_commit` apply `Ihr`-based maximal sharing only to witness-free subtrees so distinct witness IDs are never merged and concrete test witness values never alter DAG structure.
2. **Conservative Effect Analysis (`src/effects.rs`):** Tracks 4-bit summaries `(may_fail, reads_env, has_witness, has_hidden)`. Any jet not manually verified total in `upstream/simplicity/C/jets.c` defaults to `may_fail = true`.
3. **Fixpoint Simplification Loop (`src/passes/`):**
   - `algebraic`: category laws, product beta/eta, failure-commutative swaps, canonical outward sum hoisting, `AssertL`/`AssertR` composition hoisting and context decoupling, boolean complement fusion, and constant-pair fusion.
   - `jet_opt`: Core jet peepholes and strength reductions (pad, arithmetic, shift, bitwise, `zext` comparisons, bit selectors), `Ctx8` stream coalescing up to `add_512`, and gated single-block `sha_256_ctx_8_*` to `sha_256_block` lowering.
   - `wiring_inline`: budgeted, memoized pushdown of pure env-free wiring trees across `Comp` boundaries.
   - `env_narrow`: backward product-tree demand narrowing across `Comp`, `Case`, `AssertL`, and `AssertR` (preserving `Unit` guards for `may_fail` and left product slots on `bool` `Case` arms), plus zero-bit guard-tree collapse.
   - `const_fold`: closed deterministic (`!reads_env && !has_witness`) `BitMachine` folding and `Word` coalescing (preserving failing expressions).
   - Global partial-constant propagation (`const_prop::run_const_prop_global`): zero-duplication top-down meet-lattice propagation retaining known sum tags over runtime payloads.
4. **Frame Optimization (`frame_opt.rs`):** Passthrough output elimination across composed helper pairs (preserving `may_fail` guards), duplicate leaf deduplication, and Huffman-style product-tree frame rebalancing around hot `Comp`/`Case`/`AssertL`/`AssertR` paths.
5. **Windowed Equality Saturation (`egraph.rs`):** Uses `egg` with critical-path window ranking (`exec_count * self_cost`), exact Bellman-Ford extraction for BitMachine cost, and size-mode reverse distributivity plus top-down greedy DAG-sharing extraction for size-bound programs.
6. **Budgeted Value-Sensitive Specialization (`const_prop.rs`):** Uses reachability/usefulness masks so only constants that reach branches or folding jets drive specialization. Candidates are evaluated through the full tail cleanup and pruned with Lagrangian ROI search against expected pruned Liquid `tx_weight_wu` (using purely type-derived `static_wit_bytes` so witness values never influence optimization decisions).
7. **Post-Specialization Passes:**
   - `loop_opt`: selective constant-bit specialization for `for_while` skeletons.
   - Cursor hoisting across input-independent constants (`algebraic::run_cursor_hoist_over_const`), gated to avoid hurting DAG sharing on larger contracts.
   - `size_opt`: wire-bit DP compression of large constant `Word` literals via Core constant jets, pad jets, and half-duplicate pairs.
   - `outline_opt`: bottom-up disjoint support-prefix rebasing and hash-consed constant-parameter anti-unification for repeated structures.
8. **Verification Gate (`src/verify.rs`):** Wire round-trip (`IHR`/`CMR` match), Rust `BitMachine` execution and limits check, C `libsimplicity` `TestUpTo::Everything` (`CHECK_ALL` + exact Rust/C cost parity), and negative witness bit-flip tamper checks.

## 3. Formal Certificates (`lean/SimplicityOpt/` & `src/cert.rs`)

- Zero-Mathlib Lean 4 (`v4.33.1`, `autoImplicit := false`, `warningAsError := true`).
- Partial `Option` failure semantics mirroring `BlockstreamResearch/simplicity/Coq/Simplicity/Core.v`.
- Typed proof-certificate DSL with unconditional soundness `Cert.sound : Cert t1 t2 -> t1 ≈ t2`.
- `simp-opt emit-lean` emits representative pattern certificates and 8 end-to-end full-program algebraic certificates from unpruned corpus inputs into `lean/SimplicityOpt/GeneratedCert.lean`.

## 4. Simplicity Object Format (`src/sof.rs`)

`src/sof.rs` implements the draft SOF JSON v0 format (`BlockstreamResearch/SimplicityHL#468` and `BlockstreamResearch/rust-simplicity#422`, with input tolerance for `SimplicityHL#486`'s `sof_version` key and optional `jet_set.hash`):

- Canonical `type_text` formatter/parser (`1`, `2`, `2^N`, `A+B`, `A*B`, `A?`).
- Canonical `jet_set.hash` (`SHA256(SHA256("Simplicity\x1fJetSet") || rows)` sorted by jet bit encoding).
- `emit-sof`: parses `.simf` parameters via `TemplateAst`, rewrites each `param::` occurrence in `main` to a unique placeholder witness, recovers exact `NoSharing` witness names via a logarithmic binary probe, lifts placeholders into `f : P → 1`, runs `optimize_ir`, and emits a wallet-ready SOF JSON object.
- `opt-sof`: object-to-object optimizer preserving `params`, `witnesses`, and `signatures` while updating `body`, `body_cmr`, and `provenance`.
- `link-sof`: `const` linker (`comp (scribe p) f`) with optional spend-time verification and witness tamper checks.

All optimization passes are witness-value-blind and environment-blind and preserve arbitrary `(P, 1)` root type arrows. When upstream `SimplicityHL` adds native IR-1 `f : P → 1` compilation (supporting `param::` inside helper functions) and exposes named witness order directly, the placeholder rewriter and binary probe can be removed.
