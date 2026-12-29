# simplicity-opt

`simplicity-opt` is a compile-time combinator and e-graph (`egg`) optimizer for unpruned **Simplicity** and **SimplicityHL** programs targeting Liquid transaction weight (`tx_weight_wu`). It optimizes witness-free `CommitNode` bodies (`f : P → 1`), can emit/optimize/link **Simplicity Object Format (SOF)** JSON objects (`SimplicityHL#468` / `rust-simplicity#422`), and verifies every benchmark after spend-time pruning through wire round-tripping, the Rust `BitMachine`, C `libsimplicity` `CHECK_ALL`, and witness-tamper parity.

## Benchmark Results

All numbers below are measured against pinned upstream commits in [benchmarks/upstream_pins.json](benchmarks/upstream_pins.json) after spend-time pruning and Taproot witness-stack accounting. Both SHRINCS entries are produced from a **single shared optimized unpruned program** (`CMR: 3f7a4e8e5189...`). See [docs/BENCHMARKS.md](docs/BENCHMARKS.md) for all 25 benchmarks, including unpruned byte sizes.

| Benchmark | Upstream HEAD | `simplicity-opt` | Weight Δ | BitMachine mWU Δ | C `CHECK_ALL` |
| :--- | ---: | ---: | ---: | ---: | :---: |
| `shrincs_stateful` (PQ verifier) | 18,798 WU | **6,731 WU** | **-64.2%** | -70.9% | PASS |
| `shrincs_stateless` (PQ verifier) | 49,042 WU | **14,935 WU** | **-69.5%** | -69.5% | PASS |
| `pq_lamport` (PQ verifier) | 3,352,912 WU | **31,058 WU** | **-99.1%** | -99.2% | PASS |
| `hl_hash_loop` | 7,996 WU | **436 WU** | **-94.5%** | -99.8% | PASS |
| `hl_fee_bump` | 548 WU | **403 WU** | **-26.5%** | -44.4% | PASS |
| `hl_sighash_all_acp` | 389 WU | **298 WU** | **-23.4%** | -65.4% | PASS |
| `hl_sighash_all_apo` | 402 WU | **315 WU** | **-21.6%** | -66.6% | PASS |
| `hl_hodl_vault` | 495 WU | **393 WU** | **-20.6%** | -22.0% | PASS |
| `hl_ctv` | 248 WU | **202 WU** | **-18.5%** | -73.8% | PASS |
| `hl_htlc_complete` | 377 WU | **330 WU** | **-12.5%** | -26.3% | PASS |
| `groth16_fp_mul` (raw Simplicity) | 380 WU | **372 WU** | **-2.1%** | -14.1% | PASS |

For historical context, the upstream `shrincs-simplicity-verifier` report published Liquid weights of 37,755 WU (stateful) and 92,450 WU (stateless) before subsequent `SimplicityHL` compiler improvements brought HEAD to 18,798 WU and 49,042 WU. Relative to those published figures, `simplicity-opt` reaches **-82.2%** (stateful) and **-83.8%** (stateless), though a large share of the gap from published to HEAD comes from upstream `SimplicityHL`.

Five small `SimplicityHL` example files (`array_fold`, `cat`, `modules`, `pattern_matching`, `raw_hash`) are omitted from the headline table above because they are pure literal `assert!` examples with no witnesses or transaction environment reads and fold soundly to `unit` (`1 B`).

## How It Works

- **Hash-consed typed DAG IR:** Imports either a witness-free `CommitNode` (`f : P → 1`, preserving witness names in `NoSharing` post order) or an unpruned `RedeemNode` DAG into an interned arena tracking exact Simplicity types, `NodeBounds`, and conservative 4-bit effects (`may_fail`, `reads_env`, `has_witness`, `has_hidden`). Witness-bearing subtrees skip `Ihr` deduplication so test witness values never alter DAG structure.
- **Algebraic & jet simplifications:** Applies failure-safe combinator rewrites, sum/assertion hoisting, Core jet peepholes, `Ctx8` stream coalescing, and budgeted pure-wiring pushdown across `Comp` boundaries.
- **Liveness & frame cleanup:** Runs backward product-tree demand narrowing, eliminates passthrough outputs, deduplicates repeated leaves, and rebalances product frames around hot `Comp`/`Case` paths.
- **Constant folding & specialization:** Folds closed deterministic sub-expressions via `BitMachine`, propagates partial-constant tags globally without duplication, and applies budgeted value-sensitive specialization pruned against estimated Liquid transaction weight (using static type-derived witness sizes).
- **Windowed equality saturation (`egg`):** Runs bounded e-graph saturation on hot sub-DAGs for both BitMachine cost and DAG-sharing wire size.
- **Code-size & outlining passes:** Compresses large constant words into Core constant jets/pairs, folds symmetric helper trees, and gates every major stage against Liquid `tx_weight_wu` non-regression.

See [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) for pass details and [docs/DEAD_ENDS.md](docs/DEAD_ENDS.md) for discarded approaches.

## Verification & Formal Proofs

Every benchmark in the corpus is checked through:

1. Wire encoding and decoding round-trip with matching `IHR`/`CMR`.
2. Rust `BitMachine` execution and consensus cost bounds.
3. In-process C `libsimplicity` `CHECK_ALL` verification and exact Rust/C cost parity.
4. Negative witness bit-flip tamper checks on spend-time pruned programs.
5. Unit tests (including witness-value independence) and randomized differential fuzzing against `BitMachine`.

In parallel, `lean/SimplicityOpt/` provides a zero-Mathlib Lean 4 formalization of the 9 combinators with partial failure semantics, constructive soundness proofs for core rewrite rules and cost lemmas, a typed proof-certificate checker (`Cert.sound`), and full-program algebraic certificates for 8 small corpus contracts. All audited Lean declarations compile with `-DwarningAsError=true` and depend only on constructive axioms (`propext`, `Quot.sound`). See [docs/PROOFS.md](docs/PROOFS.md) for the dependency graph and coverage boundaries.

## Limitations & Gaps

- **Simplicity Object Format (SOF) support:** `simplicity-opt` supports witness-free `CommitNode` (`f : P → 1`) optimization and draft SOF JSON v0 (`SimplicityHL#468` / `rust-simplicity#422`, with input tolerance for `SimplicityHL#486`), tested for interoperability with `rust-simplicity#422`'s `simplicity-object` crate. Because SOF is still an active draft spec, compiling `.simf` files that reference `param::` inside helper functions (outside `main`) requires upstream IR-1 compiler support; the standalone `opt-file` command still wraps `RedeemNode` for single-file spend benchmarking.
- **Formal proof boundary:** Lean 4 proves core combinator rewrite laws, cost lemmas, and full-program algebraic certificates for 8 small contracts (`hl_cat`, `hl_p2pk`, `hl_modules`, `groth16_fp_mul`, `hl_p2pkh`, `hl_ctv`, `hl_htlc_complete`, `hl_sighash_none`). Those 8 certificates are emitted by a separate proof-producing algebraic simplifier (`src/cert.rs`), not by the full 11-pass optimizer pipeline. Jet peepholes, constant propagation/specialization, frame rebalancing, word compression, outlining, large SHRINCS/Lamport rewrites, and the manual `C/jets.c` jet-totality allowlist are currently verified empirically, not end-to-end in Lean.
- **Compile-time `CMR` changes:** Like any compiler optimizer, `simplicity-opt` produces a new program `CMR`/`IHR` and must run at compile time before funding an address.
- **Pure literal examples:** Five `SimplicityHL` example files fold to `unit` (`1 B`) because they contain no witnesses and read no transaction environment jets.
- **Corpus coverage gaps:** `simple-groth16`'s 1.07 MB `groth16_multiplier` verifier decodes cleanly via `--include-big` but requires a matching regtest spending transaction sighash to pass `prune` and C `CHECK_ALL`; `simplicity-contracts` multi-UTXO contracts require issuance and blinding test harnesses.
- **Compile time and size tradeoffs:** Full optimization takes tens of seconds on large PQ verifiers (`shrincs_*`, `pq_lamport`). When eliminating large BitMachine annex padding, the optimizer intentionally allows unpruned program bytes to grow whenever total Liquid `tx_weight_wu` drops sharply.

## Quick Start

```bash
# 1. Clone pinned upstream Blockstream repositories
./scripts/setup_upstream.sh

# 2. Build the optimizer
cargo build --profile fast

# 3. Emit, optimize, and link Simplicity Object Format (SOF) JSON objects
./target/fast/simp-opt emit-sof upstream/SimplicityHL/examples/p2pk.simf -o p2pk.sof.json
./target/fast/simp-opt opt-sof p2pk.sof.json -o p2pk.opt.sof.json
./target/fast/simp-opt link-sof p2pk.opt.sof.json \
  --args upstream/SimplicityHL/examples/p2pk.args \
  --wit upstream/SimplicityHL/examples/p2pk.wit --tamper

# 4. Optimize a standalone SimplicityHL file directly
./target/fast/simp-opt opt-file upstream/SimplicityHL/examples/ctv.simf
./target/fast/simp-opt opt-file upstream/SimplicityHL/examples/p2pkh.simf \
  --wit upstream/SimplicityHL/examples/p2pkh.wit --tamper

# 5. Cache the 25-benchmark corpus and run all gates (tests, C CHECK_ALL, Lean, hygiene)
./target/fast/simp-opt build-cache
./scripts/loop.sh --strict
```

The standalone `opt-file` subcommand accepts optional `--args`, `--wit`, `--unstable`, `--tamper`, and `--out <path>` flags. The SOF commands support `--unstable`, `--no-opt`, `--args`, `--wit`, `--tamper`, `--lock-time-blocks`, and `--lock-time-seconds`. Running `./scripts/loop.sh --strict` requires Lean 4 (`elan`, using the toolchain in `lean/lean-toolchain`); `./scripts/loop.sh` skips the Lean check if `lake` is not installed.

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT License](LICENSE-MIT) at your option. Preprocessed benchmark sources under [benchmarks/corpus_src/](benchmarks/corpus_src/README.md) are derived from `BlockstreamResearch/shrincs-simplicity-verifier` (CC0-1.0).
