# Full 25-Benchmark Results

Measured with `./target/fast/simp-opt opt --tamper --save benchmarks/latest.json` against the pinned commits in [../benchmarks/upstream_pins.json](../benchmarks/upstream_pins.json).

Optimization runs **strictly on the unpruned DAG** (`item.unpruned`) with no `ElementsEnv` and no inspection of witness values. Spend-time pruning, BitMachine execution, C `libsimplicity` `CHECK_ALL`, and witness bit-flip tamper checks run afterward against each entry's spending witness and environment.

- **Shared SHRINCS unpruned `CMR`:** `3f7a4e8e5189c4c4684a24701e03c9fdcf402234d795531eb6cbec227534eb79` (checked automatically on every `simp-opt opt` run to match identically between `shrincs_stateful` and `shrincs_stateless`).
- **Verification:** 25/25 pass wire round-trip (`IHR`/`CMR`), Rust `BitMachine`, C `CHECK_ALL`, exact Rust/C cost parity, and witness-tamper rejection parity.

| Benchmark | Unpruned B (b→o) | Pruned B (b→o) | Wit B | mWU (b→o) | mWU Δ | Annex Pad (b→o) | Liquid WU (b→o) | WU Δ | Tamper | C-OK |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | :---: |
| `shrincs_stateful` | 4,862 → 9,753 | 2,905 → 5,495 | 1,162 | 18,847,005 → 5,481,094 | -70.9% | 14,654 → 0 B | 18,798 → **6,731** | **-64.2%** | 3→3 | PASS |
| `shrincs_stateless` | 4,862 → 9,753 | 4,101 → 7,489 | 4,393 | 49,091,111 → 14,984,216 | -69.5% | 40,471 → 2,976 B | 49,042 → **14,935** | **-69.5%** | 3→3 | PASS |
| `pq_lamport` | 686 → 6,344 | 715 → 6,376 | 24,608 | 3,352,961,464 → 25,809,870 | -99.2% | 3,327,510 → 0 B | 3,352,912 → **31,058** | **-99.1%** | 1→1 | PASS |
| `hl_hash_loop` | 484 → 364 | 497 → 364 | 0 | 8,045,103 → 16,959 | -99.8% | 7,424 → 0 B | 7,996 → **436** | **-94.5%** | 0→0 | PASS |
| `hl_fee_bump` | 447 → 301 | 412 → 267 | 64 | 177,556 → 98,792 | -44.4% | 0 → 0 B | 548 → **403** | **-26.5%** | 3→3 | PASS |
| `hl_sighash_all_acp` | 253 → 164 | 253 → 164 | 64 | 242,565 → 83,850 | -65.4% | 0 → 0 B | 389 → **298** | **-23.4%** | 3→3 | PASS |
| `hl_sighash_all_apo` | 266 → 181 | 266 → 181 | 64 | 264,814 → 88,428 | -66.6% | 0 → 0 B | 402 → **315** | **-21.6%** | 3→3 | PASS |
| `hl_sighash_single` | 234 → 154 | 234 → 154 | 64 | 215,137 → 80,851 | -62.4% | 0 → 0 B | 368 → **288** | **-21.7%** | 3→3 | PASS |
| `hl_sighash_none` | 177 → 114 | 177 → 114 | 64 | 187,139 → 79,107 | -57.7% | 0 → 0 B | 311 → **248** | **-20.3%** | 3→3 | PASS |
| `hl_hodl_vault` | 287 → 187 | 287 → 187 | 136 | 166,343 → 129,775 | -22.0% | 0 → 0 B | 495 → **393** | **-20.6%** | 3→3 | PASS |
| `hl_ctv` | 178 → 132 | 178 → 132 | 0 | 135,477 → 35,547 | -73.8% | 0 → 0 B | 248 → **202** | **-18.5%** | 0→0 | PASS |
| `hl_p2ms` | 287 → 219 | 287 → 219 | 129 | 274,558 → 190,920 | -30.5% | 0 → 0 B | 488 → **418** | **-14.3%** | 3→3 | PASS |
| `hl_htlc_complete` | 248 → 192 | 210 → 163 | 97 | 91,210 → 67,206 | -26.3% | 0 → 0 B | 377 → **330** | **-12.5%** | 3→3 | PASS |
| `hl_last_will_inherit` | 403 → 337 | 236 → 194 | 65 | 72,499 → 63,060 | -13.0% | 0 → 0 B | 371 → **329** | **-11.3%** | 3→3 | PASS |
| `hl_p2pkh` | 107 → 78 | 107 → 78 | 96 | 74,620 → 62,032 | -16.9% | 0 → 0 B | 273 → **244** | **-10.6%** | 3→3 | PASS |
| `hl_presigned_vault` | 145 → 124 | 131 → 108 | 65 | 65,707 → 58,223 | -11.4% | 0 → 0 B | 266 → **243** | **-8.6%** | 3→3 | PASS |
| `hl_escrow_timeout` | 357 → 245 | 129 → 109 | 65 | 66,087 → 58,423 | -11.6% | 0 → 0 B | 264 → **244** | **-7.6%** | 3→3 | PASS |
| `hl_transfer_timeout` | 183 → 132 | 175 → 148 | 129 | 129,746 → 115,794 | -10.8% | 0 → 0 B | 374 → **347** | **-7.2%** | 3→3 | PASS |
| `groth16_fp_mul` | 246 → 238 | 246 → 238 | 64 | 22,994 → 19,746 | -14.1% | 0 → 0 B | 380 → **372** | **-2.1%** | 3→3 | PASS |
| `hl_p2pk` | 44 → 43 | 44 → 43 | 64 | 52,112 → 51,912 | -0.4% | 0 → 0 B | 178 → **177** | **-0.6%** | 3→3 | PASS |
| `hl_array_fold` \* | 158 → 1 | 158 → 1 | 0 | 28,436 → 100 | -99.6% | 0 → 0 B | 228 → 71 | -68.9% | 0→0 | PASS |
| `hl_cat` \* | 68 → 1 | 68 → 1 | 0 | 6,763 → 100 | -98.5% | 0 → 0 B | 138 → 71 | -48.6% | 0→0 | PASS |
| `hl_modules` \* | 75 → 1 | 75 → 1 | 0 | 7,798 → 100 | -98.7% | 0 → 0 B | 145 → 71 | -51.0% | 0→0 | PASS |
| `hl_pattern_matching` \* | 111 → 1 | 136 → 1 | 0 | 11,211 → 100 | -99.1% | 0 → 0 B | 206 → 71 | -65.5% | 0→0 | PASS |
| `hl_raw_hash` \* | 461 → 1 | 461 → 1 | 0 | 150,843 → 100 | -99.9% | 0 → 0 B | 533 → 71 | -86.7% | 0→0 | PASS |

\* These 5 `SimplicityHL` examples are pure input-independent `1 → 1` literal `assert!(...)` checks with no witnesses and no transaction environment reads; closed-deterministic constant folding evaluates their expressions and folds `verify(true)` to `unit` (`1 B`, `100 mWU`).

## Historical SHRINCS Context

The upstream [`shrincs-simplicity-verifier`](https://github.com/BlockstreamResearch/shrincs-simplicity-verifier) report originally published Liquid weights of 37,755 WU (stateful) and 92,450 WU (stateless). Later upstream `SimplicityHL` improvements brought the pinned HEAD baseline down to 18,798 WU and 49,042 WU. On top of that HEAD baseline, `simplicity-opt` reduces total weight to **6,731 WU** (stateful, -64.2% vs HEAD, -82.2% vs published) and **14,935 WU** (stateless, -69.5% vs HEAD, -83.8% vs published) while emitting a single shared unpruned `CMR`.

## Excluded Upstream Programs

- **`groth16_multiplier` (`upstream/simple-groth16/examples/multiplier/verifier.uprog`, 1.07 MB):** Decodes cleanly via `simp-opt build-cache --include-big` into `.cache/big/`, but enforces a specific regtest spending transaction `sighash` and therefore fails `prune` under a dummy `ElementsEnv`.
- **`simplicity-contracts` (`options.simf`, `option_offer.simf`):** Require full multi-UTXO issuance and blinding transaction fixtures not modeled by `EnvSpec`.
