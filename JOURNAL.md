# Research & Engineering Journal (`simplicity-opt`)

Historical development notes recording optimization experiments, discarded approaches, and fixed bugs. Sections 1–13 reflect early pruned-DAG measurements prior to switching to unpruned compile-time optimization in Section 14 (see [README.md](README.md) and [docs/BENCHMARKS.md](docs/BENCHMARKS.md) for current unpruned results).

## 1. Summary Progression (Verified `tx_weight_wu`, Lower Is Better)

| Target | Published | HEAD (`base`) | Iter 1 | Iter 2 | Iter 3 | Iter 4 | Iter 5 | Iter 6 | Iter 7 | Iter 8 | vs. HEAD | vs. Published |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `shrincs_stateful` | 37,755 WU | 18,798 WU | 9,573 WU | 8,026 WU | 6,651 WU | 6,627 WU | 6,274 WU | 6,028 WU | 6,028 WU | **6,028 WU** | **-67.9%** | **-84.0% (6.26×)** |
| `shrincs_stateless` | 92,450 WU | 49,042 WU | 24,226 WU | 21,406 WU | 20,035 WU | 18,572 WU | 18,510 WU | 18,451 WU | 18,451 WU | **18,428 WU** | **-62.4%** | **-80.1% (5.02×)** |
| `hl_hash_loop` | — | 7,996 WU | 2,923 WU | 1,986 WU | 1,881 WU | 1,723 WU | 1,723 WU | 1,723 WU | 1,723 WU | **1,723 WU** | **-78.5%** | — |
| `pq_lamport` | — | 3,352,912 WU | 1,727,901 WU | 1,643,858 WU | 1,459,818 WU | 926,540 WU | 208,866 WU | 73,262 WU | 41,987 WU | **29,186 WU** | **-99.1%** | — |

All 25/25 corpus benchmarks pass wire round-trip (`IHR`/`CMR`), Rust `BitMachine`, C `libsimplicity` `CHECK_ALL`, and exact witness-tamper parity (`tamper_opt == tamper_base`).

---

## 2. Notable Successes

1. **Unified `UseMask::SumTag` + `out_mask` propagation (`passes/const_prop.rs`):**
   - Collapsed four separate `compute_useful_mask*` routines into a single unified `compute_useful_mask_unified` with explicit `UseMask::SumTag` (preventing sum tags from escalating to `All` across `Comp`/`Case`), value-aware short-circuiting on `all_*`/`some_*`/`is_zero_*`/`eq_*`, depth cap `256`, and shared `eval_memo`.
   - Propagating `out_mask` through `SpecCtx::spec` and `filter_useful` unlocked full `map_arr_64` specialization on `shrincs_stateful` (`Jet(sha_256_block)` dropped `283 -> 212` when unbounded).

2. **`PVal::Domain2(u8)` 4-bit mask + type-exact `refine_env_on_sum_opt`:**
   - Tracking the exact subset of possible `u2` values (`0..4`) with canonicalization of singletons and axis-aligned pairs enables `for_while` 4th-arm exhaustion and nested sum-returning `for_while` refinement.
   - Making `refine_env_on_sum_opt` single-environment and type-exact (removing `outer_env`) both fixed a subtle soundness bug and saved an additional `-152 WU` on `shrincs_stateful` (`6,803 -> 6,651 WU`) and `-62 WU` on `shrincs_stateless` (`20,097 -> 20,035 WU`).

3. **O(1) `Final::tmr()` equality & memo-cap bailout (>20× optimizer speedup):**
   - `sample` profiling showed `shrincs_stateless` spent >50% of CPU inside `simplicity::types::Final::to_string()`, which walks types with `NoSharing` (exponential in depth).
   - Replacing `.to_string()` comparisons with O(1) `a == b` (`Final::PartialEq` compares 32-byte `Tmr`) and `DagIr::type_ids: HashMap<Tmr, usize>` reduced end-to-end runtime by >20×:
     - `shrincs_stateful`: `39.4s -> 1.62s` (~24× faster)
     - `shrincs_stateless`: `>120s timeout -> 5.89s` (>20× faster)
     - `hl_hash_loop`: `5.4s -> 0.27s` (~20× faster)
     - `pq_lamport`: `>480s hang -> 20s` (with memo-cap bailout in `eval_with_env_shallow`)
     - Full `./scripts/loop.sh --strict` (build + 18 unit + 3 fuzz + 25 benchmarks + tamper + Lean + hygiene): **`~41s`** (`opt` stage alone: `19.4s`).

4. **`loop_opt` A/B audit (keep vs. delete):**
   - Tested `--no-loop-opt` against default on `shrincs_stateful` and `hl_hash_loop`:
     - `shrincs_stateful`: default `6,803 WU` / `4,961 B` vs `--no-loop-opt` `7,430 WU` / `5,440 B` (before the `refine_env_on_sum_opt` cleanup; **`loop_opt` saved `-627 WU` and `-479 B`**).
     - `hl_hash_loop`: identical (`2,003 WU` at the pre-`(16_000, 1_500)` budget).
   - Verdict: keep `loop_opt` enabled by default.

5. **Codebase simplification & zero compiler warnings:**
   - Replaced deprecated `.encode_to_vec()` with `.to_vec_with_witness()` across `corpus.rs`, `cost.rs`, and `verify.rs`.
   - Removed dead `is_folding_jet` (`const_prop.rs`), unused `Arc`/`FinalType` imports (`loop_opt.rs`), and dead `CTerm::src_ty` / `mut reg_ty` (`cert.rs`).
   - Factored shared `pub(crate) fn ir_cost` and `pub(crate) fn ty_eq` in `passes/mod.rs`, removing duplicate definitions across 8 pass modules.
   - Result: **0 compiler warnings** in both `cargo build --profile fast` and `cargo test --profile fast`.

6. **Constructive Lean 4 verification growth:**
   - Zero-Mathlib Lean 4 (`v4.33.1`, `autoImplicit := false`, `warningAsError := true`) expanded from 66 to **77 audited constructive theorems** (`0 sorry`, `0 native_decide`, `0 Classical.choice`) in `AxiomCheck.lean` (`check_lean.sh` passes in `5.7s`).
   - Full-program certified contracts expanded from 4 to **8**: `Full_hl_cat` (1 step), `Full_hl_p2pk` (0 steps), `Full_hl_modules` (3 steps), `Full_groth16_fp_mul` (4 steps), `Full_hl_p2pkh` (2 steps), `Full_hl_ctv` (1 step), `Full_hl_htlc_complete` (7 steps), `Full_hl_sighash_none` (2 steps).
   - Added `Rules.comp_pair_unit_case_l/r`, `Rules.case_refine_bit_l/r`, `Rules.for_while_u2_exhaust`, `cost_case_dead_arm_lt`, `cost_comp_pair_distrib_saving`, and `Cert.{envNarrow,compPairInjlAssertl,compPairInjrAssertr,compCaseAssertlInjl}`.

---

## 3. Soundness Bugs Caught & Fixed (Key Lessons)

All three bugs below passed C `CHECK_ALL` on the valid witness; **witness-tamper parity** and **Lean 4 typechecking** caught them.

1. **`frame_opt::try_passthrough_elim` dropping `may_fail` when `kept_slots == 0`:**
   - **Symptom:** `pq_lamport` reported `tamper_base=1, tamper_opt=0` (`MESSAGE_HASH` offsets `0:R 1:R 15:R 31:R` flipped to `0:A 1:A 15:A 31:A`) even though `vs_base=IDENTICAL` and C `CHECK_ALL` passed.
   - **Cause:** `match eq_1(bit, 0) { true => key1, false => key2 }` pruned to `AssertL(select_key1, cmr_key2)`. `compute_passthrough` marked `key1` as a `Drop`-prefixed passthrough, so `keep_d = Demand::None` and `kept_slots == 0`. Checking `kept_slots <= 1` routed into `emit_direct_over_outer`, which never emits `slim_call` when `kept_slots == 0`, silently dropping the `AssertL` guard enforcing `bit == 0`.
   - **Fix:** Only enter `emit_direct_over_outer` when `kept_slots == 1 || (kept_slots == 0 && f1_slim.effects.is_droppable())` (and emit `unit` for `Demand::All` on `Unit` types). Added regression test `passthrough_elim_never_drops_may_fail_when_kept_slots_zero`.
   - **Takeaway:** Always keep witness-tamper parity (`tamper_opt == tamper_base`) in `--strict` and investigate any mismatch even when C `CHECK_ALL` passes.

2. **`const_prop::refine_env_on_sum_opt` `Unknown == Unknown` cross-type leak:**
   - **Cause:** Comparing `local_env == outer_env` returned `true` whenever both were `PVal::Unknown` regardless of type, leaking inner `Take`/`Drop`/`Case` refinements onto outer slots (and intersecting mismatched types in the `else` branch).
   - **Fix:** Rewrote `refine_env_on_sum_opt` (and `extract_pure_cond_refine`) to single-environment type-exact propagation using `pull_back_pval`. Added regression test `refine_env_drop_unknown_never_leaks_to_outer`.

3. **`const_prop::PVal::to_domain2_mask` matching arbitrary `(bool, T)` pairs as `u2`:**
   - **Cause:** `Pair(bit, Unknown)` matched `to_domain2_mask()` even when the right component was `u8`/`u256`, risking collapse into `Word(1, ..)` or `Domain2(m)`.
   - **Fix:** Guarded `refine_bit`, `intersect`, `meet`, and `provably_neq` so `Domain2` logic only fires when an operand is already `Domain2(_)` (or `Word(1, _)` for `intersect`/`meet`). Added `is_bit_ty`/`is_u2_ty` checks in selector extraction and a witness-reordering guard on `inline_comp`'s `(Drop, Take)` rule. Added regression test `domain2_never_corrupts_bool_u8_pair`.

4. **`Rules.lean` `case_refine_bit_l/r` ill-typed draft statement:**
   - **Cause:** First draft wrote `take iden` inside the left arm of `case`, assuming it evaluated to `Sum.inl ()` rather than `()`.
   - **Fix:** Lean rejected the proof immediately; restated soundly over a duplicated copy of the scrutinee bit in context (`comp (pair (take iden) iden) (case ...)`).

---

## 4. Losses, Dead-Ends & Pareto Cliffs

1. **Liquid's `cost == size` Pareto cliff (`tx_weight_wu = max(progB + witB + 74, ceil(mWU / 1000) - 50)`):**
   - `shrincs_stateful`: unbounded `map_arr_64` specialization reached **`6,184,129 mWU`** (`-67.2%` vs HEAD, `0 B` annex pad, `sha_256_block` `283 -> 212`), but `progB = 7,123 B + witB = 1,162 B + 74 = 8,359 WU` (> `6,651 WU`). Properly rejected by `est_tx_wu`.
   - `shrincs_stateless`: adding intermediate budget `(160_000, 14_000)` cut `mWU` to **`17,555,697`** (`-64.2%`), but grew `progB` to `15,782 B` (`20,249 WU`, `+152 WU` worse than `20,035 WU` without it). Reverted `(160_000, 14_000)`.
   - `hl_hash_loop`: full specialization hit `1,018,871 mWU` (`-87.3%`) at `3,176 B` (`3,250 WU`). Adding `(16_000, 1_500)` between `(12_000, 1_000)` and `(20_000, 2_000)` landed at `1,881 WU` (`1,665,878 mWU`, `1,809 B`, `0 B` pad).

2. **`eval_with_env_shallow` unmemoized-cap hang (`const_prop.rs`):**
   - When `memo.len() >= 120_000`, the function stopped inserting into `memo` without returning, turning DAG traversal on `pq_lamport` into exponential unmemoized recursion up to `depth = 256` (`>480s` hang). Adding `|| memo.len() >= 120_000` to the early-exit guard brought `pq_lamport` down to `~20s`.

3. **Simplicity jet & peephole pitfalls:**
   - `left_pad_low_2_8` does not exist in Simplicity (`InvalidJetName`); only power-of-2 pad jets exist (`left_pad_low_2_4`, `left_pad_low_4_8`).
   - Standalone `subtract_8(3, zext_u2(x))` rewrite using `complement_1 × 2` costs more than `subtract_8` on its own; it only wins when projected to low `u2` via `Drop^3(Iden)` (`jet_opt.rs` Rule C).
   - `passes/mod.rs` originally compared `before` against post-cleanup `r2`, discarding `const_prop`'s lower-WU `r` on `shrincs_stateful`; fixed by selecting `accept_if_better_wu(ir, r, r2)` first.
   - `sctx.new_nodes` undercounted on budgets `2..5` when computed as `ir.len().saturating_sub(orig_len)` because `DagIr` hash-conses nodes; fixed to increment whenever `final_node != node`.
   - `sha_256_ctx_8_add_*` and `sha_256_ctx_8_finalize` are non-total (`upstream/simplicity/C/jets.c:1255,1362,1378`).

4. **Big corpus constraints:**
   - `groth16_multiplier` (`verifier.uprog`, 1.07 MB) binds to regtest `sighash: 7bdb6bdf3947f889994c46a1c5e4fe3151e8ad37a8f53d9c8bfa89b61aa50873`; needs a matching `ElementsEnv` fixture to run C `CHECK_ALL`.
   - `simplicity-contracts` (`options.simf`, `option_offer.simf`) require full multi-UTXO issuance/blinding transactions.

---

## 5. Iteration 4 Results, Fixes & Lessons

Full strict gate (`./scripts/loop.sh --strict`) passes in **27.5 s** (`opt`: **19.2 s**), **25/25 C `CHECK_ALL` PASS**, **25/25 exact tamper parity**, **11 wins / 0 regressions vs Iteration 3**, **21/21 unit + 3/3 diff-fuzz PASS**, **0 compiler warnings**, **81** audited constructive Lean 4 theorems (`Rules.lean`: 60).

1. **P0 soundness fix in `frame_opt::try_passthrough_elim`:**
   - When `kept_slots == 0`, both `effects` checks inspected `f1_slim` instead of `slim_call`, missing `arg1`'s `may_fail` guard when `--no-algebraic` was active.
   - Fixed both checks to `ir.get(slim_call).effects` and added unit test `passthrough_elim_never_drops_arg1_may_fail_when_kept_slots_zero`.
   - Re-ran all 5 single-pass `--no-*` ablations on `pq_lamport`: all 5 now report `tb=1, to=1, c_ok=True` (`--no-algebraic`: `1,470,228,035 mWU`, confirming the pre-fix `1,161M mWU` anomaly was caused by this bug).

2. **`size_opt` + size-mode `egraph` (wire-byte wins on size-bound targets):**
   - Added `crates/simplicity-opt/src/passes/size_opt.rs` (wire-bit DP `compress_word` using `sha_256_iv`, half-duplicate `pair(h, h)`, pad jets, and recursive `pair(hi, lo)` split).
   - Added `CostMode::{Mwu, Size}`, `is_duplicable` guard on `comp-case-dist`, and `run_egraph_for_size` in `passes/egraph.rs`.
   - Combined with `accept_if_better_wu_allow_cost_tradeoff`, cut `hl_hash_loop` **`1,881 -> 1,723 WU` (`-158 WU`)**, `hl_fee_bump` **`465 -> 426 WU` (`-39 WU`)**, `hl_raw_hash` **`438 -> 430 WU` (`-8 WU`)**, `hl_p2ms` `-3`, `hl_last_will_inherit` `-2`, `hl_sighash_all_apo` `-2`, `hl_sighash_single` `-2`, `hl_hodl_vault` `-1`.

3. **Unconditional `comp_pair_iden_const` fusion (Lean 4 + `algebraic.rs`) & opaque-`rh` phase-ordering lesson:**
   - Proved 4 constructive theorems in `Rules.lean` (`comp_pair_iden_comp_unit`, `comp_pair_comp_unit_iden`, `comp_comp_pair_iden_comp_unit`, `comp_comp_pair_comp_unit_iden`; `comp_comp_pair_iden_comp_unit` depends on **zero axioms**).
   - Initial Pattern 3 fired on compound `rh` inside `comp f (comp (pair iden side) rh)`, colliding with `wiring_inline` and regressing `hl_htlc_complete` `330 -> 333 WU` (`--no-algebraic` gave `330 WU`). Restricting Pattern 3 to direct opaque consumers (`Jet`, `Case`, `AssertL`, `AssertR`, `Disconnect`) restored `hl_htlc_complete` to `330 WU` while retaining the size-bound wins.

4. **Post-tail Pareto-knee search, `is_pure_wiring_or_const`, & `pq_lamport` reduction:**
   - Skipping `Unit`/`Word`/`is_pure_wiring_or_const` (`<=24` nodes) when counting `sctx.new_nodes` and upgrading `pq_lamport`'s single budget to `(2_500_000, 350_000)` reduced `pq_lamport` **`1,459,818 -> 926,540 WU` (`-533,278 WU` / `-36.5%` vs Iter 3, `-72.4%` vs HEAD, `padB 1,431,444 -> 891,302 B`)**.
   - Returning up to 3 spaced Pareto candidates (`run_const_prop_candidates`) and evaluating `run_post_const_prop_tail` on each with post-tail cost adjustment (`86%`) and `eff_hi = new_nodes.min(max_new_nodes)` reduced `shrincs_stateless` **`20,035 -> 18,572 WU` (`-1,463 WU`, `padB 5,170 -> 833 B`, `-79.9%` / `4.98×` vs published)**.

5. **Witness-independent `Case`-pruning overhead model (`9 B / extra Case`):**
   - `shrincs_stateful` and `shrincs_stateless` showed large pruning bloat when unrolling witness-dependent loops (`shrincs_stateful` unpruned `5,019 ->` pruned `5,735 B` = `+716 B`; `shrincs_stateless` unpruned `12,128 ->` pruned `13,269 B` = `+1,141 B`) because each unexecuted `Case` arm is replaced by a 32-byte `Hidden(cmr)` hash by upstream `rust-simplicity::RedeemNode::prune(env)`.
   - Initial `26 B / extra Case` estimate overcounted surviving/shared `Case`s and pushed `shrincs_stateful` to `7,028 WU` and `shrincs_stateless` to `19,004 WU`. Calibrating to the empirical `9 B / extra Case` (`wit_bytes > 0`, without peeking at `env`) and `95/105` Pareto spacing landed `shrincs_stateful` at **`6,627 WU`** (`-24 WU` vs Iter 3, `mWU 6,676,254`, `progB 5,065 B`, `padB 323 B`) and `shrincs_stateless` at **`18,572 WU`** (`-1,463 WU` vs Iter 3).

---

## 6. Iteration 5 Results, Fixes & Lessons

Full strict gate (`./scripts/loop.sh --strict`) passes in **60.05 s** (`opt`: **56.78 s**; `pq_lamport` ~55 s, other 24 benchmarks ~11–12 s), **25/25 C `CHECK_ALL` PASS**, **25/25 exact tamper parity**, **4 wins / 0 regressions vs Iteration 4**, **24/24 unit + 3/3 diff-fuzz PASS**, **0 compiler warnings**, **83** audited constructive Lean 4 theorems (`Rules.lean`: 62).

1. **Memo-cache reset & `inline_comp` constant-pair splitting (`pq_lamport` `926,540 -> 208,866 WU`):**
   - `SpecCtx::filter_useful` and `SpecCtx::spec_inner` previously stopped inserting into `eval_memo` / `mask_memo` once saturated during long loops, degrading mask precision permanently for the remainder of the specialization run. Clearing either cache at `>= 60_000` entries restored full specialization precision across all 256 iterations of `pq_lamport` while retaining single-call bailouts (`>100_000` / `>=120_000`).
   - Proved `Rules.comp_pair_const_l_pure` and `Rules.comp_pair_const_r_pure` in Lean 4 and added general constant-component pair splitting in `inline_comp`, reducing nested `array_fold` constant pairs directly to pure wiring.
   - Upgraded `pq_lamport`'s single budget to `(4_500_000, 500_000)`: `pq_lamport` fell **`926,540 -> 208,866 WU` (`-717,674 WU` / `-77.5%` vs Iter 4, `-93.8%` / `16.05×` vs HEAD, `padB 891,302 -> 165,365 B`, `tamper 1->1`)**.

2. **Zero-benefit `Case`-arm splitting guard (`shrincs_stateful` `6,627 -> 6,274 WU`, `shrincs_stateless` `18,572 -> 18,510 WU`):**
   - Added `worth_splitting_arm` in `const_prop.rs` (requires `cs < co` and `co - cs >= 300 || cs < 0.9 * co`), preventing tiny specializations from duplicating `Op::Case` arms and triggering 32-byte `Hidden(cmr)` pruning bloat.
   - Reduced `shrincs_stateful` **`6,627 -> 6,274 WU`** (`-353 WU` vs Iter 4, **`-66.6%` vs HEAD, `-83.4%` / `6.02×` vs published**, `mWU 6,323,711`, `progB 4,970 B`, `padB 323 -> 67 B`) and `shrincs_stateless` **`18,572 -> 18,510 WU`** (`-62 WU` vs Iter 4, **`-62.3%` vs HEAD, `-80.0%` / `4.99×` vs published**, `mWU 18,559,216`, `progB 13,382 B`, `padB 833 -> 658 B`).

3. **Closed-deterministic `const_fold` + widened `frame_opt` & `size_opt`:**
   - Relaxed `const_fold.rs` to fold closed deterministic (`!reads_env && !has_witness && !has_hidden`) `Unit -> Word/Unit` sub-expressions (`cost <= 500_000 mWU`) when `BitMachine::exec` succeeds; failing expressions (`verify(false)`) never fold.
   - Folded `hl_raw_hash` (a pure input-independent `assert!` test) **`430 -> 71 WU`** (`100 mWU`, `1 B`, `-99.9%` vs HEAD). Added unit tests `closed_sha256_ctx8_chain_folds_to_exact_u256`, `closed_failing_verify_false_never_folds`, and `inline_comp_splits_nested_const_pairs`.
   - Widened `frame_opt::try_cse_or_huffman` to `max_leaves = 24` and CSE `bit_width >= 8`, and enabled `size_opt` half-duplicate `pair(h, h)` at `n >= 4` (`u16+`).

---

## 7. Iteration 6 Results, Fixes & Lessons

Full strict gate (`./scripts/loop.sh --strict`) passes in **47.86 s** (`opt`: **39.97 s**, ~20% faster than Iteration 5's 60.05 s), **25/25 C `CHECK_ALL` PASS**, **25/25 exact tamper parity**, **3 wins / 0 regressions vs Iteration 5**, **26/26 unit + 3/3 diff-fuzz PASS**, **0 compiler warnings**, **85** audited constructive Lean 4 theorems (`Rules.lean`: 64).

1. **Lean 4 `passthrough_unit_guard` + `frame_opt` unit-guard elimination:**
   - Proved `Rules.passthrough_unit_guard_sound` (0 axioms) and `Rules.passthrough_unit_guard_unit_sound` (`AxiomCheck.lean`: 83 → **85** audited declarations).
   - Added `comp_with_sel` (O(1) `Take`/`Drop` hoisting), `wrap_unit_guard`, Case 1b and Shape B in `try_passthrough_elim`, a `<= 512`-node guard on local `algebraic::run_algebraic_once`, and unit test `passthrough_unit_guard_eliminates_wide_may_fail_frame`.
   - Factored `run_frame_opt_fixpoint` in `passes/mod.rs` (4 rounds pre-`egraph`, 10 rounds in tail pre-`loop_opt` and post-`egraph`).

2. **Two `env_narrow` bugs fixed (`pq_lamport` `208,866 → 73,262 WU`):**
   - `project_output(Demand::None)` previously wrapped non-droppable compound ops in `comp(node, unit)` without recursing, keeping wide (`u256`/`131,328`-bit) outputs alive inside `frame_opt` `Unit` guards. Recursing into children cut `pq_lamport` `208,866 → 75,526 WU`.
   - `remap_input` on `Op::Case`/`AssertL`/`AssertR` previously normalized `Demand::prod(Demand::All, dc_n)` against `Unit * C` on `bool = 1 + 1` arms instead of calling `remap_case_arm` (+ `Comp(l, r)` fallback). Fixing this cut `pq_lamport` `progB` `15,700 → 8,059 B` (`75,526 → 73,262 WU`, **`-135,604 WU / -64.9%` vs Iter 5, `-97.8% / 45.77×` vs HEAD, `dag_nodes 8,647 → 4,159`, `padB 165,365 → 40,518 B`, `cellsΔ -59.6%`**) and cut `shrincs_stateful` `cellsΔ` from `-61.1%` to **`-81.4%`**. Added unit test `env_narrow_remaps_bool_case_dropping_wide_dead_slot`.

3. **First-principles `est_pruned_metrics` + closed-loop post-tail damped-secant knee search:**
   - Replaced flat `per_case_bytes` heuristics and pre-tail cost ratio guessing (`est_post_tail_wu`) with `est_pruned_metrics` in `passes/mod.rs`: top-down single-execution `Case` multiplicity, bottom-up expected cost saving `|cl - cr| / 2`, top-down reachability probabilities `dead_prob`, type-erased structural `CmrKey` deduplication for expected `Hidden(cmr)` bytes, and normalized linearity-of-expectation subtraction of dead original bytes.
   - Replaced `run_const_prop_candidates` with `run_const_prop_with_tail` in `const_prop.rs`: coarse sweep (skipping redundant saturated budgets), bracket acquisition around the best pre-tail point, and up to 3 damped-secant iterations directly on post-tail `est_pruned_metrics`.
   - Raised `eval_memo` reset to `90_000` and trimmed `mask_memo` at `85_000` retaining `env.is_none()` entries.
   - **`shrincs_stateful`:** `6,274 →` **`6,028 WU`** (**`-246 WU` vs Iter 5, `-67.9%` vs HEAD, `-84.0% / 6.26×` vs published, `padB 67 → 0 B`, `sizeWU 6,028` vs `costWU 6,016`**).
   - **`shrincs_stateless`:** `18,510 →` **`18,451 WU`** (**`-59 WU` vs Iter 5, `-62.4%` vs HEAD, `-80.0% / 5.01×` vs published, `padB 658 → 29 B`, `costWU 18,451` vs `sizeWU 18,421`**; `est_pruned_metrics` predicted `exp_mwu = 18.76M` vs `18.50M` [1.38%] and `exp_pb = 14,231 B` vs `13,954 B` [1.98%], landing on `coord = 3,843`, `gap = 8`).

4. **Reverted blind heuristics during Iteration 6:**
   - Raising `worth_splitting_arm` to `2_500 || <70%` blocked valid specialization on `shrincs_stateless` (`18,728 → 18,907 WU`); reverted to `300 || <90%`.
   - Raising `per_case_bytes` post-tail to `16` rejected valid tail optimizations on both SHRINCS targets (`6,074 → 6,157` and `18,728 → 18,777`); replaced completely by `est_pruned_metrics`.

---

## 8. Iteration 7 Results, Fixes & Lessons

Full strict gate (`./scripts/loop.sh --strict`) passes in **50.89 s** (`opt`: **42.27 s**), **25/25 C `CHECK_ALL` PASS**, **25/25 exact tamper parity**, **8 wins / 0 regressions vs Iteration 6**, **29/29 unit + 3/3 diff-fuzz PASS**, **0 compiler warnings**, **88** audited constructive Lean 4 theorems (`Rules.lean`: 67).

1. **Lean 4 nested `Unit`-guard theorems (zero axioms each):**
   - Added `Rules.comp_pair_comp_unit_l_unit` (0 axioms), `Rules.comp_pair_comp_unit_r_unit`, and `Rules.comp_pair_comp_unit_l_drop` (`AxiomCheck.lean`: 85 → **88** audited declarations).

2. **`env_narrow`: `Comp(l, Unit)` wide-output narrowing & zero-bit `Unit`-guard tree flattening:**
   - `env_narrow` previously skipped `Op::Comp(l, r)` whenever `r == Op::Unit`, leaving `255` internal `131,328`-bit passthrough `wrap_unit_guard` frames alive inside `pq_lamport`'s `array_fold`. Adding `Comp(l, Unit)` narrowing (`project_output(l, Demand::None)`) in `run_env_narrow`, `remap_input`, and `remap_case_arm`, extending `try_collapse_unit_guard` to `bit_width() == 0` and nested `Unit`-guard pair trees, and extending `try_narrow_case_boundary` / `remap_case_arm` to `AssertL`/`AssertR` cut `pq_lamport` **`73,262 → 41,987 WU`** (**`-31,275 WU` / `-42.7%` vs Iter 6, `-98.7%` / `79.86×` vs HEAD, `mWU 73,311,356 → 35,728,348`, `padB 40,518 → 0 B`, `cellsΔ -59.6% → -81.0%`, `tamper 1→1`**).
   - Added unit tests `env_narrow_comp_unit_strips_wide_passthrough_guard_chain` and `env_narrow_flattens_nested_unit_guard_pair_tree`.

3. **Fixed inverted `is_size_bound` check + Core constant jets in `size_opt`:**
   - Changed `cost_wu + 50 < size_wu` to `cost_wu.saturating_sub(50) <= size_wu` in `passes/mod.rs` so `run_egraph_for_size` actually runs on size-bound targets (`hl_hash_loop` `1,762,142 → 1,762,041 mWU`).
   - Added `low_N`, `high_N`, and `one_N` (`n in 4..=6`) Core constant jet compression in `size_opt.rs` (+ unit test `size_opt_compresses_zero_and_one_u64_with_core_jets`), delivering 7 additional size-bound `SimplicityHL` wins: `hl_fee_bump` (`426 → 420 WU`, `-6`), `hl_last_will_inherit` (`330 → 326 WU`, `-4`), `hl_hodl_vault` (`396 → 393 WU`, `-3`), `hl_escrow_timeout` (`243 → 241 WU`, `-2`), `hl_htlc_complete` (`330 → 328 WU`, `-2`), `hl_transfer_timeout` (`349 → 347 WU`, `-2`), and `hl_presigned_vault` (`241 → 240 WU`, `-1`).

---

## 9. Iteration 8 Results, Fixes & Lessons

Full strict gate (`./scripts/loop.sh --strict`) passes in **46.91 s** (`opt`: **37.91 s**), **25/25 C `CHECK_ALL` PASS**, **25/25 exact tamper parity**, **2 wins / 0 regressions vs Iteration 7**, **31/31 unit + 3/3 diff-fuzz PASS**, **0 compiler warnings**, **88** audited constructive Lean 4 theorems (`Rules.lean`: 67).

1. **Composed `eff_pt = pt.compose(&arg1_pt)` in `frame_opt.rs` (simplifies code + unlocks multi-field `Prod` passthroughs):**
   - `build_slim_demand_pt` and `emit_direct_over_outer` previously matched only `PassthroughTree::Pass(outer_sel)` from `arg1_pt.select(in_sel)`, skipping every `PassthroughTree::Prod(...)` produced when `arg1` packed multiple narrowed fields. Composing `eff_pt = pt.compose(&arg1_pt)` once in `try_passthrough_elim`, removing `arg1_pt` from both helpers, and handling `PassthroughTree::Prod` inside `Demand::None` (plus `Pass` splitting inside `Demand::Prod`) fixed this and simplified `frame_opt.rs`.
   - Added unit test `passthrough_elim_resolves_composed_prod_arg_passthrough`.
   - **`pq_lamport`:** `41,987 →` **`29,186 WU`** (**`-12,801 WU` / `-30.5%` vs Iter 7, `-99.1%` / `114.88×` vs HEAD, `mWU 35,728,348 → 8,304,344 [-99.8% / 403.8×]`, `progB 17,305 → 4,504 B [-74.0%]`, `dag_nodes 9,279 → 2,588`, `cellsΔ -81.0% → -92.4%`, `padB 0 B`, `tamper 1→1`**). Only `4,504 B` of program bytes remain above the irreducible `24,682 WU` witness floor (`witB = 24,608 B + 74`).

2. **Memoized wide-frame `wiring_inline` + tightened secant early-stop guard:**
   - Added `(w, body)` memoization to `wiring_inline::push_wiring` (skipping caching budget-exhausted `None`s) and raised limits for `>= 1024`-bit frames to `(budget = 2048, max_depth = 36)`. Added unit test `wiring_inline_pushes_wide_selector_into_guard_pair_tree`.
   - Tightened the damped-secant early-stop guard in `const_prop.rs` from `lo_n + 60 >= hi_n || lo_gap <= 40 || (-hi_gap) <= 40` to `lo_n + 20 >= hi_n || lo_gap <= 15 || (-hi_gap) <= 15` so `shrincs_stateless` completed its 3rd secant step (`coord = 3,858`, `gap = -13`).
   - **`shrincs_stateless`:** `18,451 →` **`18,428 WU`** (**`-23 WU` vs Iter 7, `-62.4%` vs HEAD, `-80.1% / 5.02×` vs published, `mWU 18,477,329`, `progB 13,937 B`, `padB 29 → 23 B`, `cellsΔ -80.9%`**).

3. **Failed experiment logged & reverted:**
   - Deferring `env_narrow` past `frame_opt` (skipping `env_narrow` in `eval_budget` for `>100M mWU` and adding `run_frame_opt_decouple`) regressed `pq_lamport` from `41,987` to `43,834 WU` (`+1,847 WU`, `Iden(65892)` `8× → 67×`) because `env_narrow` must first drop dead loop counters (`new_idx : u8`) before `frame_opt` sees `kept_slots == 0`. Both changes were reverted.

---

## 10. Open Research Leads (Diminishing Returns Frontier)

- **24/25 benchmarks now have `padB == 0 B` (SIZE-bound).** Only `shrincs_stateless` has `23 B` of annex padding left (`18,428 WU`, `sizeWU = 18,404`).
- **`pq_lamport`:** `29,186 WU` (`progB = 4,504 B`, `witB = 24,608 B`, `mWU = 8,304,344`, `costWU = 8,255`, `sizeWU = 29,186`, `padB = 0 B`). Further `mWU` cuts yield zero Liquid weight reduction; only shrinking the remaining `4,504 B` of program bytes moves `tx_weight_wu`.
- **Non-optimizer expansion options:** extending `crates/simplicity-opt/src/cert.rs` beyond the algebraic core (`jet_opt` / `const_prop` / `frame_opt` + larger contracts), or adding a regtest `ElementsEnv` fixture for `groth16_multiplier`.

---

## 11. Iteration 9 — Lagrangian ROI `λ`-Pruning, Cross-`Case` `frame_opt`, and Gated Constant-Crossing Cursor Hoisting

Full strict gate (`./scripts/loop.sh --strict`) passes in **60.7 s** (`opt`: **43.11 s**), **25/25 C `CHECK_ALL` PASS**, **25/25 exact tamper parity**, **8 wins / 0 regressions vs Iteration 8**, **35/35 unit + 3/3 diff-fuzz PASS**, **0 compiler warnings**, **98** audited constructive Lean 4 theorems (`Rules.lean`: 77), **0 hygiene violations**.

1. **Global DAG-amortized Lagrangian ROI `λ`-pruning (`const_prop.rs`):**
   - Replaced the earlier DFS step-cutoff `coord` sweep + `TailSearch` (**-232 lines** deleted) with a single saturated specialization `(400_000, 80_000)` carrying alias-free `before_len` allocation-watermark provenance (`orig_map`), followed by `prune_sat_by_lambda` across a dense `λ` grid (`0..4000`) and up to 6 post-tail damped-secant iterations using `est_pruned_metrics`.
   - **`λ`-search beat `coord`-search on all 3 loop-heavy targets:**
     - **`shrincs_stateless`:** `18,428 →` **`16,918 WU`** (**`-1,510 WU` / `-8.2%` vs Iter 8, `-65.5%` vs HEAD, `-81.7% / 5.46×` vs published, `progB 13,937 → 12,259 B [-1,678 B]`, `mWU 18.48M → 16.97M`, `padB 191 B`, `cellsΔ -81.0%`**).
     - **`shrincs_stateful`:** `6,028 →` **`5,644 WU`** (**`-384 WU` / `-6.4%` vs Iter 8, `-70.0%` vs HEAD, `-85.1% / 6.69×` vs published, `progB 4,792 → 4,408 B [-384 B]`, `mWU 6.07M → 5.12M`, `padB 0 B`, `cellsΔ -81.4%`**).
     - **`hl_hash_loop`:** `1,723 →` **`1,466 WU`** (**`-257 WU` / `-14.9%` vs Iter 8, `-81.7%` vs HEAD, `progB 1,651 → 1,373 B [-278 B]`, `mWU 1.76M → 1.52M`, `CaseAssert 1.1% → 0.0%`, `padB 20 B`, `cellsΔ -61.6%`**).

2. **Lean 4 proofs (88 → 98 audited constructive declarations):**
   - Added 8 unconditional cursor-hoisting-across-constants lemmas (`pair_{take,drop}_{unit,comp_unit}_hoist` and symmetric duals) and 2 context-preserving frame-rebalancing theorems (`frame_rebalance_let_sound`, `frame_rebalance_case_sound`) in `lean/SimplicityOpt/Rules.lean`, registered in `AxiomCheck.lean`. Zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero warnings.

3. **Gated constant-crossing cursor hoisting (`algebraic.rs::run_cursor_hoist_over_const`):**
   - Unconditional hoisting inside `run_algebraic_once` won `-60 WU` on 6 `hl_*` contracts (`hl_htlc_complete -17`, `hl_last_will_inherit -14`, `hl_escrow_timeout -10`, `hl_presigned_vault -10`, `hl_fee_bump -8`, `hl_transfer_timeout -1`) and cut `pq_lamport` `mWU -23.7%`, but regressed `pq_lamport` (`+1,642 B`), `shrincs_*` (`+403/+464 B`), `hl_hash_loop` (`+37 B`), `hl_hodl_vault` (`+11 B`), and `hl_p2ms` (`+3 B`). Running it pre-`const_prop` also hid `Pair(Take(f), const)` behind `Take(Pair(f, const))` (`+1.17M mWU` on `shrincs_stateful` `sat_cand`).
   - Moved strictly post-`const_prop` before `size_opt` gated by `accept_if_better_wu_with_prune`, capturing zero-regression wins on `pq_lamport` (`29,186 → 29,168 WU`, `-18 WU`), `hl_escrow_timeout` (`241 → 240`), `hl_fee_bump` (`420 → 419`), `hl_last_will_inherit` (`326 → 325`), and `hl_p2ms` (`419 → 418`).

4. **Cross-`Comp` / `Case`-aware Huffman rebalancing (`frame_opt.rs`):**
   - Upgraded `analyze_leaf_uses` (with dense weight-preserving memoization) and `remap_leaf_paths` with `frame_pos: &[bool]`, handling `Comp(Pair(v, sel_F), body)`, `Case`, `AssertL`, and `AssertR` (9/9 unit tests passing).

5. **Bugs caught & logged (`docs/DEAD_ENDS.md` #29–30):**
   - Hash-consed literal aliasing in `orig_map` (`NodeId(1312) = Comp(Unit, Word(0b00))`) caused `hl_hash_loop` to fail at `lam=150.0` until `before_len` allocation-watermark provenance + `!is_pure_wiring_or_const(ir, u)` fixed it by construction.
   - `frame_opt::remap_leaf_paths` initially dropped outer `ir.take`/`ir.drop_` wrappers when recursing on non-empty `frame_pos`; caught immediately by unit test `huffman_rebalance_across_case_and_let_chain`.

6. **Post-Iteration-9 Profile Frontier (Iteration 10 targets):**
   - `shrincs_stateless` (`16,918 WU`, `padB 191 B`, `TakeDrop 27.2%`, `Comp 23.8%`, `Iden 23.0%`, `Jet 7.4%`, `12,259 B`, `5,125` nodes)
   - `shrincs_stateful` (`5,644 WU`, `padB 0 B`, `TakeDrop 24.5%`, `Comp 24.0%`, `Iden 22.3%`, `Jet 10.3%`, `4,408 B`, `1,990` nodes)
   - `hl_hash_loop` (`1,466 WU`, `padB 20 B`, `CaseAssert 0.0%`, `Iden(830) 16.3%`, `sha_256_ctx_8_add_1 12.5%` × 256 in a pure binary tree — prime target for `Ctx8` coalescing into `add_2/4/8/16/32` or `sha_256_block`)
   - `pq_lamport` (`29,168 WU`, `4,486 B` above `24,682 WU` witness floor, `2,587` DAG nodes — prime target for binary-tree re-sharing / parametric outlining)

---

## 12. Iteration 10 — `Ctx8` Binary-Tree Coalescing, `CostMode::Size` DAG Extraction, and `outline_opt`

Full strict gate (`./scripts/loop.sh --strict`) passes in **50.1 s** (`opt`: **41.90 s**), **25/25 C `CHECK_ALL` PASS**, **25/25 exact tamper parity**, **13 wins / 0 regressions vs Iteration 9**, **40/40 unit + 3/3 diff-fuzz PASS**, **0 compiler warnings**, **104** audited constructive Lean 4 theorems (`Rules.lean`: 83; 32 `#print axioms` lines), **0 hygiene violations**. **24/25** benchmarks now have `padB == 0 B` (only `shrincs_stateless` retains `191 B`).

1. **Lean 4 proofs (98 → 104 audited constructive declarations):**
   - Added 6 constructive theorems in `lean/SimplicityOpt/Rules.lean` and registered them in `AxiomCheck.lean`: `case_comp_hoist`, `pair_comp_factor_pure`, `pair_unit_assoc_unit`, `pair_unit_comm_unit`, `outline_pair_sound`, and `outline_comp_sound`. Zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero warnings.

2. **`Ctx8` stream coalescing (`add_K + add_K → add_{2K}`) & 1-block `sha_256_block` lowering (`jet_opt.rs`):**
   - Implemented `try_coalesce_ctx8_add` across Shapes 1–4b (including recursive `retarget_indep_for_jet`, `retarget_from_side`, and compound side expressions) plus gated `run_ctx8_to_block_opt` (`init → add_K → finalize → sha_256_block` for `K ∈ {1,2,4,8,16,32}`), and expanded `const_prop::cleanup_and_size_cand` from 2 rounds to a fixpoint cap of 10 rounds so binary doubling finishes inside candidate evaluation.
   - Added 3 unit tests (`verify_ctx8_add_coalesce_valid_and_malformed`, `verify_ctx8_init_add_finalize_to_sha256_block`, `verify_ctx8_add_coalesce_chain_and_side_expr`).
   - **Verified wins:**
     - **`hl_hash_loop`:** `1,466 →` **`436 WU`** (**`-1,030 WU` / `-70.3%` vs Iter 9, `-94.5%` / 18.3× vs HEAD, `mWU 8,045,103 → 1,515,301 → 16,959 [-99.8% / 474.4×]`, `progB 497 → 1,373 → 364 B`, `padB 20 → 0 B`, `cellsΔ -82.0%`, `nodes 34`**).
     - **`hl_sighash_all_acp`:** `328 →` **`304 WU`** (`-24 WU / -7.3%`, `progB 194 → 170 B`, `mWU 105,421 → 87,345`).
     - **`hl_sighash_all_apo`:** `337 →` **`315 WU`** (`-22 WU / -6.5%`, `progB 203 → 181 B`, `mWU 106,504 → 88,428`).
     - **`hl_sighash_single`:** `310 →` **`297 WU`** (`-13 WU / -4.2%`, `progB 176 → 163 B`, `mWU 98,927 → 87,831`).
     - **`hl_sighash_none`:** `261 →` **`248 WU`** (`-13 WU / -5.0%`, `progB 127 → 114 B`, `mWU 90,203 → 79,107`).
     - **`hl_fee_bump`:** `419 →` **`409 WU`** (`-10 WU / -2.4%`, `progB 283 → 273 B`, `mWU 109,034 → 105,364`).
     - **`hl_last_will_inherit`:** `325 →` **`319 WU`** (`-6 WU`), **`hl_ctv`:** `207 →` **`202 WU`** (`-5 WU`), **`hl_presigned_vault`:** `240 →` **`235 WU`** (`-5 WU`), **`hl_htlc_complete`:** `328 →` **`324 WU`** (`-4 WU`), **`groth16_fp_mul`:** `374 →` **`372 WU`** (`-2 WU`), **`hl_p2pkh`:** `245 →` **`244 WU`** (`-1 WU`).

3. **`CostMode::Size`-only reverse distributivity, DAG-sharing extraction, and gated cursor-hoist tail (`egraph.rs`, `passes/mod.rs`):**
   - Restricted `case-comp-hoist` and `pair-comp-factor` to `CostMode::Size` (keeping `CostMode::Mwu` identical to Iteration 9), added a 2-pass top-down greedy DAG-sharing extractor (`build_dag_size`), switched both `run_egraph_for_size` gates to `accept_if_better_wu_with_prune`, and added a gated post-`size_opt` cursor-hoist + fixpoint + `frame_opt` + `egraph_size` + `size_opt` candidate for `<= 600`-node DAGs.

4. **Structural outlining pass (`outline_opt.rs`, 2 unit tests):**
   - Added bottom-up disjoint support-prefix rebasing (`fold_symmetric_pair_trees`) with per-round `(prog_bytes, unique_nodes)` selection and balanced zero-bit guard-tree trials, plus hash-consed constant-parameter anti-unification (`outline_const_param_groups`), placed strictly post-`size_opt` and gated by `accept_if_better_wu_with_prune`.
   - **`pq_lamport`:** `29,168 →` **`29,093 WU`** (`-75 WU` vs Iter 9, `-99.1% / 115.2×` vs HEAD, `progB 4,486 → 4,411 B`, `mWU 8,554,178`, `dag_nodes 2,587 → 2,531`, `cellsΔ -92.4%`).

5. **Bugs caught & logged (`docs/DEAD_ENDS.md` #31–33):**
   - Unconditional reverse distributivity in `CostMode::Mwu` regressed `shrincs_stateful` `+6 WU` (`5,644 → 5,650`).
   - `sha_256_ctx_8_init → add_K → finalize → sha_256_block` adds 64 B of IV+pad constants, rejected on size-bound contracts like `hl_htlc_complete`.
   - Placing `outline_opt` before `size_opt` gave it credit for `size_opt`'s savings and expanded `pq_lamport` (`29,168 → 29,246 WU`); moving it post-`size_opt` with per-round `(prog_bytes, unique_nodes)` selection and `pack < orig` / `body >= 4` guards turned it into a `-75 WU` win.

6. **Post-Iteration-10 Frontier (Iteration 11 targets):**
   - **`hl_hash_loop` (`436 WU`, `16,959 mWU`, `364 B`, `34` nodes):** Now a single closed constant `sha_256_ctx_8_init → add_256(0x00..0xff) → finalize → eq_256 → verify` chain; `const_fold` skips it only because `MAX_WORD_LOG2 = 10` (1,024 bits) while `0x00..0xff` is 2,048 bits (`n = 11`). Allowing `const_fold` to evaluate closed `Unit → u256`/`Unit → Unit` chains without coalescing the intermediate input to a single `Word` can collapse `hl_hash_loop` to `Unit` (`71 WU`, `-99.1% / 112.6×`).
   - **`shrincs_stateless` (`16,918 WU`, `padB 191 B`)** and **`shrincs_stateful` (`5,644 WU`, `padB 0 B`)**: `TakeDrop` (`24.5%–27.2%`), `Comp` (`23.8%–24.0%`), `Iden` (`22.3%–23.0%`).
   - **`pq_lamport` (`29,093 WU`, `4,411 B` above `24,682 WU` witness floor, `2,531` nodes).**

---

## 13. Phase 1 Cleanup & Iterations 11–12 — Zero Clippy Warnings, `AssertL`/`AssertR` Decoupling, and `zext` Strength Reduction

Full strict gate (`./scripts/loop.sh --strict`) passes in **48.2 s** (`opt`: **39.97 s** — fastest full strict gate yet), **25/25 C `CHECK_ALL` PASS**, **25/25 exact tamper parity**, **3 new wins / 0 regressions vs Iteration 10**, **45/45 unit + 3/3 diff-fuzz PASS**, **0 compiler & 0 clippy warnings** (`cargo clippy --profile fast --all-targets -- -D warnings`), **108** audited constructive Lean 4 theorems (`Rules.lean`: 87; 32 `#print axioms` lines), **0 hygiene violations**. Total codebase LOC shrank from `19,607` to **`19,410`** net lines even after adding 4 Lean theorems and 5 unit tests.

1. **Code cleanup & simplification (verified bit-identical to Iteration 10: 0 diffs across all 25 benchmarks):**
   - Added shared `DagIr::rebuild_with` / `DagIr::rebuild_node` in `crates/simplicity-opt/src/ir.rs`, replacing duplicated 40-line `Op::*` child-rebuild loops across 9 pass files (`outline_opt`, `jet_opt`, `algebraic`, `const_fold`, `egraph`, `loop_opt`, `size_opt`, `wiring_inline`, `frame_opt`).
   - Deduplicated `est_bytes`, `est_tx_wu`, and `is_size_bound` into `crates/simplicity-opt/src/passes/mod.rs` (using `.div_ceil`).
   - Deleted dead helpers (`cost::ty_bit_width`, `const_fold::_check_word_limit`), removed stale `#[allow(dead_code)]` on `frame_opt::as_sel_path`, bundled context structs (`DagSizeCtx`, `LiftCtx`, `ReconstructCtx`, `UsefulMaskCtx`), added `SpecMemo`/`RawSpecResult` aliases, derived `Default` on `EnvSpec`/`DemandCtx`, and cleared all 44 clippy warnings.

2. **Lean 4 proofs (104 → 108 audited constructive declarations):**
   - Added 4 constructive theorems in `lean/SimplicityOpt/Rules.lean` and registered them in `AxiomCheck.lean`: `assertl_comp_hoist`, `assertr_comp_hoist`, `comp_pair_assertr_swap_ctx`, and `comp_pair_assertl_swap_ctx`. Zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero warnings.

3. **Iteration 11 (`jet_opt.rs`, `const_fold.rs`, `const_prop.rs`):**
   - Generalized `retarget_indep_for_jet` through `Op::Comp` (exposing `unwrap(output_hash)` / `unwrap(input_utxo_hash)` pipelines to `Ctx8` coalescing) and added `eq_W(c, zext_u1(v))` strength reduction (`verify_eq_zext_u1_and_comp_indep_ctx8_coalesce`).
   - Added right-associated closed-deterministic prefix folding in `const_fold.rs` (`right_associated_closed_sha256_prefix_folds_to_word`).
   - Added duplicate-safe `lo_cand`/`hi_cand` tracking to the scalar `λ` secant loop in `const_prop.rs`.
   - **Verified wins vs Iteration 10:**
     - **`hl_sighash_single`:** `297 →` **`288 WU`** (`-9 WU / -3.0%`, `mWU 87,831 → 80,851`, `progB 163 → 154 B`, `cellsΔ -90.8%`).
     - **`hl_sighash_all_acp`:** `304 →` **`298 WU`** (`-6 WU / -2.0%`, `mWU 87,345 → 83,850`, `progB 170 → 164 B`, `cellsΔ -91.6%`).

4. **Iteration 12 (`algebraic.rs`, `jet_opt.rs`, `const_fold.rs`, `const_prop.rs`):**
   - Implemented `assertl_comp_hoist` / `assertr_comp_hoist` (for `Jet` tails) and `comp_pair_{assertr,assertl}_swap_ctx` (for `>= 64`-bit untouched contexts) in `algebraic.rs`, exposing `Ctx8` streams past `AssertL`/`AssertR` (`assertr_comp_hoist_and_swap_ctx_exposes_ctx8_stream`).
   - Generalized `is_zero_W`/`is_one_W` `zext` strength reduction (`m ∈ {1, 8, 16, 32}`) in `jet_opt.rs` (`verify_is_zero_and_is_one_zext`).
   - Removed the `!e.has_hidden` block from `const_fold::is_closed_deterministic` so live closed `AssertL`/`AssertR` sub-expressions fold while failing ones remain untouched (`closed_assertl_live_arm_folds_and_dead_arm_stays`).
   - Removed the slow mismatched 2-pass `cliff_band` pre-scan from `const_prop.rs` (`docs/DEAD_ENDS.md` #34).
   - **Verified win vs Iteration 11:**
     - **`hl_fee_bump`:** `409 →` **`396 WU`** (**`-13 WU / -3.2%`, `-27.7%` vs HEAD, `mWU 105,364 → 99,384 [-44.0% vs HEAD]`, `progB 273 → 260 B`, `Iden(830) 7× → 4×`, `frames 15 → 11`, `cellsΔ -56.9% → -68.4%`**).

5. **Verified Diminishing-Returns Frontier (post-Iteration-12):**
   - **`hl_hash_loop` (`436 WU`, `16,959 mWU`, `364 B`, `34` nodes, `padB = 0 B`):** Remains cleanly at `436 WU` under `ConstFoldMode::SubExpr` because `SubExpr` intentionally preserves the root `1 → 1` contract rather than folding it to `Unit`.
   - **`shrincs_stateless` (`16,918 WU`, `padB 191 B`)** and **`shrincs_stateful` (`5,644 WU`, `padB 0 B`):** `λ = 60.0` sits cleanly on the sharp Pareto edge (`shrincs_stateless` has `gap = +223` vs `-220` at `50.3` and `+2,011` at `51.2`; `shrincs_stateful` has `gap = -547` vs `+13` at `897.7` and `+1,962` at `941.2`).
   - **`pq_lamport` (`29,093 WU`, `4,411 B` above `24,682 WU` witness floor, `padB = 0 B`).**
   - **All other 16 non-trivial `hl_*`/`groth16` contracts (`padB = 0 B`):** `SIZE`-bound; `bip_0340_verify` / `sha_256_ctx_8_*` / `scalar_multiply` jets account for 37%–85% of runtime cost.

---

## 14. Unpruned Compile-Time Fix, Witness Independence & Pre-Publication Cleanup

During reader-perspective review before publishing, we caught that `main.rs` (`Cmd::Opt`, `Cmd::Profile`) and `cert.rs` (`emit_full_program_cert`) were feeding post-`prune(&env)` DAGs into `DagIr::from_redeem`, and `est_bytes` read concrete witness bit lengths (`w_bits`).

1. **True unpruned compile-time optimization:**
   - Switched `Cmd::Opt`, `Cmd::Profile --opt`, and `emit_full_program_cert` to optimize `&item.unpruned` before spend-time pruning.
   - Skipped `Ihr` deduplication in `DagIr::to_redeem` for `has_witness` subtrees so distinct witness IDs and concrete test values never alter DAG structure.
   - Replaced `w_bits` in `passes::est_bytes` with purely type-derived `static_wit_bytes`.
   - Added `opt_unpruned_cmr` verification ensuring `shrincs_stateful` and `shrincs_stateless` emit the exact same optimized unpruned `CMR` (`3f7a4e8e5189c4c4684a24701e03c9fdcf402234d795531eb6cbec227534eb79`).
   - Added unit test `passes::tests::optimize_is_witness_value_independent` (`46/46` unit tests + `3/3` diff-fuzz tests pass).
   - Verified unpruned-optimized headline results: `shrincs_stateful` `18,798 → 6,731 WU` (`-64.2%`), `shrincs_stateless` `49,042 → 14,935 WU` (`-69.5%`, better than pruned!), `pq_lamport` `3,352,912 → 31,058 WU` (`-99.1%`), `hl_hash_loop` `7,996 → 436 WU` (`-94.5%`).
2. **Standalone CLI & reproducibility:**
   - Added `simp-opt opt-file <file.simf> [--args] [--wit] [--unstable] [--tamper] [--out]` for running directly on arbitrary SimplicityHL files.
   - Pinned `scripts/setup_upstream.sh` to exact SHAs in `benchmarks/upstream_pins.json` (trimmed unused repos; added opt-in `--update`; fixed 1-char typo in `simplicity` pin SHA).
   - Removed local wrapper tooling and internal scratchpad files; added `sha256sum`/`shasum` portability, `LICENSE-MIT` / `LICENSE-APACHE`, `benchmarks/corpus_src/README.md`, and `.github/workflows/ci.yml`.
   - Reorganized docs under `docs/` (`BENCHMARKS.md`, `ARCHITECTURE.md`, `PROOFS.md`, `DEAD_ENDS.md`) and sanitized external/local references.
   - Rewrote `README.md` to be concise, honest about limitations/proof boundaries, and free of internal codenames or hype.

---

## 15. Simplicity Object Format (SOF) Support & Upstream Interop

In response to Blockstream's forum feedback pointing to `SimplicityHL#468` (SOF JSON v0), `SimplicityHL#485`/`#486`, and `rust-simplicity#422` (`simplicity-object`), added native witness-free `CommitNode` (`f : P → 1`) optimization and full SOF support without touching `upstream/`.

1. **Native `CommitNode`, named witnesses, and `P → 1` lifting (`ir.rs`, `cost.rs`, `passes/mod.rs`):**
   - Extended `Op::Witness` to carry optional `name: Option<String>` and `value: Option<Value>`.
   - Added `from_commit_named`, `to_commit`, `witnesses_no_sharing`, `right_nested_product`, `lift_params_to_input`, and `encoded_commit_bit_length`, switching `est_bytes` to `to_commit` (bit-identical across all 25 corpus benchmarks).
2. **SOF codec, compiler, optimizer, and linker (`sof.rs`, `main.rs`):**
   - Added `format_type_text`/`parse_type_text`, `jet_set_hash` (`SHA256(SHA256("Simplicity\x1fJetSet") || rows)`), `SofObject` (`sof_json: 0` output matching `#468`/`#422`; accepts `sof_version: 0` from `#486` on input), `optimize_sof`, `compile_simf_to_sof` (per-occurrence `__SOF_PARAM_<idx>_<NAME>` placeholder rewriting + binary witness-name probe + `lift_params_to_input`), `link_sof_const`, `satisfy_sof`, and CLI subcommands `emit-sof`, `opt-sof`, `link-sof`.
   - Added 6 SOF unit/integration tests (`52/52` unit tests total + `3/3` diff-fuzz tests pass).
3. **Interoperability testing against `rust-simplicity#422` & `#468` JSON Schema:**
   - `p2pk.sof.json` matched the canonical forum reference byte-for-byte (`body: "0oTwECwOKNjAQA=="`, `body_cmr: c9a5723b59bb04ded1246764c5f85ee849e6b42e55e003cc0b4891f82f58f84a`, `16 → 10 B`), linked to `254439710248...`, executed cleanly in `rust-simplicity#422`, and rejected wrong pubkey parameters.
   - `ctv.sof.json`, a 3-param/3-witness `multi_param.sof.json` (including repeated `param::MIN_NONCE` across branches, linked with two distinct parameter sets), and `shrincs.sof.json` (`body_cmr: 3f7a4e8e5189c4c4684a24701e03c9fdcf402234d795531eb6cbec227534eb79`) all parsed and linked cleanly in `simplicity-object`.
   - Two upstream spec/impl discrepancies noted: (a) `#468`'s `sof-object.schema.json` `type_text` regex `^[0-9^+*()]+$` omits `?` (needed by Option types in SHRINCS; `#422` and `#486` already include `?`); (b) `#422`'s `bind_const` wraps 0-param objects in `comp (unit, body)`, adding `100 mWU + 2 B` and changing the CMR relative to `#486`'s rule that 0-param linking returns `body` unchanged.


