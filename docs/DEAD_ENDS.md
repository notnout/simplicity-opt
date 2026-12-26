# Dead Ends, Pitfalls & Fixed Bugs

Engineering notes on pitfalls, discarded approaches, and fixed bugs.

1. **`sha_256_ctx_8_add_*` and `sha_256_ctx_8_finalize` are NOT total.**
   - Verified in `upstream/simplicity/C/jets.c` (lines 1255, 1362, 1378): all return `false` if fed a malformed `Ctx8` buffer.
   - Only `sha_256_iv`, `sha_256_block`, `sha_256_ctx_8_init`, and numeric Core bitwise/arithmetic/shift/compare jets are whitelisted `may_fail = false` in `crates/simplicity-opt/src/effects.rs`.

2. **Folding `Unit * C` inside `Case` arms breaks `bool` matching.**
   - Because `bool = Unit + Unit`, normalizing `Demand::prod(Demand::All, dc)` against `Unit * C` turns `All` into `None`, reducing `Unit * C` into `C` and dropping the outer `Prod` needed by `Case`/`AssertL`/`AssertR`.
   - Fixed via `remap_case_arm` in `crates/simplicity-opt/src/passes/env_narrow.rs`, which strictly preserves the left product slot verbatim.

3. **Cycle guard required in `env_narrow` mutual recursion.**
   - Pushing `d_norm` across `Comp(l, r)` via `project_output` + `remap_input` can re-enter `(l, d_norm)` when `l_p == l`.
   - Fixed with both `l_p != l` and an explicit `None` sentinel inserted before recursing.

4. **Duplicating anonymous `Witness` nodes breaks soundness.**
   - In raw Simplicity (`CommitNode`/`RedeemNode`), duplicating a `Witness` node creates two independent attacker-controlled witness reads. Every pass forbids duplicating `has_witness == true` subtrees.

5. **`simplicity_evalTCOExpression` expects `budget` in WU, not mWU.**
   - C `eval.c:782` asserts `*budget <= BUDGET_MAX` (`4_000_050` WU). Passing mWU aborts with `SIGABRT`.

6. **Tree cost (`mWU`) vs DAG size (`bytes`) in `for_while` specialization.**
   - `hl_hash_loop` grew `prog_bytes` from `497 B` to `602 B` (+105 B) under `loop_opt`, while reducing `cost_mWU` from `8,045,103` to `2,972,171` (-5,073 WU), yielding a net `-63.4%` Liquid `tx_weight_wu` reduction (`7,996 -> 2,923 WU`). Always evaluate optimizations against exact `tx_weight_wu`.

7. **Arbitrary post-order window caps miss hot loops in `egg`.**
   - On `shrincs_stateful` (>1,000 DAG nodes), taking the first 60 post-order nodes missed the hot `for_while` / `wots` frames. Ranking windows by `exec_count * self_cost` fixed this and shaved an extra `117K–233K mWU` off `shrincs_*`.

8. **Nested `unit_guard_collapse` produces `U1 * U2`, not `Unit`.**
   - Generalizing `Rules.unit_guard_collapse` and `Cert.unitGuardCollapse` to arbitrary guard types `{U1 U2 : Ty}` makes chained collapse proofs compose cleanly via `Cert.trans` with zero extra lemmas.

9. **Blocking `has_hidden` inside `const_prop` prevents specializing `unwrap_left` and pruned `match`.**
   - `AssertL`/`AssertR` set `has_hidden = true`, which blocked specialization on `map_arr_64`, `shrincs_verify`, and `hl_hash_loop` until only `has_witness` and `Op::Disconnect` were kept opaque.

10. **Dropping `InjL`/`InjR` tags when the payload is `PVal::Unknown` kills `for_while` branch elimination.**
    - Always return `PVal::injl(cv)` / `PVal::injr(cv)` even when `cv == Unknown`; `is_fully_known()` still returns `false`, while `as_sum_branch()` eliminates enclosing `Case`/`AssertL`/`AssertR`.

11. **Unbounded `const_prop` specialization overshoots Liquid's `cost == size` crossover on `hl_hash_loop`.**
    - Full specialization cut `hl_hash_loop` `cost_mWU` to `1,017,149` (`-87.4%`), but grew `prog_bytes` to `3,176 B` (`3,248 WU`). Selecting candidates with `est_tx_wu` Pareto gating stopped at `1,986 WU` (`2,035,591 mWU`, `1,402 B`).

12. **`groth16_multiplier` `.simpl.gz` hits human-encoding nesting cap; `.uprog` needs matching spend sighash.**
    - `Forest::parse` failed on `verifier.simpl.gz` with `nesting is too deep`; loading `verifier.uprog` + `verifier.wnames` + `verifier.w0.json.gz` decoded cleanly in `0.87 s`, but fails `prune` under a dummy `ElementsEnv` because it enforces the regtest spend's `sighash: 7bdb6bdf...`.

13. **`frame_opt::try_passthrough_elim` dropping `may_fail` when `kept_slots == 0`.**
    - On `pq_lamport`, `AssertL(select_key1, cmr_key2)` returned a `Drop`-prefixed passthrough output (`kept_slots == 0`, `may_fail == true`), so `emit_direct_over_outer` dropped `slim_call`. Passed C `CHECK_ALL` on the valid witness but failed `verify_tamper_rejected` (`1 -> 0`). Fixed by restricting `emit_direct_over_outer` to `kept_slots == 1 || (kept_slots == 0 && f1_slim.effects.is_droppable())`.

14. **`Final::to_string()` uses `NoSharing` (exponential CPU) and `eval_with_env_shallow` memo-cap without bailout.**
    - Calling `.to_string()` for `ty_eq` / `DagIr::type_id` / `saves_anything` consumed >50% CPU on `shrincs_stateless` (`>120s -> 5.9s` after switching to O(1) `Final::tmr()` / `a == b`). Stopping memo inserts without returning at `memo.len() >= 120_000` hung `pq_lamport` past `480s` (`-> ~20s` after adding the early-exit guard).

15. **`const_prop::refine_env_on_sum_opt` `Unknown == Unknown` cross-type leak and `to_domain2_mask` `(bool, T)` match.**
    - `local_env == outer_env` matched `Unknown == Unknown` across mismatched types; `to_domain2_mask` matched `Pair(bit, Unknown)` for non-`u2` types. Fixed by rewriting `refine_env_on_sum_opt` to single-env type-exact propagation and guarding `Domain2` helpers.

16. **`left_pad_low_2_8` does not exist; `subtract_8(3, zext_u2)` loses standalone.**
    - Simplicity only defines power-of-2 pad jets (`left_pad_low_2_4`, `left_pad_low_4_8`). The `complement_1 × 2` rewrite for `subtract_8(3, zext_u2(x))` only saves cost when projected to low `u2` via `Drop^3(Iden)`.

17. **`shrincs_stateful` / `shrincs_stateless` `cost == size` Pareto cliffs.**
    - Unbounded `map_arr_64` specialization pushed `shrincs_stateful` to `6,184,129 mWU` (`0 B` pad) at `progB=7,123 B` (`8,359 WU` > `6,651 WU`). Adding `(160_000, 14_000)` pushed `shrincs_stateless` to `17,555,697 mWU` at `progB=15,782 B` (`20,249 WU` > `20,035 WU`) and was reverted.

18. **`algebraic` constant-pair fusion stealing `comp f (comp (pair iden side) rh)` from `wiring_inline` on compound `rh`.**
    - Unconditionally fusing constant-pair fusion before `wiring_inline` ran regressed `hl_htlc_complete` from `330 WU` (`67,094 mWU`, `163 B`) to `333 WU` (`69,118 mWU`, `166 B`). Guarding constant-pair fusion to direct opaque consumers (`Jet`, `Case`, `AssertL`, `AssertR`, `Disconnect`) restored `330 WU`.

19. **Unpruned-only `est_bytes` missing `Hidden(cmr)` pruning bloat (`26 B` overshoot vs `9 B` empirical).**
    - Unrolling witness-dependent `Op::Case` nodes caused upstream `rust-simplicity::RedeemNode::prune(env)` to inflate `shrincs_stateful` (`5,019 -> 5,735 B`, `+716 B`) and `shrincs_stateless` (`12,128 -> 13,269 B`, `+1,141 B`). Modeling `+26 B / extra Case` overshot both (`7,028 WU`, `19,004 WU`); calibrating to the empirical `+9 B / extra Case` (`wit_bytes > 0`) restored `shrincs_stateful` to `6,627 WU` and `shrincs_stateless` to `18,572 WU`.

20. **`frame_opt::try_passthrough_elim` checking `f1_slim.effects` instead of `slim_call.effects` when `kept_slots == 0`.**
    - When `--no-algebraic` left a `may_fail` `arg1` composed before a pure `f1_slim`, checking `f1_slim.effects` silently dropped `arg1`'s `AssertL` guard (`pq_lamport --no-algebraic` dropped `1,470M -> 1,161M mWU`). Checking `slim_call.effects` fixed all 5 single-pass `--no-*` ablations (`tb=1, to=1, c_ok=True`).

21. **`SpecCtx` `eval_memo`/`mask_memo` silent permanent cap bricking during long loops.**
    - Once `eval_memo` or `mask_memo` hit its single-call bailout limit mid-way through `pq_lamport`'s 256-iteration specialization, subsequent calls fell back to `UseMask::All`/`Unknown` permanently. Clearing either cache at `>= 60_000` entries (while keeping single-call bailouts) helped drop `pq_lamport` from `926,540` to `208,866 WU` (`-93.8%` vs HEAD).

22. **Zero/tiny-benefit `Case`-arm splitting causing `Hidden(cmr)` pruning bloat.**
    - Splitting an `Op::Case` arm for a negligible cost saving duplicated the `Case` node and triggered 32-byte `Hidden(cmr)` pruning overhead on witness-dependent contracts. Adding `worth_splitting_arm` (`cs < co && (co - cs >= 300 || cs < 0.9 * co)`) saved `-353 WU` on `shrincs_stateful` and `-62 WU` on `shrincs_stateless`.

23. **`env_narrow::project_output(Demand::None)` not recursing into non-droppable compound ops.**
    - Returning `comp(node, unit)` directly kept wide (`u256`/`131,328`-bit) outputs alive inside `frame_opt` `Unit` guards. Recursing on `Demand::None` for `Pair`, `Take`, `Drop`, `InjL`, `InjR`, `Comp`, `Case`, `AssertL`, and `AssertR` cut `pq_lamport` from `208,866` to `75,526 WU`.

24. **`env_narrow::remap_input` reducing `Unit * C` on `bool` `Case`/`AssertL`/`AssertR` arms.**
    - Normalizing `Demand::prod(Demand::All, dc_n)` against `Unit * C` on `bool = 1 + 1` arms broke arm remapping instead of calling `remap_case_arm` (+ `Comp(l, r)` fallback). Fixing this cut `pq_lamport` `progB` `15,700 -> 8,059 B` (`75,526 -> 73,262 WU`) and `shrincs_stateful` `cellsΔ` `-61.1% -> -81.4%`.

25. **Flat `per_case_bytes` + unpruned `cost_mwu` miscalibrating SHRINCS Pareto knee.**
    - Raising `worth_splitting_arm` to `2_500 || <70%` blocked valid specialization on `shrincs_stateless` (`18,728 -> 18,907 WU`); raising post-tail `per_case_bytes` to `16` rejected valid tail optimizations on both SHRINCS targets; blind pre-tail `0.88`/`0.90` cost ratios could not track different tail behaviors; and unpruned `cost_mwu` overcounted single-execution `Case` costs by `1.41M mWU` on `shrincs_stateless`. Replacing these with linearity-of-expectation `est_pruned_metrics` + closed-loop post-tail damped-secant search hit `shrincs_stateful = 6,028 WU` and `shrincs_stateless = 18,451 WU`.

26. **`env_narrow` skipping `Comp(l, Unit)` and `.is_unit()` stopping `unit_guard_collapse` after 1 step.**
    - `env_narrow` guarded `&& !matches!(ir.get(r).op, Op::Unit)`, leaving `255` internal `131,328`-bit passthrough guards intact in `pq_lamport`. Meanwhile `try_collapse_unit_guard` checked `.is_unit()` instead of `.bit_width() == 0`. Narrowing `Comp(l, Unit)` via `Demand::None` and flattening nested zero-bit guard pairs cut `pq_lamport` `73,262 -> 41,987 WU` (`padB = 0 B`, `cellsΔ -81.0%`), though `progB` expanded `8,059 -> 17,305 B`.

27. **Inverted `is_size_bound` check in `passes/mod.rs` skipping `run_egraph_for_size`.**
    - Checking `cost_wu + 50 < size_wu` put `+50` on the wrong side of Liquid's `max(size_wu, cost_wu - 50)` bound, skipping `run_egraph_for_size` on `hl_hash_loop` and `shrincs_stateful`. Fixed to `cost_wu.saturating_sub(50) <= size_wu`.

28. **Deferring `env_narrow` past `frame_opt` and rejecting `PassthroughTree::Prod` in `frame_opt`.**
    - Deferring `env_narrow` past `frame_opt` regressed `pq_lamport` `41,987 -> 43,834 WU` (`Iden(65892)` `8x -> 67x`) because `env_narrow` must first drop dead loop counters (`new_idx : u8`) before `frame_opt` sees `kept_slots == 0`; reverted. The real bug was `build_slim_demand_pt`/`emit_direct_over_outer` matching only `PassthroughTree::Pass` on `arg1_pt.select(in_sel)`. Composing `eff_pt = pt.compose(&arg1_pt)` cut `pq_lamport` `41,987 -> 29,186 WU` (`progB 17,305 -> 4,504 B`, `mWU 35.73M -> 8.30M`, `cellsΔ -92.4%`).

29. **Unconditional / pre-`const_prop` cursor hoisting across constants (`try_hoist_cursor_over_const`).**
    - Enabling `try_hoist_cursor_over_const` unconditionally inside `run_algebraic_once` saved `-60 WU` across 6 size-bound `hl_*` contracts (`hl_htlc_complete -17`, `hl_last_will_inherit -14`, `hl_escrow_timeout -10`, `hl_presigned_vault -10`, `hl_fee_bump -8`, `hl_transfer_timeout -1`) and cut `pq_lamport` `mWU -23.7%`, but regressed `pq_lamport` (`+1,642 B`), `shrincs_*` (`+403/+464 B`), `hl_hash_loop` (`+37 B`), `hl_hodl_vault` (`+11 B`), and `hl_p2ms` (`+3 B`) by type-splitting shared `Comp(Unit, w)` constants. Keeping it pre-`const_prop` even gated by `accept_if_better_wu_with_prune` hid `Pair(Take(f), const)` behind `Take(Pair(f, const))`, regressing `sat_cand` by `+1.17M mWU` on `shrincs_stateful` (`5,109,572 -> 6,278,369`). Moved strictly post-`const_prop` inside `run_post_const_prop_tail` right before `size_opt`, gated by `accept_if_better_wu_with_prune`.

30. **Hash-consed literal aliasing in `orig_map` during Lagrangian `λ`-pruning (`hl_hash_loop`).**
    - `emit_pval` / `retarget_const` emit global hash-consed constants (e.g. `NodeId(1312) = Comp(Unit, Word(0b00))`) outside `SpecCtx::spec`'s `orig_map`, so another call site where `spec(Drop(Iden), 0b00)` produced `1312` recorded `orig_map[1312] = Some(Drop(Iden))`. Reverting `1312` corrupted counter `0b01` on another `for_while` iteration (`Jet failed during execution`). Fixed by construction via a `before_len` allocation watermark in `SpecCtx::spec` (only freshly allocated non-constant nodes receive `Some(node)`; pre-existing hash-consed nodes and `is_pure_wiring_or_const` nodes are poisoned to `None`) plus `!is_pure_wiring_or_const(ir, u)` in `prune_sat_by_lambda`.

31. **Unconditional reverse distributivity in `CostMode::Mwu` (`egraph.rs`).**
    - Enabling `case-comp-hoist` and `pair-comp-factor` unconditionally during `CostMode::Mwu` equality saturation altered pre-`const_prop` framing on `shrincs_stateful` and regressed `tx_weight_wu` by `+6 WU` (`5,644 → 5,650`). Restricted both rules strictly to `CostMode::Size`, and switched both `run_egraph_for_size` gates in `passes/mod.rs` to `accept_if_better_wu_with_prune`.

32. **`sha_256_ctx_8_init → add_K → finalize → sha_256_block` on size-bound contracts (`jet_opt.rs`).**
    - Lowering a single-block `Ctx8` hash directly to `sha_256_block` materializes 64 B of IV + Merkle–Damgård padding constants (`256`-bit IV + `256`-bit pad tail). On size-bound contracts (`hl_htlc_complete`, etc.) `accept_if_better_wu_with_prune` properly rejects the trade-off; kept gated for cases where cost/byte balance wins.

33. **`outline_opt` before `size_opt` and unguarded multi-round rollup (`pq_lamport`).**
    - Running `outline_opt` before `size_opt` credited `outline_opt` with `size_opt`'s savings in `accept_if_better_wu_with_prune`, accepting node expansions (`697 → 1,015`, `2,647 → 2,760`) that regressed `pq_lamport` (`29,168 → 29,246 WU`, `+78 WU`). Moved `outline_opt` strictly post-`size_opt`, restored the sibling-sharing threshold `body >= 4`, skipped global groups where no `pack` shrinks `orig`, and tracked best `(prog_bytes, unique_nodes)` across rollup rounds — turning it into `29,093 WU` (`-75 WU` vs prior baseline).

34. **2-pass un-reverted `cliff_band` pre-scan in `prune_sat_by_lambda` (`const_prop.rs`).**
    - Computing parent ROIs on the full un-reverted `sat_raw` DAG in Pass 1 diverged from Pass 2's child-reversion `sub_bytes` / `saved_mwu` feedback, added ~15 s to `shrincs_stateless` debug/tail runtime, and produced no WU gain over the duplicate-safe scalar `λ` secant loop. Removed `cliff_band` while retaining duplicate-safe `lo_cand`/`hi_cand` tracking and the 4-step wide-interval cap.


