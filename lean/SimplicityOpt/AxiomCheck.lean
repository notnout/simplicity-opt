import SimplicityOpt
import SimplicityOpt.AxiomAudit

/-!
# SimplicityOpt.AxiomCheck — Compile-Time Constructive Axiom Audit

Fails `lake build` if any headline theorem uses `sorryAx`, `Lean.ofReduceBool`
(`native_decide`), `Classical.choice`, or any custom axiom.
-/

open Lean Elab Command in
run_cmd SimplicityOpt.AxiomAudit.assertConstructiveAxioms [
  ``SimplicityOpt.Term.eval_total_of_not_mayFail,
  ``SimplicityOpt.Rules.comp_iden_l,
  ``SimplicityOpt.Rules.comp_iden_r,
  ``SimplicityOpt.Rules.comp_assoc,
  ``SimplicityOpt.Rules.comp_unit_pure,
  ``SimplicityOpt.Rules.pair_eta,
  ``SimplicityOpt.Rules.comp_pair_take_pure,
  ``SimplicityOpt.Rules.comp_pair_drop_pure,
  ``SimplicityOpt.Rules.comp_pair_pair_take_drop,
  ``SimplicityOpt.Rules.comp_pair_pair_drop_take,
  ``SimplicityOpt.Rules.comp_pair_unit_drop,
  ``SimplicityOpt.Rules.comp_pair_unit_take,
  ``SimplicityOpt.Rules.unit_guard_collapse,
  ``SimplicityOpt.Rules.unit_guard_tail_unit,
  ``SimplicityOpt.Rules.pair_take,
  ``SimplicityOpt.Rules.pair_drop,
  ``SimplicityOpt.Rules.comp_take,
  ``SimplicityOpt.Rules.comp_drop,
  ``SimplicityOpt.Rules.comp_pair_injl_case,
  ``SimplicityOpt.Rules.comp_pair_injr_case,
  ``SimplicityOpt.Rules.comp_pair_injl_assertl,
  ``SimplicityOpt.Rules.comp_pair_injr_assertr,
  ``SimplicityOpt.Rules.case_drop_same,
  ``SimplicityOpt.Rules.case_eta,
  ``SimplicityOpt.Rules.comp_case_distrib,
  ``SimplicityOpt.Rules.comp_pair_bool_flip,
  ``SimplicityOpt.Rules.env_narrow_sound,
  ``SimplicityOpt.Rules.comp_pair_distrib_pure,
  ``SimplicityOpt.Rules.take_injl,
  ``SimplicityOpt.Rules.take_injr,
  ``SimplicityOpt.Rules.drop_injl,
  ``SimplicityOpt.Rules.drop_injr,
  ``SimplicityOpt.Rules.comp_injl,
  ``SimplicityOpt.Rules.comp_injr,
  ``SimplicityOpt.Rules.case_injl,
  ``SimplicityOpt.Rules.case_injr,
  ``SimplicityOpt.Rules.assertl_injl,
  ``SimplicityOpt.Rules.assertl_injr,
  ``SimplicityOpt.Rules.assertr_injl,
  ``SimplicityOpt.Rules.assertr_injr,
  ``SimplicityOpt.Rules.comp_case_assertl_injl,
  ``SimplicityOpt.Rules.frame_rebalance_sound,
  ``SimplicityOpt.Rules.passthrough_elim_sound,
  ``SimplicityOpt.Rules.comp_pair_unit_case_l,
  ``SimplicityOpt.Rules.comp_pair_unit_case_r,
  ``SimplicityOpt.Rules.case_refine_bit_l,
  ``SimplicityOpt.Rules.case_refine_bit_r,
  ``SimplicityOpt.Rules.for_while_u2_exhaust,
  ``SimplicityOpt.Rules.comp_pair_iden_comp_unit,
  ``SimplicityOpt.Rules.comp_pair_comp_unit_iden,
  ``SimplicityOpt.Rules.comp_comp_pair_iden_comp_unit,
  ``SimplicityOpt.Rules.comp_comp_pair_comp_unit_iden,
  ``SimplicityOpt.Rules.comp_pair_const_l_pure,
  ``SimplicityOpt.Rules.comp_pair_const_r_pure,
  ``SimplicityOpt.Rules.passthrough_unit_guard_sound,
  ``SimplicityOpt.Rules.passthrough_unit_guard_unit_sound,
  ``SimplicityOpt.Rules.comp_pair_comp_unit_l_unit,
  ``SimplicityOpt.Rules.comp_pair_comp_unit_r_unit,
  ``SimplicityOpt.Rules.comp_pair_comp_unit_l_drop,
  ``SimplicityOpt.Rules.pair_take_unit_hoist,
  ``SimplicityOpt.Rules.pair_unit_take_hoist,
  ``SimplicityOpt.Rules.pair_take_comp_unit_hoist,
  ``SimplicityOpt.Rules.pair_comp_unit_take_hoist,
  ``SimplicityOpt.Rules.pair_drop_unit_hoist,
  ``SimplicityOpt.Rules.pair_unit_drop_hoist,
  ``SimplicityOpt.Rules.pair_drop_comp_unit_hoist,
  ``SimplicityOpt.Rules.pair_comp_unit_drop_hoist,
  ``SimplicityOpt.Rules.frame_rebalance_let_sound,
  ``SimplicityOpt.Rules.frame_rebalance_case_sound,
  ``SimplicityOpt.Rules.case_comp_hoist,
  ``SimplicityOpt.Rules.pair_comp_factor_pure,
  ``SimplicityOpt.Rules.pair_unit_assoc_unit,
  ``SimplicityOpt.Rules.pair_unit_comm_unit,
  ``SimplicityOpt.Rules.outline_pair_sound,
  ``SimplicityOpt.Rules.outline_comp_sound,
  ``SimplicityOpt.Rules.assertl_comp_hoist,
  ``SimplicityOpt.Rules.assertr_comp_hoist,
  ``SimplicityOpt.Rules.comp_pair_assertr_swap_ctx,
  ``SimplicityOpt.Rules.comp_pair_assertl_swap_ctx,
  ``SimplicityOpt.cost_comp_iden_l_lt,
  ``SimplicityOpt.cost_comp_iden_r_lt,
  ``SimplicityOpt.cost_unit_guard_collapse_lt,
  ``SimplicityOpt.cost_pair_eta_lt,
  ``SimplicityOpt.cost_comp_pair_take_lt,
  ``SimplicityOpt.cost_comp_pair_injl_case_lt,
  ``SimplicityOpt.cost_comp_narrow_saving,
  ``SimplicityOpt.cost_take_injl_unit_lt,
  ``SimplicityOpt.cost_case_injl_eq,
  ``SimplicityOpt.cost_frame_rebalance_saving,
  ``SimplicityOpt.cost_case_dead_arm_lt,
  ``SimplicityOpt.cost_comp_pair_distrib_saving,
  ``SimplicityOpt.Cert.sound,
  ``SimplicityOpt.GeneratedCert.cert_unit_guard_2,
  ``SimplicityOpt.GeneratedCert.cert_drop_dead_let_pure,
  ``SimplicityOpt.GeneratedCert.cert_shrincs_swap_fusion,
  ``SimplicityOpt.GeneratedCert.cert_hash_loop_const_false,
  ``SimplicityOpt.GeneratedCert.cert_egraph_take_pair_eta,
  ``SimplicityOpt.GeneratedCert.cert_unit_guard_3,
  ``SimplicityOpt.GeneratedCert.cert_sum_hoist_comp_injr,
  ``SimplicityOpt.GeneratedCert.cert_frame_rebalance_swap,
  ``SimplicityOpt.GeneratedCert.Full_hl_cat.full_cert,
  ``SimplicityOpt.GeneratedCert.Full_hl_p2pk.full_cert,
  ``SimplicityOpt.GeneratedCert.Full_hl_modules.full_cert,
  ``SimplicityOpt.GeneratedCert.Full_groth16_fp_mul.full_cert,
  ``SimplicityOpt.GeneratedCert.Full_hl_p2pkh.full_cert,
  ``SimplicityOpt.GeneratedCert.Full_hl_ctv.full_cert,
  ``SimplicityOpt.GeneratedCert.Full_hl_htlc_complete.full_cert,
  ``SimplicityOpt.GeneratedCert.Full_hl_sighash_none.full_cert
]

#print axioms SimplicityOpt.Term.eval_total_of_not_mayFail
#print axioms SimplicityOpt.Rules.comp_pair_pair_take_drop
#print axioms SimplicityOpt.Rules.comp_pair_pair_drop_take
#print axioms SimplicityOpt.Rules.env_narrow_sound
#print axioms SimplicityOpt.Rules.unit_guard_collapse
#print axioms SimplicityOpt.Rules.frame_rebalance_sound
#print axioms SimplicityOpt.Rules.passthrough_elim_sound
#print axioms SimplicityOpt.Rules.comp_comp_pair_iden_comp_unit
#print axioms SimplicityOpt.Rules.comp_pair_const_l_pure
#print axioms SimplicityOpt.Rules.passthrough_unit_guard_sound
#print axioms SimplicityOpt.Rules.comp_pair_comp_unit_l_unit
#print axioms SimplicityOpt.Rules.pair_take_comp_unit_hoist
#print axioms SimplicityOpt.Rules.pair_drop_comp_unit_hoist
#print axioms SimplicityOpt.Rules.frame_rebalance_let_sound
#print axioms SimplicityOpt.Rules.frame_rebalance_case_sound
#print axioms SimplicityOpt.Cert.sound
#print axioms SimplicityOpt.GeneratedCert.cert_unit_guard_2
#print axioms SimplicityOpt.GeneratedCert.cert_drop_dead_let_pure
#print axioms SimplicityOpt.GeneratedCert.cert_shrincs_swap_fusion
#print axioms SimplicityOpt.GeneratedCert.cert_hash_loop_const_false
#print axioms SimplicityOpt.GeneratedCert.cert_egraph_take_pair_eta
#print axioms SimplicityOpt.GeneratedCert.cert_unit_guard_3
#print axioms SimplicityOpt.GeneratedCert.cert_sum_hoist_comp_injr
#print axioms SimplicityOpt.GeneratedCert.cert_frame_rebalance_swap
#print axioms SimplicityOpt.GeneratedCert.Full_hl_cat.full_cert
#print axioms SimplicityOpt.GeneratedCert.Full_hl_p2pk.full_cert
#print axioms SimplicityOpt.GeneratedCert.Full_hl_modules.full_cert
#print axioms SimplicityOpt.GeneratedCert.Full_groth16_fp_mul.full_cert
#print axioms SimplicityOpt.GeneratedCert.Full_hl_p2pkh.full_cert
#print axioms SimplicityOpt.GeneratedCert.Full_hl_ctv.full_cert
#print axioms SimplicityOpt.GeneratedCert.Full_hl_htlc_complete.full_cert
#print axioms SimplicityOpt.GeneratedCert.Full_hl_sighash_none.full_cert
