import SimplicityOpt.CertCheck

/-!
# SimplicityOpt.GeneratedCert — Machine-Checked Optimization Certificates

Auto-emitted by `simp-opt emit-lean`. Every theorem below is verified by the
Lean 4 kernel via `SimplicityOpt.Cert.sound` (zero `sorry`, zero `native_decide`,
zero `Classical.choice`).
-/

namespace SimplicityOpt.GeneratedCert

open SimplicityOpt

abbrev tyBit : Ty := Ty.sum Ty.unit Ty.unit
abbrev tyU256 : Ty := Ty.prod (Ty.prod tyBit tyBit) (Ty.prod tyBit tyBit)
abbrev tyCtx : Ty := Ty.prod tyU256 tyU256

/-- Certificate from `hl_hodl_vault` / `hl_p2ms`: collapses nested `assert!; assert!; r`
    unit-guard chains into a single `pair` frame (saves `200 + |B|` mWU per step). -/
theorem cert_unit_guard_2 (A B : Ty) (e1 e2 : Term A Ty.unit) (r : Term A B) :
    Term.comp (Term.pair e1 (Term.comp (Term.pair e2 r) (Term.drop Term.iden))) (Term.drop Term.iden)
    ≈ Term.comp (Term.pair (Term.pair e1 e2) r) (Term.drop Term.iden) :=
  Cert.sound (Cert.unitGuardCollapse e1 e2 r)

/-- Certificate from `hl_ctv` / `hl_sighash_*`: drops pure dead left binding
    while keeping failure-capable right computation verbatim. -/
theorem cert_drop_dead_let_pure (f : Term tyCtx tyU256) (g : Term tyCtx tyBit)
    (hf : Term.mayFail f = false) :
    Term.comp (Term.pair f g) (Term.drop Term.iden) ≈ g :=
  Cert.sound (Cert.trans (Cert.compPairDropPure f g Term.iden hf) (Cert.compIdenR g))

/-- Certificate from `shrincs_stateful` / `pq_lamport`: fuses
    `comp (pair f g) (pair (drop k) (take h))` even when `f, g, h, k` may fail! -/
theorem cert_shrincs_swap_fusion {A B C D E : Ty}
    (f : Term A B) (g : Term A C) (h : Term B D) (k : Term C E) :
    Term.comp (Term.pair f g) (Term.pair (Term.drop k) (Term.take h))
    ≈ Term.pair (Term.comp g k) (Term.comp f h) :=
  Cert.sound (Cert.compPairPairDropTake f g h k)

/-- Certificate from `hl_hash_loop` / `for_while`: statically known `false`
    eliminates `finalize` arm completely (drops `sha_256_ctx_8_finalize` + 830-bit frame). -/
theorem cert_hash_loop_const_false (finalize_arm cont_arm : Term (Ty.prod Ty.unit tyCtx) tyCtx) :
    Term.comp (Term.pair (Term.injl Term.unit) Term.iden) (Term.case finalize_arm cont_arm)
    ≈ Term.comp (Term.pair Term.unit Term.iden) finalize_arm :=
  Cert.sound (Cert.compPairInjlCase Term.unit Term.iden finalize_arm cont_arm)

/-- Certificate from `egg` e-graph: hoists `take` over `pair` and collapses `pair (take iden) (drop iden)`. -/
theorem cert_egraph_take_pair_eta (A B C : Ty) :
    Term.pair (Term.take (B := C) (Term.take (B := B) (Term.iden (A := A))))
              (Term.take (B := C) (Term.drop (A := A) (Term.iden (A := B))))
    ≈ Term.take (B := C) (Term.iden (A := Ty.prod A B)) :=
  Cert.sound (Cert.trans (Cert.pairTake _ _) (Cert.takeCong Cert.pairEta))

/-- Certificate from `hl_raw_hash` / `hl_fee_bump`: collapses 3 sequential assertions
    into a single `pair` frame (saves `400 + 2*|B|` mWU). -/
theorem cert_unit_guard_3 (A B : Ty) (e1 e2 e3 : Term A Ty.unit) (r : Term A B) :
    Term.comp (Term.pair e1 (Term.comp (Term.pair e2 (Term.comp (Term.pair e3 r) (Term.drop Term.iden))) (Term.drop Term.iden))) (Term.drop Term.iden)
    ≈ Term.comp (Term.pair (Term.pair (Term.pair e1 e2) e3) r) (Term.drop Term.iden) :=
  Cert.sound (Cert.trans
    (Cert.unitGuardCollapse e1 e2 (Term.comp (Term.pair e3 r) (Term.drop Term.iden)))
    (Cert.unitGuardCollapse (Term.pair e1 e2) e3 r))

/-- Iteration-2 certificate: hoists `injr` out of `comp` and cancels enclosing `case`. -/
theorem cert_sum_hoist_comp_injr {A B C D E F : Ty}
    (f : Term A B) (h : Term B D) (g : Term A E) (cl : Term (Ty.prod C E) F) (cr : Term (Ty.prod D E) F) :
    Term.comp (Term.pair (Term.comp f (Term.injr (B := C) h)) g) (Term.case cl cr)
    ≈ Term.comp (Term.pair (Term.comp f h) g) cr :=
  Cert.sound (Cert.trans
    (Cert.compCong (Cert.pairCong (Cert.compInjr f h) (Cert.refl g)) (Cert.refl _))
    (Cert.compPairInjrCase (Term.comp f h) g cl cr))

/-- Iteration-2 certificate: product-frame swap rebalancing via involution `swap ; swap ≈ iden`. -/
theorem cert_frame_rebalance_swap {A B C D : Ty}
    (f : Term A (Ty.prod B C)) (g : Term (Ty.prod B C) D) :
    Term.comp (Term.comp f (Term.pair (Term.drop Term.iden) (Term.take Term.iden)))
              (Term.comp (Term.pair (Term.drop Term.iden) (Term.take Term.iden)) g)
    ≈ Term.comp f g :=
  Cert.sound (Cert.frameRebalance f g
    (Term.pair (Term.drop Term.iden) (Term.take Term.iden))
    (Term.pair (Term.drop Term.iden) (Term.take Term.iden))
    (Cert.trans (Cert.compPairPairDropTake (Term.drop Term.iden) (Term.take Term.iden) Term.iden Term.iden)
      (Cert.trans (Cert.pairCong (Cert.compIdenR _) (Cert.compIdenR _)) Cert.pairEta)))

namespace Full_hl_cat
abbrev t0 : Ty := Ty.sum Ty.unit Ty.unit
abbrev t1 : Ty := Ty.prod t0 t0
abbrev t2 : Ty := Ty.prod t1 t1
abbrev t3 : Ty := Ty.prod t2 t2
abbrev t4 : Ty := Ty.prod t3 t3
abbrev t5 : Ty := Ty.prod t4 Ty.unit
abbrev t6 : Ty := Ty.prod t4 t4
abbrev t7 : Ty := Ty.prod t4 t5
abbrev t8 : Ty := Ty.prod t3 t7
abbrev t9 : Ty := Ty.prod t3 t8

/-- Unpruned original program for `hl_cat` (approx node cost `6236` mWU, base Liquid cost `6763` mWU). -/
def orig : Term Ty.unit Ty.unit :=
  (Term.comp (Term.pair (Term.pair (Term.comp (Term.unit (A := Ty.unit)) (Term.prim (A := Ty.unit) (B := t3) 0 false)) (Term.comp (Term.unit (A := Ty.unit)) (Term.prim (A := Ty.unit) (B := t3) 1 false))) (Term.iden (A := Ty.unit))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t5)) (Term.prim (A := Ty.unit) (B := t4) 2 false)) (Term.iden (A := t5))) (Term.comp (Term.pair (Term.comp (Term.comp (Term.pair (Term.drop (A := t4) (Term.take (B := Ty.unit) (Term.iden (A := t4)))) (Term.take (B := t5) (Term.iden (A := t4)))) (Term.prim (A := t6) (B := t0) 3 false)) (Term.prim (A := t0) (B := Ty.unit) 4 true)) (Term.comp (Term.pair (Term.pair (Term.comp (Term.unit (A := t7)) (Term.prim (A := Ty.unit) (B := t2) 5 false)) (Term.comp (Term.unit (A := t7)) (Term.prim (A := Ty.unit) (B := t2) 6 false))) (Term.iden (A := t7))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t8)) (Term.prim (A := Ty.unit) (B := t3) 7 false)) (Term.iden (A := t8))) (Term.comp (Term.pair (Term.comp (Term.comp (Term.pair (Term.drop (A := t3) (Term.take (B := t7) (Term.iden (A := t3)))) (Term.take (B := t8) (Term.iden (A := t3)))) (Term.prim (A := t4) (B := t0) 8 false)) (Term.prim (A := t0) (B := Ty.unit) 4 true)) (Term.unit (A := t9))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit))))))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit))))))

/-- Certified-optimized program for `hl_cat` (1 verified rewrite steps, approx node cost `5936` mWU). -/
def opt : Term Ty.unit Ty.unit :=
  (Term.comp (Term.pair (Term.pair (Term.comp (Term.unit (A := Ty.unit)) (Term.prim (A := Ty.unit) (B := t3) 0 false)) (Term.comp (Term.unit (A := Ty.unit)) (Term.prim (A := Ty.unit) (B := t3) 1 false))) (Term.iden (A := Ty.unit))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t5)) (Term.prim (A := Ty.unit) (B := t4) 2 false)) (Term.iden (A := t5))) (Term.comp (Term.pair (Term.comp (Term.comp (Term.pair (Term.drop (A := t4) (Term.take (B := Ty.unit) (Term.iden (A := t4)))) (Term.take (B := t5) (Term.iden (A := t4)))) (Term.prim (A := t6) (B := t0) 3 false)) (Term.prim (A := t0) (B := Ty.unit) 4 true)) (Term.comp (Term.pair (Term.pair (Term.comp (Term.unit (A := t7)) (Term.prim (A := Ty.unit) (B := t2) 5 false)) (Term.comp (Term.unit (A := t7)) (Term.prim (A := Ty.unit) (B := t2) 6 false))) (Term.iden (A := t7))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t8)) (Term.prim (A := Ty.unit) (B := t3) 7 false)) (Term.iden (A := t8))) (Term.comp (Term.comp (Term.comp (Term.pair (Term.drop (A := t3) (Term.take (B := t7) (Term.iden (A := t3)))) (Term.take (B := t8) (Term.iden (A := t3)))) (Term.prim (A := t4) (B := t0) 8 false)) (Term.prim (A := t0) (B := Ty.unit) 4 true)) (Term.unit (A := Ty.unit)))))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit))))))

/-- End-to-end kernel-checked semantic equivalence certificate for `hl_cat`. -/
theorem full_cert : orig ≈ opt :=
  Cert.sound (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.pairCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compPairUnitDropRight (Term.comp (Term.comp (Term.pair (Term.drop (A := t3) (Term.take (B := t7) (Term.iden (A := t3)))) (Term.take (B := t8) (Term.iden (A := t3)))) (Term.prim (A := t4) (B := t0) 8 false)) (Term.prim (A := t0) (B := Ty.unit) 4 true)))))) (Cert.refl _))))

end Full_hl_cat

namespace Full_hl_p2pk
abbrev t0 : Ty := Ty.sum Ty.unit Ty.unit
abbrev t1 : Ty := Ty.prod t0 t0
abbrev t2 : Ty := Ty.prod t1 t1
abbrev t3 : Ty := Ty.prod t2 t2
abbrev t4 : Ty := Ty.prod t3 t3
abbrev t5 : Ty := Ty.prod t4 t4
abbrev t6 : Ty := Ty.prod t5 t5
abbrev t7 : Ty := Ty.prod t6 t6
abbrev t8 : Ty := Ty.prod t7 t7
abbrev t9 : Ty := Ty.prod t8 t8
abbrev t10 : Ty := Ty.prod t9 t9

/-- Unpruned original program for `hl_p2pk` (approx node cost `1100` mWU, base Liquid cost `52112` mWU). -/
def orig : Term Ty.unit Ty.unit :=
  (Term.comp (Term.pair (Term.pair (Term.comp (Term.unit (A := Ty.unit)) (Term.prim (A := Ty.unit) (B := t8) 0 false)) (Term.comp (Term.unit (A := Ty.unit)) (Term.prim (A := Ty.unit) (B := t8) 1 true))) (Term.prim (A := Ty.unit) (B := t9) 2 false)) (Term.prim (A := t10) (B := Ty.unit) 3 true))

/-- Certified-optimized program for `hl_p2pk` (0 verified rewrite steps, approx node cost `1100` mWU). -/
def opt : Term Ty.unit Ty.unit :=
  (Term.comp (Term.pair (Term.pair (Term.comp (Term.unit (A := Ty.unit)) (Term.prim (A := Ty.unit) (B := t8) 0 false)) (Term.comp (Term.unit (A := Ty.unit)) (Term.prim (A := Ty.unit) (B := t8) 1 true))) (Term.prim (A := Ty.unit) (B := t9) 2 false)) (Term.prim (A := t10) (B := Ty.unit) 3 true))

/-- End-to-end kernel-checked semantic equivalence certificate for `hl_p2pk`. -/
theorem full_cert : orig ≈ opt :=
  Cert.sound (Cert.refl _)

end Full_hl_p2pk

namespace Full_hl_modules
abbrev t0 : Ty := Ty.sum Ty.unit Ty.unit
abbrev t1 : Ty := Ty.prod t0 t0
abbrev t2 : Ty := Ty.prod t1 t1
abbrev t3 : Ty := Ty.prod t2 t2
abbrev t4 : Ty := Ty.prod t3 t3
abbrev t5 : Ty := Ty.prod t4 t4
abbrev t6 : Ty := Ty.prod t5 Ty.unit
abbrev t7 : Ty := Ty.prod t5 t5
abbrev t8 : Ty := Ty.prod t0 t5
abbrev t9 : Ty := Ty.prod t5 t6
abbrev t10 : Ty := Ty.prod t5 t9

/-- Unpruned original program for `hl_modules` (approx node cost `6680` mWU, base Liquid cost `7798` mWU). -/
def orig : Term Ty.unit Ty.unit :=
  (Term.comp (Term.pair (Term.comp (Term.unit (A := Ty.unit)) (Term.prim (A := Ty.unit) (B := t5) 0 false)) (Term.iden (A := Ty.unit))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t6)) (Term.prim (A := Ty.unit) (B := t5) 1 false)) (Term.iden (A := t6))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.drop (A := t5) (Term.take (B := Ty.unit) (Term.iden (A := t5)))) (Term.take (B := t6) (Term.iden (A := t5)))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.comp (Term.take (B := t5) (Term.iden (A := t5))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.iden (A := t5)) (Term.iden (A := t5))) (Term.prim (A := t7) (B := t8) 2 false)) (Term.iden (A := t5))) (Term.take (B := t5) (Term.drop (A := t0) (Term.iden (A := t5)))))) (Term.drop (A := t5) (Term.iden (A := t5)))) (Term.prim (A := t7) (B := t8) 2 false)) (Term.iden (A := t7))) (Term.take (B := t7) (Term.drop (A := t0) (Term.iden (A := t5)))))) (Term.iden (A := t9))) (Term.comp (Term.pair (Term.comp (Term.comp (Term.pair (Term.take (B := t9) (Term.iden (A := t5))) (Term.comp (Term.unit (A := t10)) (Term.prim (A := Ty.unit) (B := t5) 3 false))) (Term.prim (A := t7) (B := t0) 4 false)) (Term.prim (A := t0) (B := Ty.unit) 5 true)) (Term.unit (A := t10))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit)))))))

/-- Certified-optimized program for `hl_modules` (3 verified rewrite steps, approx node cost `5684` mWU). -/
def opt : Term Ty.unit Ty.unit :=
  (Term.comp (Term.pair (Term.comp (Term.unit (A := Ty.unit)) (Term.prim (A := Ty.unit) (B := t5) 0 false)) (Term.iden (A := Ty.unit))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t6)) (Term.prim (A := Ty.unit) (B := t5) 1 false)) (Term.iden (A := t6))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.drop (A := t5) (Term.take (B := Ty.unit) (Term.iden (A := t5)))) (Term.take (B := t6) (Term.iden (A := t5)))) (Term.comp (Term.comp (Term.pair (Term.comp (Term.take (B := t5) (Term.iden (A := t5))) (Term.comp (Term.comp (Term.pair (Term.iden (A := t5)) (Term.iden (A := t5))) (Term.prim (A := t7) (B := t8) 2 false)) (Term.drop (A := t0) (Term.iden (A := t5))))) (Term.drop (A := t5) (Term.iden (A := t5)))) (Term.prim (A := t7) (B := t8) 2 false)) (Term.drop (A := t0) (Term.iden (A := t5))))) (Term.iden (A := t9))) (Term.comp (Term.comp (Term.comp (Term.pair (Term.take (B := t9) (Term.iden (A := t5))) (Term.comp (Term.unit (A := t10)) (Term.prim (A := Ty.unit) (B := t5) 3 false))) (Term.prim (A := t7) (B := t0) 4 false)) (Term.prim (A := t0) (B := Ty.unit) 5 true)) (Term.unit (A := Ty.unit))))))

/-- End-to-end kernel-checked semantic equivalence certificate for `hl_modules`. -/
theorem full_cert : orig ≈ opt :=
  Cert.sound (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.pairCong (Cert.compCong (Cert.refl _) (Cert.trans (Cert.compCong (Cert.pairCong (Cert.compCong (Cert.pairCong (Cert.compCong (Cert.refl _) (Cert.compPairTakePure (Term.comp (Term.pair (Term.iden (A := t5)) (Term.iden (A := t5))) (Term.prim (A := t7) (B := t8) 2 false)) (Term.iden (A := t5)) (Term.drop (A := t0) (Term.iden (A := t5))) rfl)) (Cert.refl _)) (Cert.refl _)) (Cert.refl _)) (Cert.refl _)) (Cert.compPairTakePure (Term.comp (Term.pair (Term.comp (Term.take (B := t5) (Term.iden (A := t5))) (Term.comp (Term.comp (Term.pair (Term.iden (A := t5)) (Term.iden (A := t5))) (Term.prim (A := t7) (B := t8) 2 false)) (Term.drop (A := t0) (Term.iden (A := t5))))) (Term.drop (A := t5) (Term.iden (A := t5)))) (Term.prim (A := t7) (B := t8) 2 false)) (Term.iden (A := t7)) (Term.drop (A := t0) (Term.iden (A := t5))) rfl))) (Cert.refl _)) (Cert.compPairUnitDropRight (Term.comp (Term.comp (Term.pair (Term.take (B := t9) (Term.iden (A := t5))) (Term.comp (Term.unit (A := t10)) (Term.prim (A := Ty.unit) (B := t5) 3 false))) (Term.prim (A := t7) (B := t0) 4 false)) (Term.prim (A := t0) (B := Ty.unit) 5 true))))))

end Full_hl_modules

namespace Full_groth16_fp_mul
abbrev t0 : Ty := Ty.sum Ty.unit Ty.unit
abbrev t1 : Ty := Ty.prod t0 t0
abbrev t2 : Ty := Ty.prod t1 t1
abbrev t3 : Ty := Ty.prod t2 t2
abbrev t4 : Ty := Ty.prod t3 t3
abbrev t5 : Ty := Ty.prod t4 t4
abbrev t6 : Ty := Ty.prod t5 t5
abbrev t7 : Ty := Ty.prod t6 t6
abbrev t8 : Ty := Ty.prod t7 t7
abbrev t9 : Ty := Ty.prod t8 t8
abbrev t10 : Ty := Ty.prod Ty.unit Ty.unit
abbrev t11 : Ty := Ty.prod Ty.unit t10

/-- Unpruned original program for `groth16_fp_mul` (approx node cost `10640` mWU, base Liquid cost `22994` mWU). -/
def orig : Term Ty.unit Ty.unit :=
  (Term.comp (Term.prim (A := Ty.unit) (B := t9) 0 false) (Term.comp (Term.pair (Term.comp (Term.comp (Term.comp (Term.take (B := t8) (Term.take (B := t7) (Term.take (B := t6) (Term.take (B := t5) (Term.take (B := t4) (Term.take (B := t3) (Term.take (B := t2) (Term.take (B := t1) (Term.iden (A := t1)))))))))) (Term.prim (A := t1) (B := t0) 1 false)) (Term.prim (A := t0) (B := t0) 2 false)) (Term.prim (A := t0) (B := Ty.unit) 3 true)) (Term.pair (Term.comp (Term.comp (Term.comp (Term.drop (A := t8) (Term.take (B := t7) (Term.take (B := t6) (Term.take (B := t5) (Term.take (B := t4) (Term.take (B := t3) (Term.take (B := t2) (Term.take (B := t1) (Term.iden (A := t1)))))))))) (Term.prim (A := t1) (B := t0) 1 false)) (Term.prim (A := t0) (B := t0) 2 false)) (Term.prim (A := t0) (B := Ty.unit) 3 true)) (Term.comp (Term.comp (Term.pair (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t8) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.iden (A := t8)))) (Term.prim (A := t9) (B := t8) 4 true)) (Term.comp (Term.pair (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t8) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.iden (A := t8)))) (Term.prim (A := t9) (B := t8) 5 true)) (Term.comp (Term.unit (A := t9)) (Term.prim (A := Ty.unit) (B := t8) 6 false))) (Term.prim (A := t9) (B := t8) 5 true)) (Term.comp (Term.unit (A := t9)) (Term.prim (A := Ty.unit) (B := t8) 7 false))) (Term.prim (A := t9) (B := t8) 4 true))) (Term.prim (A := t9) (B := t8) 8 true)) (Term.comp (Term.unit (A := t9)) (Term.prim (A := Ty.unit) (B := t8) 9 false))) (Term.prim (A := t9) (B := t8) 4 true)) (Term.comp (Term.comp (Term.pair (Term.comp (Term.pair (Term.iden (A := t8)) (Term.comp (Term.unit (A := t8)) (Term.prim (A := Ty.unit) (B := t8) 10 false))) (Term.prim (A := t9) (B := t0) 11 false)) (Term.comp (Term.pair (Term.iden (A := t8)) (Term.comp (Term.unit (A := t8)) (Term.prim (A := Ty.unit) (B := t8) 12 false))) (Term.prim (A := t9) (B := t0) 11 false))) (Term.prim (A := t1) (B := t0) 1 false)) (Term.prim (A := t0) (B := Ty.unit) 3 true))))) (Term.unit (A := t11))))

/-- Certified-optimized program for `groth16_fp_mul` (4 verified rewrite steps, approx node cost `8416` mWU). -/
def opt : Term Ty.unit Ty.unit :=
  (Term.comp (Term.prim (A := Ty.unit) (B := t9) 0 false) (Term.comp (Term.pair (Term.comp (Term.comp (Term.comp (Term.take (B := t8) (Term.take (B := t7) (Term.take (B := t6) (Term.take (B := t5) (Term.take (B := t4) (Term.take (B := t3) (Term.take (B := t2) (Term.take (B := t1) (Term.iden (A := t1)))))))))) (Term.prim (A := t1) (B := t0) 1 false)) (Term.prim (A := t0) (B := t0) 2 false)) (Term.prim (A := t0) (B := Ty.unit) 3 true)) (Term.pair (Term.comp (Term.comp (Term.comp (Term.drop (A := t8) (Term.take (B := t7) (Term.take (B := t6) (Term.take (B := t5) (Term.take (B := t4) (Term.take (B := t3) (Term.take (B := t2) (Term.take (B := t1) (Term.iden (A := t1)))))))))) (Term.prim (A := t1) (B := t0) 1 false)) (Term.prim (A := t0) (B := t0) 2 false)) (Term.prim (A := t0) (B := Ty.unit) 3 true)) (Term.comp (Term.comp (Term.pair (Term.comp (Term.pair (Term.prim (A := t9) (B := t8) 4 true) (Term.comp (Term.pair (Term.comp (Term.pair (Term.prim (A := t9) (B := t8) 5 true) (Term.comp (Term.unit (A := t9)) (Term.prim (A := Ty.unit) (B := t8) 6 false))) (Term.prim (A := t9) (B := t8) 5 true)) (Term.comp (Term.unit (A := t9)) (Term.prim (A := Ty.unit) (B := t8) 7 false))) (Term.prim (A := t9) (B := t8) 4 true))) (Term.prim (A := t9) (B := t8) 8 true)) (Term.comp (Term.unit (A := t9)) (Term.prim (A := Ty.unit) (B := t8) 9 false))) (Term.prim (A := t9) (B := t8) 4 true)) (Term.comp (Term.comp (Term.pair (Term.comp (Term.pair (Term.iden (A := t8)) (Term.comp (Term.unit (A := t8)) (Term.prim (A := Ty.unit) (B := t8) 10 false))) (Term.prim (A := t9) (B := t0) 11 false)) (Term.comp (Term.pair (Term.iden (A := t8)) (Term.comp (Term.unit (A := t8)) (Term.prim (A := Ty.unit) (B := t8) 12 false))) (Term.prim (A := t9) (B := t0) 11 false))) (Term.prim (A := t1) (B := t0) 1 false)) (Term.prim (A := t0) (B := Ty.unit) 3 true))))) (Term.unit (A := t11))))

/-- End-to-end kernel-checked semantic equivalence certificate for `groth16_fp_mul`. -/
theorem full_cert : orig ≈ opt :=
  Cert.sound (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.pairCong (Cert.refl _) (Cert.pairCong (Cert.refl _) (Cert.compCong (Cert.compCong (Cert.pairCong (Cert.compCong (Cert.pairCong (Cert.trans (Cert.compCong Cert.pairEta (Cert.refl _)) (Cert.compIdenL (Term.prim (A := t9) (B := t8) 4 true))) (Cert.compCong (Cert.pairCong (Cert.compCong (Cert.pairCong (Cert.trans (Cert.compCong Cert.pairEta (Cert.refl _)) (Cert.compIdenL (Term.prim (A := t9) (B := t8) 5 true))) (Cert.refl _)) (Cert.refl _)) (Cert.refl _)) (Cert.refl _))) (Cert.refl _)) (Cert.refl _)) (Cert.refl _)) (Cert.refl _)))) (Cert.refl _)))

end Full_groth16_fp_mul

namespace Full_hl_p2pkh
abbrev t0 : Ty := Ty.sum Ty.unit Ty.unit
abbrev t1 : Ty := Ty.prod t0 t0
abbrev t2 : Ty := Ty.prod t1 t1
abbrev t3 : Ty := Ty.prod t2 t2
abbrev t4 : Ty := Ty.prod t3 t3
abbrev t5 : Ty := Ty.prod t4 t4
abbrev t6 : Ty := Ty.prod t5 t5
abbrev t7 : Ty := Ty.prod t6 t6
abbrev t8 : Ty := Ty.prod t7 t7
abbrev t9 : Ty := Ty.prod t8 Ty.unit
abbrev t10 : Ty := Ty.sum Ty.unit t8
abbrev t11 : Ty := Ty.sum Ty.unit t7
abbrev t12 : Ty := Ty.sum Ty.unit t6
abbrev t13 : Ty := Ty.sum Ty.unit t5
abbrev t14 : Ty := Ty.sum Ty.unit t4
abbrev t15 : Ty := Ty.sum Ty.unit t3
abbrev t16 : Ty := Ty.prod t14 t15
abbrev t17 : Ty := Ty.prod t13 t16
abbrev t18 : Ty := Ty.prod t12 t17
abbrev t19 : Ty := Ty.prod t11 t18
abbrev t20 : Ty := Ty.prod t10 t19
abbrev t21 : Ty := Ty.prod t6 t8
abbrev t22 : Ty := Ty.prod t20 t21
abbrev t23 : Ty := Ty.prod t22 t8
abbrev t24 : Ty := Ty.prod t8 t9
abbrev t25 : Ty := Ty.prod t8 t8
abbrev t26 : Ty := Ty.prod t8 t24
abbrev t27 : Ty := Ty.prod t8 t26
abbrev t28 : Ty := Ty.prod t25 t25

/-- Unpruned original program for `hl_p2pkh` (approx node cost `12974` mWU, base Liquid cost `74620` mWU). -/
def orig : Term Ty.unit Ty.unit :=
  (Term.comp (Term.pair (Term.prim (A := Ty.unit) (B := t8) 0 false) (Term.iden (A := Ty.unit))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t9)) (Term.prim (A := Ty.unit) (B := t8) 1 false)) (Term.iden (A := t9))) (Term.comp (Term.pair (Term.comp (Term.drop (A := t8) (Term.take (B := Ty.unit) (Term.iden (A := t8)))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t8)) (Term.prim (A := Ty.unit) (B := t22) 2 false)) (Term.iden (A := t8))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t8) (Term.iden (A := t22))) (Term.drop (A := t22) (Term.iden (A := t8)))) (Term.prim (A := t23) (B := t22) 3 true)) (Term.iden (A := t23))) (Term.comp (Term.take (B := t23) (Term.iden (A := t22))) (Term.prim (A := t22) (B := t8) 4 true))))) (Term.iden (A := t24))) (Term.comp (Term.pair (Term.comp (Term.comp (Term.pair (Term.take (B := t24) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.take (B := t9) (Term.iden (A := t8))))) (Term.prim (A := t25) (B := t0) 5 false)) (Term.prim (A := t0) (B := Ty.unit) 6 true)) (Term.comp (Term.pair (Term.comp (Term.unit (A := t26)) (Term.prim (A := Ty.unit) (B := t8) 7 true)) (Term.iden (A := t26))) (Term.comp (Term.pair (Term.pair (Term.drop (A := t8) (Term.drop (A := t8) (Term.drop (A := t8) (Term.take (B := Ty.unit) (Term.iden (A := t8)))))) (Term.take (B := t26) (Term.iden (A := t8)))) (Term.prim (A := t27) (B := t25) 8 false)) (Term.prim (A := t28) (B := Ty.unit) 9 true)))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit)))))))

/-- Certified-optimized program for `hl_p2pkh` (2 verified rewrite steps, approx node cost `11288` mWU). -/
def opt : Term Ty.unit Ty.unit :=
  (Term.comp (Term.pair (Term.prim (A := Ty.unit) (B := t8) 0 false) (Term.iden (A := Ty.unit))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t9)) (Term.prim (A := Ty.unit) (B := t8) 1 false)) (Term.iden (A := t9))) (Term.comp (Term.pair (Term.comp (Term.drop (A := t8) (Term.take (B := Ty.unit) (Term.iden (A := t8)))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t8)) (Term.prim (A := Ty.unit) (B := t22) 2 false)) (Term.iden (A := t8))) (Term.comp (Term.pair (Term.prim (A := t23) (B := t22) 3 true) (Term.iden (A := t23))) (Term.comp (Term.take (B := t23) (Term.iden (A := t22))) (Term.prim (A := t22) (B := t8) 4 true))))) (Term.iden (A := t24))) (Term.comp (Term.pair (Term.comp (Term.comp (Term.pair (Term.take (B := t24) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.take (B := t9) (Term.iden (A := t8))))) (Term.prim (A := t25) (B := t0) 5 false)) (Term.prim (A := t0) (B := Ty.unit) 6 true)) (Term.comp (Term.pair (Term.comp (Term.unit (A := t26)) (Term.prim (A := Ty.unit) (B := t8) 7 true)) (Term.iden (A := t26))) (Term.comp (Term.pair (Term.pair (Term.drop (A := t8) (Term.drop (A := t8) (Term.drop (A := t8) (Term.take (B := Ty.unit) (Term.iden (A := t8)))))) (Term.take (B := t26) (Term.iden (A := t8)))) (Term.prim (A := t27) (B := t25) 8 false)) (Term.prim (A := t28) (B := Ty.unit) 9 true)))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit)))))))

/-- End-to-end kernel-checked semantic equivalence certificate for `hl_p2pkh`. -/
theorem full_cert : orig ≈ opt :=
  Cert.sound (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.pairCong (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.pairCong (Cert.trans (Cert.compCong Cert.pairEta (Cert.refl _)) (Cert.compIdenL (Term.prim (A := t23) (B := t22) 3 true))) (Cert.refl _)) (Cert.refl _)))) (Cert.refl _)) (Cert.refl _))))

end Full_hl_p2pkh

namespace Full_hl_ctv
abbrev t0 : Ty := Ty.sum Ty.unit Ty.unit
abbrev t1 : Ty := Ty.prod t0 t0
abbrev t2 : Ty := Ty.prod t1 t1
abbrev t3 : Ty := Ty.prod t2 t2
abbrev t4 : Ty := Ty.prod t3 t3
abbrev t5 : Ty := Ty.prod t4 t4
abbrev t6 : Ty := Ty.prod t5 t5
abbrev t7 : Ty := Ty.prod t6 t6
abbrev t8 : Ty := Ty.prod t7 t7
abbrev t9 : Ty := Ty.sum Ty.unit t8
abbrev t10 : Ty := Ty.sum Ty.unit t7
abbrev t11 : Ty := Ty.sum Ty.unit t6
abbrev t12 : Ty := Ty.sum Ty.unit t5
abbrev t13 : Ty := Ty.sum Ty.unit t4
abbrev t14 : Ty := Ty.sum Ty.unit t3
abbrev t15 : Ty := Ty.prod t13 t14
abbrev t16 : Ty := Ty.prod t12 t15
abbrev t17 : Ty := Ty.prod t11 t16
abbrev t18 : Ty := Ty.prod t10 t17
abbrev t19 : Ty := Ty.prod t9 t18
abbrev t20 : Ty := Ty.prod t6 t8
abbrev t21 : Ty := Ty.prod t19 t20
abbrev t22 : Ty := Ty.prod t21 Ty.unit
abbrev t23 : Ty := Ty.prod t21 t5
abbrev t24 : Ty := Ty.prod t21 t22
abbrev t25 : Ty := Ty.prod t21 t24
abbrev t26 : Ty := Ty.prod t21 t8
abbrev t27 : Ty := Ty.prod t21 t25
abbrev t28 : Ty := Ty.prod t21 t27
abbrev t29 : Ty := Ty.prod t21 t28
abbrev t30 : Ty := Ty.prod t21 t29
abbrev t31 : Ty := Ty.prod t21 t30
abbrev t32 : Ty := Ty.prod t21 t31
abbrev t33 : Ty := Ty.prod t8 t32
abbrev t34 : Ty := Ty.prod t8 t8
abbrev t35 : Ty := Ty.prod t8 t33

/-- Unpruned original program for `hl_ctv` (approx node cost `65258` mWU, base Liquid cost `135477` mWU). -/
def orig : Term Ty.unit Ty.unit :=
  (Term.comp (Term.pair (Term.comp (Term.unit (A := Ty.unit)) (Term.prim (A := Ty.unit) (B := t21) 0 false)) (Term.iden (A := Ty.unit))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := Ty.unit) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t22)) (Term.prim (A := Ty.unit) (B := t5) 1 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t22))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t22) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t24)) (Term.prim (A := Ty.unit) (B := t5) 3 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t24))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t24) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t25)) (Term.prim (A := Ty.unit) (B := t8) 4 true))) (Term.prim (A := t26) (B := t21) 5 true)) (Term.iden (A := t25))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t25) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t27)) (Term.prim (A := Ty.unit) (B := t5) 6 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t27))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t27) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t28)) (Term.prim (A := Ty.unit) (B := t8) 7 true))) (Term.prim (A := t26) (B := t21) 5 true)) (Term.iden (A := t28))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t28) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t29)) (Term.prim (A := Ty.unit) (B := t5) 8 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t29))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t29) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t30)) (Term.prim (A := Ty.unit) (B := t8) 9 true))) (Term.prim (A := t26) (B := t21) 5 true)) (Term.iden (A := t30))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t30) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t31)) (Term.prim (A := Ty.unit) (B := t5) 10 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t31))) (Term.comp (Term.pair (Term.comp (Term.take (B := t31) (Term.iden (A := t21))) (Term.prim (A := t21) (B := t8) 11 true)) (Term.iden (A := t32))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t33)) (Term.prim (A := Ty.unit) (B := t8) 12 false)) (Term.iden (A := t33))) (Term.comp (Term.pair (Term.comp (Term.comp (Term.pair (Term.drop (A := t8) (Term.take (B := t32) (Term.iden (A := t8)))) (Term.take (B := t33) (Term.iden (A := t8)))) (Term.prim (A := t34) (B := t0) 13 false)) (Term.prim (A := t0) (B := Ty.unit) 14 true)) (Term.unit (A := t35))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit)))))))))))))))

/-- Certified-optimized program for `hl_ctv` (1 verified rewrite steps, approx node cost `64958` mWU). -/
def opt : Term Ty.unit Ty.unit :=
  (Term.comp (Term.pair (Term.comp (Term.unit (A := Ty.unit)) (Term.prim (A := Ty.unit) (B := t21) 0 false)) (Term.iden (A := Ty.unit))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := Ty.unit) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t22)) (Term.prim (A := Ty.unit) (B := t5) 1 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t22))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t22) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t24)) (Term.prim (A := Ty.unit) (B := t5) 3 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t24))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t24) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t25)) (Term.prim (A := Ty.unit) (B := t8) 4 true))) (Term.prim (A := t26) (B := t21) 5 true)) (Term.iden (A := t25))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t25) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t27)) (Term.prim (A := Ty.unit) (B := t5) 6 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t27))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t27) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t28)) (Term.prim (A := Ty.unit) (B := t8) 7 true))) (Term.prim (A := t26) (B := t21) 5 true)) (Term.iden (A := t28))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t28) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t29)) (Term.prim (A := Ty.unit) (B := t5) 8 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t29))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t29) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t30)) (Term.prim (A := Ty.unit) (B := t8) 9 true))) (Term.prim (A := t26) (B := t21) 5 true)) (Term.iden (A := t30))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t30) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t31)) (Term.prim (A := Ty.unit) (B := t5) 10 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t31))) (Term.comp (Term.pair (Term.comp (Term.take (B := t31) (Term.iden (A := t21))) (Term.prim (A := t21) (B := t8) 11 true)) (Term.iden (A := t32))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t33)) (Term.prim (A := Ty.unit) (B := t8) 12 false)) (Term.iden (A := t33))) (Term.comp (Term.comp (Term.comp (Term.pair (Term.drop (A := t8) (Term.take (B := t32) (Term.iden (A := t8)))) (Term.take (B := t33) (Term.iden (A := t8)))) (Term.prim (A := t34) (B := t0) 13 false)) (Term.prim (A := t0) (B := Ty.unit) 14 true)) (Term.unit (A := Ty.unit))))))))))))))

/-- End-to-end kernel-checked semantic equivalence certificate for `hl_ctv`. -/
theorem full_cert : orig ≈ opt :=
  Cert.sound (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compPairUnitDropRight (Term.comp (Term.comp (Term.pair (Term.drop (A := t8) (Term.take (B := t32) (Term.iden (A := t8)))) (Term.take (B := t33) (Term.iden (A := t8)))) (Term.prim (A := t34) (B := t0) 13 false)) (Term.prim (A := t0) (B := Ty.unit) 14 true))))))))))))))

end Full_hl_ctv

namespace Full_hl_htlc_complete
abbrev t0 : Ty := Ty.sum Ty.unit Ty.unit
abbrev t1 : Ty := Ty.prod t0 t0
abbrev t2 : Ty := Ty.prod t1 t1
abbrev t3 : Ty := Ty.prod t2 t2
abbrev t4 : Ty := Ty.prod t3 t3
abbrev t5 : Ty := Ty.prod t4 t4
abbrev t6 : Ty := Ty.prod t5 t5
abbrev t7 : Ty := Ty.prod t6 t6
abbrev t8 : Ty := Ty.prod t7 t7
abbrev t9 : Ty := Ty.prod t8 t8
abbrev t10 : Ty := Ty.prod t8 t9
abbrev t11 : Ty := Ty.sum t10 t9
abbrev t12 : Ty := Ty.prod t10 Ty.unit
abbrev t13 : Ty := Ty.sum Ty.unit t8
abbrev t14 : Ty := Ty.sum Ty.unit t7
abbrev t15 : Ty := Ty.sum Ty.unit t6
abbrev t16 : Ty := Ty.sum Ty.unit t5
abbrev t17 : Ty := Ty.sum Ty.unit t4
abbrev t18 : Ty := Ty.sum Ty.unit t3
abbrev t19 : Ty := Ty.prod t17 t18
abbrev t20 : Ty := Ty.prod t16 t19
abbrev t21 : Ty := Ty.prod t15 t20
abbrev t22 : Ty := Ty.prod t14 t21
abbrev t23 : Ty := Ty.prod t13 t22
abbrev t24 : Ty := Ty.prod t6 t8
abbrev t25 : Ty := Ty.prod t23 t24
abbrev t26 : Ty := Ty.prod t25 t8
abbrev t27 : Ty := Ty.prod t8 t10
abbrev t28 : Ty := Ty.prod t8 t27
abbrev t29 : Ty := Ty.prod t9 t9
abbrev t30 : Ty := Ty.prod t8 t28
abbrev t31 : Ty := Ty.prod t10 t12
abbrev t32 : Ty := Ty.prod t5 t9

/-- Unpruned original program for `hl_htlc_complete` (approx node cost `23162` mWU, base Liquid cost `91210` mWU). -/
def orig : Term Ty.unit Ty.unit :=
  (Term.comp (Term.pair (Term.prim (A := Ty.unit) (B := t11) 0 false) (Term.iden (A := Ty.unit))) (Term.case (Term.comp (Term.pair (Term.take (B := Ty.unit) (Term.iden (A := t10))) (Term.iden (A := t12))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t12) (Term.take (B := t9) (Term.iden (A := t8)))) (Term.take (B := t12) (Term.drop (A := t8) (Term.iden (A := t9))))) (Term.comp (Term.pair (Term.comp (Term.take (B := t9) (Term.iden (A := t8))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t8)) (Term.prim (A := Ty.unit) (B := t25) 1 false)) (Term.iden (A := t8))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t8) (Term.iden (A := t25))) (Term.drop (A := t25) (Term.iden (A := t8)))) (Term.prim (A := t26) (B := t25) 2 true)) (Term.iden (A := t26))) (Term.comp (Term.take (B := t26) (Term.iden (A := t25))) (Term.prim (A := t25) (B := t8) 3 true))))) (Term.iden (A := t10))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t27)) (Term.prim (A := Ty.unit) (B := t8) 4 false)) (Term.iden (A := t27))) (Term.comp (Term.pair (Term.comp (Term.comp (Term.pair (Term.drop (A := t8) (Term.take (B := t10) (Term.iden (A := t8)))) (Term.take (B := t27) (Term.iden (A := t8)))) (Term.prim (A := t9) (B := t0) 5 false)) (Term.prim (A := t0) (B := Ty.unit) 6 true)) (Term.comp (Term.pair (Term.comp (Term.unit (A := t28)) (Term.prim (A := Ty.unit) (B := t8) 7 false)) (Term.iden (A := t28))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t28) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.drop (A := t8) (Term.drop (A := t8) (Term.drop (A := t8) (Term.iden (A := t9))))))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t10)) (Term.prim (A := Ty.unit) (B := t8) 8 true)) (Term.iden (A := t10))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.pair (Term.drop (A := t8) (Term.take (B := t9) (Term.iden (A := t8)))) (Term.take (B := t10) (Term.iden (A := t8)))) (Term.drop (A := t8) (Term.drop (A := t8) (Term.iden (A := t9))))) (Term.prim (A := t29) (B := Ty.unit) 9 true)) (Term.unit (A := t27))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit)))))) (Term.unit (A := t30))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit)))))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit))))))) (Term.unit (A := t31))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit))))) (Term.comp (Term.take (B := Ty.unit) (Term.iden (A := t9))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t9)) (Term.prim (A := Ty.unit) (B := t5) 10 false)) (Term.iden (A := t9))) (Term.comp (Term.pair (Term.comp (Term.take (B := t9) (Term.iden (A := t5))) (Term.prim (A := t5) (B := Ty.unit) 11 true)) (Term.comp (Term.pair (Term.comp (Term.unit (A := t32)) (Term.prim (A := Ty.unit) (B := t8) 12 false)) (Term.iden (A := t32))) (Term.comp (Term.pair (Term.take (B := t32) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.drop (A := t5) (Term.iden (A := t9))))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t10)) (Term.prim (A := Ty.unit) (B := t8) 8 true)) (Term.iden (A := t10))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.pair (Term.drop (A := t8) (Term.take (B := t9) (Term.iden (A := t8)))) (Term.take (B := t10) (Term.iden (A := t8)))) (Term.drop (A := t8) (Term.drop (A := t8) (Term.iden (A := t9))))) (Term.prim (A := t29) (B := Ty.unit) 9 true)) (Term.unit (A := t27))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit)))))))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit))))))))

/-- Certified-optimized program for `hl_htlc_complete` (8 verified rewrite steps, approx node cost `19308` mWU). -/
def opt : Term Ty.unit Ty.unit :=
  (Term.comp (Term.pair (Term.prim (A := Ty.unit) (B := t11) 0 false) (Term.iden (A := Ty.unit))) (Term.case (Term.comp (Term.pair (Term.take (B := Ty.unit) (Term.iden (A := t10))) (Term.iden (A := t12))) (Term.comp (Term.comp (Term.take (B := t12) (Term.iden (A := (Ty.prod t8 t9)))) (Term.comp (Term.pair (Term.comp (Term.take (B := t9) (Term.iden (A := t8))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t8)) (Term.prim (A := Ty.unit) (B := t25) 1 false)) (Term.iden (A := t8))) (Term.comp (Term.pair (Term.prim (A := t26) (B := t25) 2 true) (Term.iden (A := t26))) (Term.comp (Term.take (B := t26) (Term.iden (A := t25))) (Term.prim (A := t25) (B := t8) 3 true))))) (Term.iden (A := t10))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t27)) (Term.prim (A := Ty.unit) (B := t8) 4 false)) (Term.iden (A := t27))) (Term.comp (Term.pair (Term.comp (Term.comp (Term.pair (Term.drop (A := t8) (Term.take (B := t10) (Term.iden (A := t8)))) (Term.take (B := t27) (Term.iden (A := t8)))) (Term.prim (A := t9) (B := t0) 5 false)) (Term.prim (A := t0) (B := Ty.unit) 6 true)) (Term.comp (Term.pair (Term.comp (Term.unit (A := t28)) (Term.prim (A := Ty.unit) (B := t8) 7 false)) (Term.iden (A := t28))) (Term.comp (Term.comp (Term.pair (Term.take (B := t28) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.drop (A := t8) (Term.drop (A := t8) (Term.drop (A := t8) (Term.iden (A := t9))))))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t10)) (Term.prim (A := Ty.unit) (B := t8) 8 true)) (Term.iden (A := t10))) (Term.comp (Term.comp (Term.pair (Term.pair (Term.drop (A := t8) (Term.take (B := t9) (Term.iden (A := t8)))) (Term.take (B := t10) (Term.iden (A := t8)))) (Term.drop (A := t8) (Term.drop (A := t8) (Term.iden (A := t9))))) (Term.prim (A := t29) (B := Ty.unit) 9 true)) (Term.unit (A := Ty.unit))))) (Term.unit (A := Ty.unit))))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit))))))) (Term.unit (A := Ty.unit)))) (Term.comp (Term.take (B := Ty.unit) (Term.iden (A := t9))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t9)) (Term.prim (A := Ty.unit) (B := t5) 10 false)) (Term.iden (A := t9))) (Term.comp (Term.pair (Term.comp (Term.take (B := t9) (Term.iden (A := t5))) (Term.prim (A := t5) (B := Ty.unit) 11 true)) (Term.comp (Term.pair (Term.comp (Term.unit (A := t32)) (Term.prim (A := Ty.unit) (B := t8) 12 false)) (Term.iden (A := t32))) (Term.comp (Term.pair (Term.take (B := t32) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.drop (A := t5) (Term.iden (A := t9))))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t10)) (Term.prim (A := Ty.unit) (B := t8) 8 true)) (Term.iden (A := t10))) (Term.comp (Term.comp (Term.pair (Term.pair (Term.drop (A := t8) (Term.take (B := t9) (Term.iden (A := t8)))) (Term.take (B := t10) (Term.iden (A := t8)))) (Term.drop (A := t8) (Term.drop (A := t8) (Term.iden (A := t9))))) (Term.prim (A := t29) (B := Ty.unit) 9 true)) (Term.unit (A := Ty.unit))))))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit))))))))

/-- End-to-end kernel-checked semantic equivalence certificate for `hl_htlc_complete`. -/
theorem full_cert : orig ≈ opt :=
  Cert.sound (Cert.trans (Cert.compCong (Cert.refl _) (Cert.caseCong (Cert.compCong (Cert.refl _) (Cert.trans (Cert.compCong (Cert.pairCong (Cert.compCong (Cert.pairTake (Term.take (B := t9) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.iden (A := t9)))) (Cert.compCong (Cert.pairCong (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.pairCong (Cert.trans (Cert.compCong Cert.pairEta (Cert.refl _)) (Cert.compIdenL (Term.prim (A := t26) (B := t25) 2 true))) (Cert.refl _)) (Cert.refl _)))) (Cert.refl _)) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.pairCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.trans (Cert.compCong (Cert.pairCong (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compPairUnitDropRight (Term.comp (Term.pair (Term.pair (Term.drop (A := t8) (Term.take (B := t9) (Term.iden (A := t8)))) (Term.take (B := t10) (Term.iden (A := t8)))) (Term.drop (A := t8) (Term.drop (A := t8) (Term.iden (A := t9))))) (Term.prim (A := t29) (B := Ty.unit) 9 true))))) (Cert.refl _)) (Cert.refl _)) (Cert.compPairUnitDropRight (Term.comp (Term.pair (Term.take (B := t28) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.drop (A := t8) (Term.drop (A := t8) (Term.drop (A := t8) (Term.iden (A := t9))))))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t10)) (Term.prim (A := Ty.unit) (B := t8) 8 true)) (Term.iden (A := t10))) (Term.comp (Term.comp (Term.pair (Term.pair (Term.drop (A := t8) (Term.take (B := t9) (Term.iden (A := t8)))) (Term.take (B := t10) (Term.iden (A := t8)))) (Term.drop (A := t8) (Term.drop (A := t8) (Term.iden (A := t9))))) (Term.prim (A := t29) (B := Ty.unit) 9 true)) (Term.unit (A := Ty.unit))))))))) (Cert.refl _))))) (Cert.refl _)) (Cert.refl _)) (Cert.compPairUnitDropRight (Term.comp (Term.take (B := t12) (Term.pair (Term.take (B := t9) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.iden (A := t9))))) (Term.comp (Term.pair (Term.comp (Term.take (B := t9) (Term.iden (A := t8))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t8)) (Term.prim (A := Ty.unit) (B := t25) 1 false)) (Term.iden (A := t8))) (Term.comp (Term.pair (Term.prim (A := t26) (B := t25) 2 true) (Term.iden (A := t26))) (Term.comp (Term.take (B := t26) (Term.iden (A := t25))) (Term.prim (A := t25) (B := t8) 3 true))))) (Term.iden (A := t10))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t27)) (Term.prim (A := Ty.unit) (B := t8) 4 false)) (Term.iden (A := t27))) (Term.comp (Term.pair (Term.comp (Term.comp (Term.pair (Term.drop (A := t8) (Term.take (B := t10) (Term.iden (A := t8)))) (Term.take (B := t27) (Term.iden (A := t8)))) (Term.prim (A := t9) (B := t0) 5 false)) (Term.prim (A := t0) (B := Ty.unit) 6 true)) (Term.comp (Term.pair (Term.comp (Term.unit (A := t28)) (Term.prim (A := Ty.unit) (B := t8) 7 false)) (Term.iden (A := t28))) (Term.comp (Term.comp (Term.pair (Term.take (B := t28) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.drop (A := t8) (Term.drop (A := t8) (Term.drop (A := t8) (Term.iden (A := t9))))))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t10)) (Term.prim (A := Ty.unit) (B := t8) 8 true)) (Term.iden (A := t10))) (Term.comp (Term.comp (Term.pair (Term.pair (Term.drop (A := t8) (Term.take (B := t9) (Term.iden (A := t8)))) (Term.take (B := t10) (Term.iden (A := t8)))) (Term.drop (A := t8) (Term.drop (A := t8) (Term.iden (A := t9))))) (Term.prim (A := t29) (B := Ty.unit) 9 true)) (Term.unit (A := Ty.unit))))) (Term.unit (A := Ty.unit))))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit)))))))))) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.pairCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compPairUnitDropRight (Term.comp (Term.pair (Term.pair (Term.drop (A := t8) (Term.take (B := t9) (Term.iden (A := t8)))) (Term.take (B := t10) (Term.iden (A := t8)))) (Term.drop (A := t8) (Term.drop (A := t8) (Term.iden (A := t9))))) (Term.prim (A := t29) (B := Ty.unit) 9 true))))))) (Cert.refl _)))))) (Cert.compCong (Cert.refl _) (Cert.caseCong (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.compCong (Cert.takeCong Cert.pairEta) (Cert.refl _)) (Cert.refl _))) (Cert.refl _))))

end Full_hl_htlc_complete

namespace Full_hl_sighash_none
abbrev t0 : Ty := Ty.sum Ty.unit Ty.unit
abbrev t1 : Ty := Ty.prod t0 t0
abbrev t2 : Ty := Ty.prod t1 t1
abbrev t3 : Ty := Ty.prod t2 t2
abbrev t4 : Ty := Ty.prod t3 t3
abbrev t5 : Ty := Ty.prod t4 t4
abbrev t6 : Ty := Ty.prod t5 t5
abbrev t7 : Ty := Ty.prod t6 t6
abbrev t8 : Ty := Ty.prod t7 t7
abbrev t9 : Ty := Ty.sum Ty.unit t8
abbrev t10 : Ty := Ty.sum Ty.unit t7
abbrev t11 : Ty := Ty.sum Ty.unit t6
abbrev t12 : Ty := Ty.sum Ty.unit t5
abbrev t13 : Ty := Ty.sum Ty.unit t4
abbrev t14 : Ty := Ty.sum Ty.unit t3
abbrev t15 : Ty := Ty.prod t13 t14
abbrev t16 : Ty := Ty.prod t12 t15
abbrev t17 : Ty := Ty.prod t11 t16
abbrev t18 : Ty := Ty.prod t10 t17
abbrev t19 : Ty := Ty.prod t9 t18
abbrev t20 : Ty := Ty.prod t6 t8
abbrev t21 : Ty := Ty.prod t19 t20
abbrev t22 : Ty := Ty.prod t21 Ty.unit
abbrev t23 : Ty := Ty.prod t21 t8
abbrev t24 : Ty := Ty.prod t21 t22
abbrev t25 : Ty := Ty.prod t21 t24
abbrev t26 : Ty := Ty.prod t21 t5
abbrev t27 : Ty := Ty.prod t21 t25
abbrev t28 : Ty := Ty.prod t21 t27
abbrev t29 : Ty := Ty.prod t21 t28
abbrev t30 : Ty := Ty.prod t21 t29
abbrev t31 : Ty := Ty.prod t21 t30
abbrev t32 : Ty := Ty.prod t21 t31
abbrev t33 : Ty := Ty.prod t8 t32
abbrev t34 : Ty := Ty.prod t8 t33
abbrev t35 : Ty := Ty.prod t8 t8
abbrev t36 : Ty := Ty.prod t35 t35

/-- Unpruned original program for `hl_sighash_none` (approx node cost `65714` mWU, base Liquid cost `187139` mWU). -/
def orig : Term Ty.unit Ty.unit :=
  (Term.comp (Term.pair (Term.comp (Term.unit (A := Ty.unit)) (Term.prim (A := Ty.unit) (B := t21) 0 false)) (Term.iden (A := Ty.unit))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := Ty.unit) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t22)) (Term.prim (A := Ty.unit) (B := t8) 1 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t22))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t22) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t24)) (Term.prim (A := Ty.unit) (B := t8) 1 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t24))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t24) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t25)) (Term.prim (A := Ty.unit) (B := t5) 3 true))) (Term.prim (A := t26) (B := t21) 4 true)) (Term.iden (A := t25))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t25) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t27)) (Term.prim (A := Ty.unit) (B := t5) 5 true))) (Term.prim (A := t26) (B := t21) 4 true)) (Term.iden (A := t27))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t27) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t28)) (Term.prim (A := Ty.unit) (B := t8) 6 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t28))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t28) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t29)) (Term.prim (A := Ty.unit) (B := t8) 7 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t29))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t29) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t30)) (Term.prim (A := Ty.unit) (B := t8) 8 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t30))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t30) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t31)) (Term.prim (A := Ty.unit) (B := t5) 9 true))) (Term.prim (A := t26) (B := t21) 4 true)) (Term.iden (A := t31))) (Term.comp (Term.pair (Term.comp (Term.comp (Term.take (B := t31) (Term.iden (A := t21))) (Term.prim (A := t21) (B := t8) 10 true)) (Term.iden (A := t8))) (Term.iden (A := t32))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t33)) (Term.prim (A := Ty.unit) (B := t8) 11 false)) (Term.iden (A := t33))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.pair (Term.take (B := t33) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.take (B := t32) (Term.iden (A := t8))))) (Term.prim (A := t34) (B := t35) 12 false)) (Term.prim (A := t36) (B := Ty.unit) 13 true)) (Term.unit (A := t34))) (Term.drop (A := Ty.unit) (Term.iden (A := Ty.unit)))))))))))))))

/-- Certified-optimized program for `hl_sighash_none` (2 verified rewrite steps, approx node cost `64958` mWU). -/
def opt : Term Ty.unit Ty.unit :=
  (Term.comp (Term.pair (Term.comp (Term.unit (A := Ty.unit)) (Term.prim (A := Ty.unit) (B := t21) 0 false)) (Term.iden (A := Ty.unit))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := Ty.unit) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t22)) (Term.prim (A := Ty.unit) (B := t8) 1 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t22))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t22) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t24)) (Term.prim (A := Ty.unit) (B := t8) 1 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t24))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t24) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t25)) (Term.prim (A := Ty.unit) (B := t5) 3 true))) (Term.prim (A := t26) (B := t21) 4 true)) (Term.iden (A := t25))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t25) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t27)) (Term.prim (A := Ty.unit) (B := t5) 5 true))) (Term.prim (A := t26) (B := t21) 4 true)) (Term.iden (A := t27))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t27) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t28)) (Term.prim (A := Ty.unit) (B := t8) 6 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t28))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t28) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t29)) (Term.prim (A := Ty.unit) (B := t8) 7 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t29))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t29) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t30)) (Term.prim (A := Ty.unit) (B := t8) 8 true))) (Term.prim (A := t23) (B := t21) 2 true)) (Term.iden (A := t30))) (Term.comp (Term.pair (Term.comp (Term.pair (Term.take (B := t30) (Term.iden (A := t21))) (Term.comp (Term.unit (A := t31)) (Term.prim (A := Ty.unit) (B := t5) 9 true))) (Term.prim (A := t26) (B := t21) 4 true)) (Term.iden (A := t31))) (Term.comp (Term.pair (Term.comp (Term.take (B := t31) (Term.iden (A := t21))) (Term.prim (A := t21) (B := t8) 10 true)) (Term.iden (A := t32))) (Term.comp (Term.pair (Term.comp (Term.unit (A := t33)) (Term.prim (A := Ty.unit) (B := t8) 11 false)) (Term.iden (A := t33))) (Term.comp (Term.comp (Term.pair (Term.pair (Term.take (B := t33) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.take (B := t32) (Term.iden (A := t8))))) (Term.prim (A := t34) (B := t35) 12 false)) (Term.prim (A := t36) (B := Ty.unit) 13 true)) (Term.unit (A := Ty.unit))))))))))))))

/-- End-to-end kernel-checked semantic equivalence certificate for `hl_sighash_none`. -/
theorem full_cert : orig ≈ opt :=
  Cert.sound (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.refl _) (Cert.compCong (Cert.pairCong (Cert.compIdenR (Term.comp (Term.take (B := t31) (Term.iden (A := t21))) (Term.prim (A := t21) (B := t8) 10 true))) (Cert.refl _)) (Cert.compCong (Cert.refl _) (Cert.compPairUnitDropRight (Term.comp (Term.pair (Term.pair (Term.take (B := t33) (Term.iden (A := t8))) (Term.drop (A := t8) (Term.take (B := t32) (Term.iden (A := t8))))) (Term.prim (A := t34) (B := t35) 12 false)) (Term.prim (A := t36) (B := Ty.unit) 13 true))))))))))))))

end Full_hl_sighash_none

end SimplicityOpt.GeneratedCert
