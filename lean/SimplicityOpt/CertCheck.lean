import SimplicityOpt.Rules

/-!
# SimplicityOpt.CertCheck — Verified Rewrite-Trace Certificate Checker

Typed equivalence certificate DSL (`Cert`) covering every rewrite rule in Passes 1–4,
with unconditional soundness theorem `Cert.sound : Cert t1 t2 → t1 ≈ t2`.
-/


namespace SimplicityOpt

inductive Cert : ∀ {A B : Ty}, Term A B → Term A B → Prop where
  | refl {A B} (t : Term A B) : Cert t t
  | symm {A B} {s t : Term A B} : Cert s t → Cert t s
  | trans {A B} {s t u : Term A B} : Cert s t → Cert t u → Cert s u
  | compCong {A B C} {s1 s2 : Term A B} {t1 t2 : Term B C} :
      Cert s1 s2 → Cert t1 t2 → Cert (Term.comp s1 t1) (Term.comp s2 t2)
  | pairCong {A B C} {s1 s2 : Term A B} {t1 t2 : Term A C} :
      Cert s1 s2 → Cert t1 t2 → Cert (Term.pair s1 t1) (Term.pair s2 t2)
  | takeCong {A B C} {t1 t2 : Term A C} :
      Cert t1 t2 → Cert (Term.take (B := B) t1) (Term.take t2)
  | dropCong {A B C} {t1 t2 : Term B C} :
      Cert t1 t2 → Cert (Term.drop (A := A) t1) (Term.drop t2)
  | injlCong {A B C} {t1 t2 : Term A B} :
      Cert t1 t2 → Cert (Term.injl (C := C) t1) (Term.injl t2)
  | injrCong {A B C} {t1 t2 : Term A C} :
      Cert t1 t2 → Cert (Term.injr (B := B) t1) (Term.injr t2)
  | caseCong {A B C D} {s1 s2 : Term (Ty.prod A C) D} {t1 t2 : Term (Ty.prod B C) D} :
      Cert s1 s2 → Cert t1 t2 → Cert (Term.case s1 t1) (Term.case s2 t2)
  | assertlCong {A B C D} {s1 s2 : Term (Ty.prod A C) D} :
      Cert s1 s2 → Cert (Term.assertl (B := B) s1) (Term.assertl s2)
  | assertrCong {A B C D} {t1 t2 : Term (Ty.prod B C) D} :
      Cert t1 t2 → Cert (Term.assertr (A := A) t1) (Term.assertr t2)
  | compIdenL {A B} (f : Term A B) : Cert (Term.comp Term.iden f) f
  | compIdenR {A B} (f : Term A B) : Cert (Term.comp f Term.iden) f
  | compAssoc {A B C D} (f : Term A B) (g : Term B C) (h : Term C D) :
      Cert (Term.comp (Term.comp f g) h) (Term.comp f (Term.comp g h))
  | compUnitPure {A B} (f : Term A B) (hf : Term.mayFail f = false) :
      Cert (Term.comp f Term.unit) Term.unit
  | takeUnit {A B} : Cert (Term.take (A := A) (B := B) Term.unit) Term.unit
  | dropUnit {A B} : Cert (Term.drop (A := A) (B := B) Term.unit) Term.unit
  | pairEta {A B} :
      Cert (Term.pair (Term.take (B := B) Term.iden) (Term.drop (A := A) Term.iden)) Term.iden
  | compPairTakePure {A B C D} (f : Term A B) (g : Term A C) (h : Term B D)
      (hg : Term.mayFail g = false) :
      Cert (Term.comp (Term.pair f g) (Term.take h)) (Term.comp f h)
  | compPairDropPure {A B C D} (f : Term A B) (g : Term A C) (h : Term C D)
      (hf : Term.mayFail f = false) :
      Cert (Term.comp (Term.pair f g) (Term.drop h)) (Term.comp g h)
  | compPairPairTakeDrop {A B C D E}
      (f : Term A B) (g : Term A C) (h : Term B D) (k : Term C E) :
      Cert (Term.comp (Term.pair f g) (Term.pair (Term.take h) (Term.drop k)))
           (Term.pair (Term.comp f h) (Term.comp g k))
  | compPairPairDropTake {A B C D E}
      (f : Term A B) (g : Term A C) (h : Term B D) (k : Term C E) :
      Cert (Term.comp (Term.pair f g) (Term.pair (Term.drop k) (Term.take h)))
           (Term.pair (Term.comp g k) (Term.comp f h))
  | compPairUnitDrop {A B} (r : Term A B) :
      Cert (Term.comp (Term.pair Term.unit r) (Term.drop Term.iden)) r
  | compPairUnitTake {A B} (r : Term A B) :
      Cert (Term.comp (Term.pair r Term.unit) (Term.take Term.iden)) r
  | compPairUnitDropRight {A B} (e : Term A B) :
      Cert (Term.comp (Term.pair e Term.unit) (Term.drop Term.iden)) (Term.comp e Term.unit)
  | unitGuardCollapse {A B U1 U2} (e1 : Term A U1) (e2 : Term A U2) (r : Term A B) :
      Cert (Term.comp (Term.pair e1 (Term.comp (Term.pair e2 r) (Term.drop Term.iden))) (Term.drop Term.iden))
           (Term.comp (Term.pair (Term.pair e1 e2) r) (Term.drop Term.iden))
  | unitGuardTailUnit {A} (e r : Term A Ty.unit) :
      Cert (Term.comp (Term.pair e r) (Term.drop Term.iden))
           (Term.comp (Term.pair e r) Term.unit)
  | pairTake {A B C D} (f : Term A C) (g : Term A D) :
      Cert (Term.pair (Term.take (B := B) f) (Term.take g)) (Term.take (Term.pair f g))
  | pairDrop {A B C D} (f : Term B C) (g : Term B D) :
      Cert (Term.pair (Term.drop (A := A) f) (Term.drop g)) (Term.drop (Term.pair f g))
  | compTake {A B C D} (f : Term A C) (g : Term C D) :
      Cert (Term.comp (Term.take (B := B) f) g) (Term.take (Term.comp f g))
  | compDrop {A B C D} (f : Term B C) (g : Term C D) :
      Cert (Term.comp (Term.drop (A := A) f) g) (Term.drop (Term.comp f g))
  | compPairInjlCase {A B C D E}
      (f : Term A B) (g : Term A D) (l : Term (Ty.prod B D) E) (r : Term (Ty.prod C D) E) :
      Cert (Term.comp (Term.pair (Term.injl f) g) (Term.case l r)) (Term.comp (Term.pair f g) l)
  | compPairInjrCase {A B C D E}
      (f : Term A C) (g : Term A D) (l : Term (Ty.prod B D) E) (r : Term (Ty.prod C D) E) :
      Cert (Term.comp (Term.pair (Term.injr f) g) (Term.case l r)) (Term.comp (Term.pair f g) r)
  | caseDropSame {A B C D} (f : Term C D) :
      Cert (Term.case (Term.drop (A := A) f) (Term.drop (A := B) f)) (Term.drop f)
  | caseEta {A B C} :
      Cert (Term.case (Term.injl (C := B) (Term.take (B := C) Term.iden))
                      (Term.injr (B := A) (Term.take (B := C) Term.iden)))
           (Term.take Term.iden)
  | compCaseDistrib {A B C D E}
      (l : Term (Ty.prod A C) D) (r : Term (Ty.prod B C) D) (k : Term D E) :
      Cert (Term.comp (Term.case l r) k) (Term.case (Term.comp l k) (Term.comp r k))
  | compPairDistribPure {A B C D}
      (f : Term A B) (g : Term B C) (h : Term B D)
      (hf : Term.mayFail f = false) :
      Cert (Term.comp f (Term.pair g h)) (Term.pair (Term.comp f g) (Term.comp f h))
  | takeInjl {A B C D} (f : Term A C) :
      Cert (Term.take (B := B) (Term.injl (C := D) f)) (Term.injl (Term.take f))
  | takeInjr {A B C D} (f : Term A D) :
      Cert (Term.take (B := B) (Term.injr (B := C) f)) (Term.injr (Term.take f))
  | dropInjl {A B C D} (f : Term B C) :
      Cert (Term.drop (A := A) (Term.injl (C := D) f)) (Term.injl (Term.drop f))
  | dropInjr {A B C D} (f : Term B D) :
      Cert (Term.drop (A := A) (Term.injr (B := C) f)) (Term.injr (Term.drop f))
  | compInjl {A B C D} (f : Term A B) (g : Term B C) :
      Cert (Term.comp f (Term.injl (C := D) g)) (Term.injl (Term.comp f g))
  | compInjr {A B C D} (f : Term A B) (g : Term B D) :
      Cert (Term.comp f (Term.injr (B := C) g)) (Term.injr (Term.comp f g))
  | caseInjl {A B C D E} (l : Term (Ty.prod A C) D) (r : Term (Ty.prod B C) D) :
      Cert (Term.case (Term.injl (C := E) l) (Term.injl (C := E) r)) (Term.injl (Term.case l r))
  | caseInjr {A B C D E} (l : Term (Ty.prod A C) E) (r : Term (Ty.prod B C) E) :
      Cert (Term.case (Term.injr (B := D) l) (Term.injr (B := D) r)) (Term.injr (Term.case l r))
  | assertlInjl {A B C D E} (l : Term (Ty.prod A C) D) :
      Cert (Term.assertl (B := B) (Term.injl (C := E) l)) (Term.injl (Term.assertl (B := B) l))
  | assertlInjr {A B C D E} (l : Term (Ty.prod A C) E) :
      Cert (Term.assertl (B := B) (Term.injr (B := D) l)) (Term.injr (Term.assertl (B := B) l))
  | assertrInjl {A B C D E} (r : Term (Ty.prod B C) D) :
      Cert (Term.assertr (A := A) (Term.injl (C := E) r)) (Term.injl (Term.assertr (A := A) r))
  | assertrInjr {A B C D E} (r : Term (Ty.prod B C) E) :
      Cert (Term.assertr (A := A) (Term.injr (B := D) r)) (Term.injr (Term.assertr (A := A) r))
  | frameRebalance {A B B' C} (f : Term A B) (g : Term B C) (pi : Term B B') (inv : Term B' B)
      (hiso : Cert (Term.comp pi inv) Term.iden) :
      Cert (Term.comp (Term.comp f pi) (Term.comp inv g)) (Term.comp f g)
  | passthroughElim {A B P C} (f1 : Term A (Ty.prod B P)) (sel : Term A P) (f2 : Term (Ty.prod B P) C)
      (hpass : Cert (Term.comp f1 (Term.drop Term.iden)) sel)
      (hsel_pure : Term.mayFail sel = false) :
      Cert (Term.comp (Term.pair (Term.comp f1 (Term.take Term.iden)) sel) f2) (Term.comp f1 f2)
  | envNarrow {A B C B'} (f : Term A B) (g : Term B C) (proj : Term B B') (g' : Term B' C)
      (hnarrow : Cert (Term.comp proj g') g) :
      Cert (Term.comp f g) (Term.comp (Term.comp f proj) g')
  | compPairInjlAssertl {A B C D E}
      (f : Term A B) (g : Term A D) (l : Term (Ty.prod B D) E) :
      Cert (Term.comp (Term.pair (Term.injl (C := C) f) g) (Term.assertl l)) (Term.comp (Term.pair f g) l)
  | compPairInjrAssertr {A B C D E}
      (f : Term A C) (g : Term A D) (r : Term (Ty.prod C D) E) :
      Cert (Term.comp (Term.pair (Term.injr (B := B) f) g) (Term.assertr r)) (Term.comp (Term.pair f g) r)
  | compCaseAssertlInjl {A B C D E}
      (l : Term (Ty.prod A C) D) (r : Term (Ty.prod B C) (Ty.sum D E)) :
      Cert (Term.comp (Term.pair (Term.case (Term.injl (C := E) l) r) Term.unit) (Term.assertl (Term.take Term.iden)))
           (Term.case l (Term.comp (Term.pair r Term.unit) (Term.assertl (Term.take Term.iden))))

/-- Unconditional machine-checked soundness of every rewrite certificate. -/
theorem Cert.sound {A B : Ty} {t1 t2 : Term A B} (c : Cert t1 t2) : t1 ≈ t2 := by
  induction c with
  | refl _ => exact Term.Equiv.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | compCong _ _ ihs iht =>
    intro env a
    simp only [Term.eval, ihs env a]
    cases Term.eval env _ a with
    | none => rfl
    | some b => exact iht env b
  | pairCong _ _ ihs iht =>
    intro env a; simp only [Term.eval, ihs env a, iht env a]
  | takeCong _ ih => intro env a; exact ih env a.1
  | dropCong _ ih => intro env a; exact ih env a.2
  | injlCong _ ih => intro env a; simp only [Term.eval, ih env a]
  | injrCong _ ih => intro env a; simp only [Term.eval, ih env a]
  | caseCong _ _ ihs iht =>
    intro env ⟨ab, c⟩; cases ab with | inl x => exact ihs env (x, c) | inr y => exact iht env (y, c)
  | assertlCong _ ih =>
    intro env ⟨ab, c⟩; cases ab with | inl x => exact ih env (x, c) | inr _ => rfl
  | assertrCong _ ih =>
    intro env ⟨ab, c⟩; cases ab with | inl _ => rfl | inr y => exact ih env (y, c)
  | compIdenL f => exact Rules.comp_iden_l f
  | compIdenR f => exact Rules.comp_iden_r f
  | compAssoc f g h => exact Rules.comp_assoc f g h
  | compUnitPure f hf => exact Rules.comp_unit_pure f hf
  | takeUnit => exact Rules.take_unit
  | dropUnit => exact Rules.drop_unit
  | pairEta => exact Rules.pair_eta
  | compPairTakePure f g h hg => exact Rules.comp_pair_take_pure f g h hg
  | compPairDropPure f g h hf => exact Rules.comp_pair_drop_pure f g h hf
  | compPairPairTakeDrop f g h k => exact Rules.comp_pair_pair_take_drop f g h k
  | compPairPairDropTake f g h k => exact Rules.comp_pair_pair_drop_take f g h k
  | compPairUnitDrop r => exact Rules.comp_pair_unit_drop r
  | compPairUnitTake r => exact Rules.comp_pair_unit_take r
  | compPairUnitDropRight e => exact Rules.comp_pair_unit_drop_right e
  | unitGuardCollapse e1 e2 r => exact Rules.unit_guard_collapse e1 e2 r
  | unitGuardTailUnit e r => exact Rules.unit_guard_tail_unit e r
  | pairTake f g => exact Rules.pair_take f g
  | pairDrop f g => exact Rules.pair_drop f g
  | compTake f g => exact Rules.comp_take f g
  | compDrop f g => exact Rules.comp_drop f g
  | compPairInjlCase f g l r => exact Rules.comp_pair_injl_case f g l r
  | compPairInjrCase f g l r => exact Rules.comp_pair_injr_case f g l r
  | caseDropSame f => exact Rules.case_drop_same f
  | caseEta => exact Rules.case_eta
  | compCaseDistrib l r k => exact Rules.comp_case_distrib l r k
  | compPairDistribPure f g h hf => exact Rules.comp_pair_distrib_pure f g h hf
  | takeInjl f => exact Rules.take_injl f
  | takeInjr f => exact Rules.take_injr f
  | dropInjl f => exact Rules.drop_injl f
  | dropInjr f => exact Rules.drop_injr f
  | compInjl f g => exact Rules.comp_injl f g
  | compInjr f g => exact Rules.comp_injr f g
  | caseInjl l r => exact Rules.case_injl l r
  | caseInjr l r => exact Rules.case_injr l r
  | assertlInjl l => exact Rules.assertl_injl l
  | assertlInjr l => exact Rules.assertl_injr l
  | assertrInjl r => exact Rules.assertr_injl r
  | assertrInjr r => exact Rules.assertr_injr r
  | frameRebalance f g pi inv _ ih => exact Rules.frame_rebalance_sound f g pi inv ih
  | passthroughElim f1 sel f2 _ hsel ih => exact Rules.passthrough_elim_sound f1 sel f2 ih hsel
  | envNarrow f g proj g' _ ih => exact (Rules.env_narrow_sound f g proj g' ih).symm
  | compPairInjlAssertl f g l => exact Rules.comp_pair_injl_assertl f g l
  | compPairInjrAssertr f g r => exact Rules.comp_pair_injr_assertr f g r
  | compCaseAssertlInjl l r => exact Rules.comp_case_assertl_injl l r

end SimplicityOpt
