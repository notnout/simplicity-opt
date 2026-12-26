import SimplicityOpt.Effects

/-!
# SimplicityOpt.Rules — Machine-Checked Combinator Rewrite Rules

Every algebraic rewrite rule applied by Passes 1–4 (`env_narrow`, `algebraic`,
`const_fold`, and `egg` e-graph) is proved sound here over the partial failure semantics.
-/


namespace SimplicityOpt
namespace Rules

open Term

/-! ## 1. Category Laws -/

theorem comp_iden_l {A B : Ty} (f : Term A B) : comp iden f ≈ f := fun _ _ => rfl

theorem comp_iden_r {A B : Ty} (f : Term A B) : comp f iden ≈ f := by
  intro env a; simp only [eval]; cases eval env f a <;> rfl

theorem comp_assoc {A B C D : Ty} (f : Term A B) (g : Term B C) (h : Term C D) :
    comp (comp f g) h ≈ comp f (comp g h) := by
  intro env a; simp only [eval]; cases eval env f a <;> rfl

theorem comp_unit_pure {A B : Ty} (f : Term A B) (hf : mayFail f = false) :
    comp f unit ≈ unit := by
  intro env a
  obtain ⟨b, hb⟩ := eval_total_of_not_mayFail f env hf a
  simp [eval, hb]

theorem take_unit {A B : Ty} : take (A := A) (B := B) unit ≈ unit := fun _ _ => rfl
theorem drop_unit {A B : Ty} : drop (A := A) (B := B) unit ≈ unit := fun _ _ => rfl
theorem take_fail {A B C : Ty} : take (A := A) (B := B) (C := C) fail ≈ fail := fun _ _ => rfl
theorem drop_fail {A B C : Ty} : drop (A := A) (B := B) (C := C) fail ≈ fail := fun _ _ => rfl

/-! ## 2. Product Beta, Eta & Failure-Commutative Swaps -/

theorem pair_eta {A B : Ty} : pair (take (A := A) (B := B) iden) (drop iden) ≈ iden :=
  fun _ _ => rfl

theorem comp_pair_take_pure {A B C D : Ty} (f : Term A B) (g : Term A C) (h : Term B D)
    (hg : mayFail g = false) :
    comp (pair f g) (take h) ≈ comp f h := by
  intro env a
  simp only [eval]
  cases eval env f a with
  | none => rfl
  | some b =>
    obtain ⟨c, hc⟩ := eval_total_of_not_mayFail g env hg a
    simp [eval, hc]

theorem comp_pair_drop_pure {A B C D : Ty} (f : Term A B) (g : Term A C) (h : Term C D)
    (hf : mayFail f = false) :
    comp (pair f g) (drop h) ≈ comp g h := by
  intro env a
  simp only [eval]
  obtain ⟨b, hb⟩ := eval_total_of_not_mayFail f env hf a
  cases eval env g a with
  | none => simp [hb]
  | some c => simp [eval, hb]

/-- Unconditionally valid (even when `f`, `g`, `h`, `k` may fail). -/
theorem comp_pair_pair_take_drop {A B C D E : Ty}
    (f : Term A B) (g : Term A C) (h : Term B D) (k : Term C E) :
    comp (pair f g) (pair (take h) (drop k)) ≈ pair (comp f h) (comp g k) := by
  intro env a
  cases hf : eval env f a <;> cases hg : eval env g a
  case none.none => simp [eval, hf]
  case none.some c => simp [eval, hf]
  case some.none b => cases hh : eval env h b <;> simp [eval, hf, hg, hh]
  case some.some b c => cases hh : eval env h b <;> cases hk : eval env k c <;> simp [eval, hf, hg, hh, hk]

/-- Failure-commutativity of `pair` enables swapping `take`/`drop` even with `mayFail = true`. -/
theorem comp_pair_pair_drop_take {A B C D E : Ty}
    (f : Term A B) (g : Term A C) (h : Term B D) (k : Term C E) :
    comp (pair f g) (pair (drop k) (take h)) ≈ pair (comp g k) (comp f h) := by
  intro env a
  cases hf : eval env f a <;> cases hg : eval env g a
  case none.none => simp [eval, hf, hg]
  case none.some c => cases hk : eval env k c <;> simp [eval, hf, hg, hk]
  case some.none b => simp [eval, hf, hg]
  case some.some b c => cases hh : eval env h b <;> cases hk : eval env k c <;> simp [eval, hf, hg, hh, hk]

theorem comp_pair_unit_drop {A B : Ty} (r : Term A B) :
    comp (pair unit r) (drop iden) ≈ r := by
  intro env a; simp only [eval]; cases eval env r a <;> rfl

theorem comp_pair_unit_take {A B : Ty} (r : Term A B) :
    comp (pair r unit) (take iden) ≈ r := by
  intro env a; simp only [eval]; cases eval env r a <;> rfl

theorem comp_pair_unit_drop_right {A B : Ty} (e : Term A B) :
    comp (pair e unit) (drop iden) ≈ comp e unit := by
  intro env a; simp only [eval]; cases eval env e a <;> rfl

theorem unit_guard_collapse {A B U1 U2 : Ty} (e1 : Term A U1) (e2 : Term A U2) (r : Term A B) :
    comp (pair e1 (comp (pair e2 r) (drop iden))) (drop iden)
    ≈ comp (pair (pair e1 e2) r) (drop iden) := by
  intro env a
  simp only [eval]
  cases eval env e1 a <;> cases eval env e2 a <;> cases eval env r a <;> rfl

theorem unit_guard_tail_unit {A : Ty} (e r : Term A Ty.unit) :
    comp (pair e r) (drop iden) ≈ comp (pair e r) unit := by
  intro env a
  simp only [eval]
  cases eval env e a <;> cases eval env r a <;> rfl

/-! ## 3. `take`/`drop` Cursor Hoisting -/

theorem pair_take {A B C D : Ty} (f : Term A C) (g : Term A D) :
    pair (take (B := B) f) (take g) ≈ take (pair f g) := fun _ _ => rfl
theorem pair_drop {A B C D : Ty} (f : Term B C) (g : Term B D) :
    pair (drop (A := A) f) (drop g) ≈ drop (pair f g) := fun _ _ => rfl
theorem injl_take {A B C D : Ty} (f : Term A C) :
    injl (C := D) (take (B := B) f) ≈ take (injl f) := fun _ _ => rfl
theorem injr_take {A B C D : Ty} (f : Term A D) :
    injr (B := C) (take (B := B) f) ≈ take (injr f) := fun _ _ => rfl
theorem injl_drop {A B C D : Ty} (f : Term B C) :
    injl (C := D) (drop (A := A) f) ≈ drop (injl f) := fun _ _ => rfl
theorem injr_drop {A B C D : Ty} (f : Term B D) :
    injr (B := C) (drop (A := A) f) ≈ drop (injr f) := fun _ _ => rfl
theorem comp_take {A B C D : Ty} (f : Term A C) (g : Term C D) :
    comp (take (B := B) f) g ≈ take (comp f g) := fun _ _ => rfl
theorem comp_drop {A B C D : Ty} (f : Term B C) (g : Term C D) :
    comp (drop (A := A) f) g ≈ drop (comp f g) := fun _ _ => rfl

/-! ## 4. Sum Beta, Eta & Commuting Conversions -/

theorem comp_pair_injl_case {A B C D E : Ty}
    (f : Term A B) (g : Term A D) (l : Term (Ty.prod B D) E) (r : Term (Ty.prod C D) E) :
    comp (pair (injl f) g) (case l r) ≈ comp (pair f g) l := by
  intro env a
  simp only [eval]
  cases eval env f a with
  | none => rfl
  | some b => cases eval env g a <;> rfl

theorem comp_pair_injr_case {A B C D E : Ty}
    (f : Term A C) (g : Term A D) (l : Term (Ty.prod B D) E) (r : Term (Ty.prod C D) E) :
    comp (pair (injr f) g) (case l r) ≈ comp (pair f g) r := by
  intro env a
  simp only [eval]
  cases eval env f a with
  | none => rfl
  | some c => cases eval env g a <;> rfl

theorem comp_pair_injl_assertl {A B C D E : Ty}
    (f : Term A B) (g : Term A D) (l : Term (Ty.prod B D) E) :
    comp (pair (injl (C := C) f) g) (assertl l) ≈ comp (pair f g) l := by
  intro env a
  simp only [eval]
  cases eval env f a with
  | none => rfl
  | some b => cases eval env g a <;> rfl

theorem comp_pair_injr_assertr {A B C D E : Ty}
    (f : Term A C) (g : Term A D) (r : Term (Ty.prod C D) E) :
    comp (pair (injr (B := B) f) g) (assertr r) ≈ comp (pair f g) r := by
  intro env a
  simp only [eval]
  cases eval env f a with
  | none => rfl
  | some c => cases eval env g a <;> rfl

theorem case_drop_same {A B C D : Ty} (f : Term C D) :
    case (drop (A := A) f) (drop (A := B) f) ≈ drop f := by
  intro env ⟨ab, c⟩; cases ab <;> rfl

theorem case_eta {A B C : Ty} :
    case (injl (C := B) (take (B := C) iden)) (injr (B := A) (take (B := C) iden))
    ≈ take iden := by
  intro env ⟨ab, c⟩; cases ab <;> rfl

theorem comp_case_distrib {A B C D E : Ty}
    (l : Term (Ty.prod A C) D) (r : Term (Ty.prod B C) D) (k : Term D E) :
    comp (case l r) k ≈ case (comp l k) (comp r k) := by
  intro env ⟨ab, c⟩; cases ab <;> rfl

theorem comp_pair_bool_flip {A C D : Ty}
    (b : Term A (Ty.sum Ty.unit Ty.unit)) (g : Term A C)
    (l r : Term (Ty.prod Ty.unit C) D) :
    comp (pair (comp b (comp (pair iden unit) (case (take (injr unit)) (take (injl unit))))) g) (case l r)
    ≈ comp (pair b g) (case r l) := by
  intro env a
  simp only [eval]
  cases eval env b a with
  | none => rfl
  | some bu => cases bu <;> cases eval env g a <;> rfl

/-! ## 5. Environment Narrowing & Pair Distribution -/

/-- General Pass-1 soundness: whenever `comp proj g' ≈ g`, replacing `comp f g` with
    `comp (comp f proj) g'` preserves exact semantics (including all failures and witnesses). -/
theorem env_narrow_sound {A B C B' : Ty}
    (f : Term A B) (g : Term B C) (proj : Term B B') (g' : Term B' C)
    (hnarrow : comp proj g' ≈ g) :
    comp (comp f proj) g' ≈ comp f g := by
  intro env a
  calc eval env (comp (comp f proj) g') a
      = eval env (comp f (comp proj g')) a := comp_assoc f proj g' env a
    _ = eval env (comp f g) a := by
        simp only [eval]
        cases eval env f a with
        | none => rfl
        | some b => exact hnarrow env b

/-- Distribution rule guarded against duplicating `mayFail` expressions in `egg`. -/
theorem comp_pair_distrib_pure {A B C D : Ty}
    (f : Term A B) (g : Term B C) (h : Term B D)
    (hf : mayFail f = false) :
    comp f (pair g h) ≈ pair (comp f g) (comp f h) := by
  intro env a
  obtain ⟨b, hb⟩ := eval_total_of_not_mayFail f env hf a
  simp [eval, hb]

/-! ## 6. Sum-Hoisting, Frame Rebalancing & Passthrough Elimination -/

theorem take_injl {A B C D : Ty} (f : Term A C) :
    take (B := B) (injl (C := D) f) ≈ injl (take f) := fun _ _ => rfl

theorem take_injr {A B C D : Ty} (f : Term A D) :
    take (B := B) (injr (B := C) f) ≈ injr (take f) := fun _ _ => rfl

theorem drop_injl {A B C D : Ty} (f : Term B C) :
    drop (A := A) (injl (C := D) f) ≈ injl (drop f) := fun _ _ => rfl

theorem drop_injr {A B C D : Ty} (f : Term B D) :
    drop (A := A) (injr (B := C) f) ≈ injr (drop f) := fun _ _ => rfl

theorem comp_injl {A B C D : Ty} (f : Term A B) (g : Term B C) :
    comp f (injl (C := D) g) ≈ injl (comp f g) := by
  intro env a; simp only [eval]; cases eval env f a <;> rfl

theorem comp_injr {A B C D : Ty} (f : Term A B) (g : Term B D) :
    comp f (injr (B := C) g) ≈ injr (comp f g) := by
  intro env a; simp only [eval]; cases eval env f a <;> rfl

theorem case_injl {A B C D E : Ty}
    (l : Term (Ty.prod A C) D) (r : Term (Ty.prod B C) D) :
    case (injl (C := E) l) (injl (C := E) r) ≈ injl (case l r) := by
  intro env ⟨ab, c⟩; cases ab <;> rfl

theorem case_injr {A B C D E : Ty}
    (l : Term (Ty.prod A C) E) (r : Term (Ty.prod B C) E) :
    case (injr (B := D) l) (injr (B := D) r) ≈ injr (case l r) := by
  intro env ⟨ab, c⟩; cases ab <;> rfl

theorem assertl_injl {A B C D E : Ty} (l : Term (Ty.prod A C) D) :
    assertl (B := B) (injl (C := E) l) ≈ injl (assertl (B := B) l) := by
  intro env ⟨ab, c⟩; cases ab <;> rfl

theorem assertl_injr {A B C D E : Ty} (l : Term (Ty.prod A C) E) :
    assertl (B := B) (injr (B := D) l) ≈ injr (assertl (B := B) l) := by
  intro env ⟨ab, c⟩; cases ab <;> rfl

theorem assertr_injl {A B C D E : Ty} (r : Term (Ty.prod B C) D) :
    assertr (A := A) (injl (C := E) r) ≈ injl (assertr (A := A) r) := by
  intro env ⟨ab, c⟩; cases ab <;> rfl

theorem assertr_injr {A B C D E : Ty} (r : Term (Ty.prod B C) E) :
    assertr (A := A) (injr (B := D) r) ≈ injr (assertr (A := A) r) := by
  intro env ⟨ab, c⟩; cases ab <;> rfl

/-- `unwrap_left` fusion into `Case` when left arm produces `injl`. -/
theorem comp_case_assertl_injl {A B C D E : Ty}
    (l : Term (Ty.prod A C) D) (r : Term (Ty.prod B C) (Ty.sum D E)) :
    comp (pair (case (injl (C := E) l) r) unit) (assertl (take iden))
    ≈ case l (comp (pair r unit) (assertl (take iden))) := by
  intro env ⟨ab, c⟩
  cases ab with
  | inl a =>
    simp only [eval]
    cases eval env l (a, c) <;> rfl
  | inr b =>
    simp only [eval]

/-- Soundness of Huffman/permutation product-frame rebalancing via an isomorphism `(pi, inv)`. -/
theorem frame_rebalance_sound {A B B' C : Ty}
    (f : Term A B) (g : Term B C) (pi : Term B B') (inv : Term B' B)
    (hiso : comp pi inv ≈ iden) :
    comp (comp f pi) (comp inv g) ≈ comp f g := by
  intro env a
  simp only [eval]
  cases hf : eval env f a with
  | none => rfl
  | some b =>
    have h := hiso env b
    simp only [eval] at h
    cases hpi : eval env pi b with
    | none =>
      rw [hpi] at h
      cases h
    | some b' =>
      rw [hpi] at h
      dsimp only at h ⊢
      rw [hpi]
      dsimp only
      rw [h]

/-- Soundness of passthrough invariant elimination: when `f1`'s right output is verbatim `sel`
    from its input `A`, reconstructing it from `A` while running `f1_slim := comp f1 (take iden)`
    preserves exact partial failure semantics. -/
theorem passthrough_elim_sound {A B P C : Ty}
    (f1 : Term A (Ty.prod B P)) (sel : Term A P) (f2 : Term (Ty.prod B P) C)
    (hpass : comp f1 (drop iden) ≈ sel)
    (hsel_pure : mayFail sel = false) :
    comp (pair (comp f1 (take iden)) sel) f2 ≈ comp f1 f2 := by
  intro env a
  simp only [eval]
  cases hf : eval env f1 a with
  | none => rfl
  | some bp =>
    obtain ⟨b, p⟩ := bp
    have hp := hpass env a
    simp only [eval, hf] at hp
    obtain ⟨p', hp'⟩ := eval_total_of_not_mayFail sel env hsel_pure a
    rw [hp'] at hp
    injection hp with heq
    subst heq
    simp [eval, hp']

/-! ## 7. Path-Sensitive & Domain-Exhaustion Rules -/

/-- General static `case` elimination on the left arm for any (possibly failing) producer `f`
    whose output tag is provably `Sum.inl ()` on every succeeding execution. -/
theorem comp_pair_unit_case_l {A C D : Ty}
    (f : Term A (Ty.prod (Ty.sum Ty.unit Ty.unit) C))
    (l r : Term (Ty.prod Ty.unit C) D)
    (htag : ∀ env a b c, eval env f a = some (b, c) → b = Sum.inl ()) :
    comp f (case l r) ≈ comp (pair unit (comp f (drop iden))) l := by
  intro env a
  simp only [eval]
  cases hf : eval env f a with
  | none => rfl
  | some bc =>
    obtain ⟨b, c⟩ := bc
    have hb := htag env a b c hf
    subst hb
    rfl

/-- General static `case` elimination on the right arm for any (possibly failing) producer `f`
    whose output tag is provably `Sum.inr ()` on every succeeding execution. -/
theorem comp_pair_unit_case_r {A C D : Ty}
    (f : Term A (Ty.prod (Ty.sum Ty.unit Ty.unit) C))
    (l r : Term (Ty.prod Ty.unit C) D)
    (htag : ∀ env a b c, eval env f a = some (b, c) → b = Sum.inr ()) :
    comp f (case l r) ≈ comp (pair unit (comp f (drop iden))) r := by
  intro env a
  simp only [eval]
  cases hf : eval env f a with
  | none => rfl
  | some bc =>
    obtain ⟨b, c⟩ := bc
    have hb := htag env a b c hf
    subst hb
    rfl

/-- Inside the left arm of a 1-bit `case`, a duplicated copy of the scrutinee bit may be replaced by `injl unit`. -/
theorem case_refine_bit_l {C D : Ty}
    (l : Term (Ty.prod (Ty.sum Ty.unit Ty.unit) C) D)
    (r : Term (Ty.prod Ty.unit (Ty.prod (Ty.sum Ty.unit Ty.unit) C)) D) :
    comp (pair (take iden) iden)
      (case (comp (pair (drop (take iden)) (drop (drop iden))) l) r)
    ≈ comp (pair (take iden) iden)
      (case (comp (pair (injl unit) (drop (drop iden))) l) r) := by
  intro env ⟨ab, c⟩
  cases ab <;> rfl

/-- Inside the right arm of a 1-bit `case`, a duplicated copy of the scrutinee bit may be replaced by `injr unit`. -/
theorem case_refine_bit_r {C D : Ty}
    (l : Term (Ty.prod Ty.unit (Ty.prod (Ty.sum Ty.unit Ty.unit) C)) D)
    (r : Term (Ty.prod (Ty.sum Ty.unit Ty.unit) C) D) :
    comp (pair (take iden) iden)
      (case l (comp (pair (drop (take iden)) (drop (drop iden))) r))
    ≈ comp (pair (take iden) iden)
      (case l (comp (pair (injr unit) (drop (drop iden))) r)) := by
  intro env ⟨ab, c⟩
  cases ab <;> rfl

/-- Constructive `u2 = Bit * Bit` exhaustion principle underlying `for_while` 4th-arm elimination. -/
theorem for_while_u2_exhaust (b1 b0 : Unit ⊕ Unit)
    (h00 : ¬ (b1 = Sum.inl () ∧ b0 = Sum.inl ()))
    (h01 : ¬ (b1 = Sum.inl () ∧ b0 = Sum.inr ()))
    (h10 : ¬ (b1 = Sum.inr () ∧ b0 = Sum.inl ())) :
    b1 = Sum.inr () ∧ b0 = Sum.inr () := by
  cases b1 with
  | inl u1 =>
    cases u1
    cases b0 with
    | inl u0 => cases u0; exact False.elim (h00 ⟨rfl, rfl⟩)
    | inr u0 => cases u0; exact False.elim (h01 ⟨rfl, rfl⟩)
  | inr u1 =>
    cases u1
    cases b0 with
    | inl u0 => cases u0; exact False.elim (h10 ⟨rfl, rfl⟩)
    | inr u0 => cases u0; exact ⟨rfl, rfl⟩

/-! ## 8. Unconditional `comp`/`pair`/`iden`/`const` Fusion -/

/-- Unconditional fusion of `comp f (pair iden (comp unit g))` into `pair f (comp unit g)`.
    Holds even when `f` or `g` may fail, because `comp unit g` ignores its input. -/
theorem comp_pair_iden_comp_unit {A B D : Ty}
    (f : Term A B) (g : Term Ty.unit D) :
    comp f (pair iden (comp unit g)) ≈ pair f (comp unit g) := by
  intro env a
  simp only [eval]

/-- Unconditional fusion of `comp f (pair (comp unit g) iden)` into `pair (comp unit g) f`.
    Holds even when `f` or `g` may fail, because `comp unit g` ignores its input. -/
theorem comp_pair_comp_unit_iden {A B D : Ty}
    (f : Term A B) (g : Term Ty.unit D) :
    comp f (pair (comp unit g) iden) ≈ pair (comp unit g) f := by
  intro env a
  simp only [eval]
  cases eval env f a <;> cases eval env g () <;> rfl

/-- Reassociated fusion `comp f (comp (pair iden (comp unit g)) h) ≈ comp (pair f (comp unit g)) h`. -/
theorem comp_comp_pair_iden_comp_unit {A B D C : Ty}
    (f : Term A B) (g : Term Ty.unit D) (h : Term (Ty.prod B D) C) :
    comp f (comp (pair iden (comp unit g)) h) ≈ comp (pair f (comp unit g)) h := by
  intro env a
  simp only [eval]
  cases eval env f a <;> cases eval env g () <;> rfl

/-- Reassociated fusion `comp f (comp (pair (comp unit g) iden) h) ≈ comp (pair (comp unit g) f) h`. -/
theorem comp_comp_pair_comp_unit_iden {A B D C : Ty}
    (f : Term A B) (g : Term Ty.unit D) (h : Term (Ty.prod D B) C) :
    comp f (comp (pair (comp unit g) iden) h) ≈ comp (pair (comp unit g) f) h := by
  intro env a
  have h1 := comp_pair_comp_unit_iden f g env a
  have h2 := comp_assoc f (pair (comp unit g) iden) h env a
  calc eval env (comp f (comp (pair (comp unit g) iden) h)) a
      = eval env (comp (comp f (pair (comp unit g) iden)) h) a := h2.symm
    _ = eval env (comp (pair (comp unit g) f) h) a := by
        simp only [eval] at h1 ⊢
        rw [h1]

/-- Constant-left pair splitting past a pure producer `f`. -/
theorem comp_pair_const_l_pure {A B C D : Ty}
    (f : Term A B) (c : Term Ty.unit C) (r : Term B D)
    (hf : mayFail f = false) :
    comp f (pair (comp unit c) r) ≈ pair (comp unit c) (comp f r) := by
  intro env a
  obtain ⟨b, hb⟩ := eval_total_of_not_mayFail f env hf a
  simp [eval, hb]

/-- Constant-right pair splitting past a pure producer `f`. -/
theorem comp_pair_const_r_pure {A B C D : Ty}
    (f : Term A B) (l : Term B C) (c : Term Ty.unit D)
    (hf : mayFail f = false) :
    comp f (pair l (comp unit c)) ≈ pair (comp f l) (comp unit c) := by
  intro env a
  obtain ⟨b, hb⟩ := eval_total_of_not_mayFail f env hf a
  simp [eval, hb]

/-- Zero-slot `mayFail` passthrough decoupling: when every succeeding run of `f1`
    agrees with `sel`, `comp f1 f2` decouples into a 0-bit `Unit` guard paired with
    `comp sel f2`, eliminating wide passthrough frames. -/
theorem passthrough_unit_guard_sound {A B C : Ty}
    (f1 : Term A B) (sel : Term A B) (f2 : Term B C)
    (hpass : ∀ env a b, eval env f1 a = some b → eval env sel a = some b) :
    comp (pair (comp f1 unit) (comp sel f2)) (drop iden) ≈ comp f1 f2 := by
  intro env a
  simp only [eval]
  cases hf : eval env f1 a with
  | none => rfl
  | some b =>
    have hs := hpass env a b hf
    simp [hs]
    cases eval env f2 b <;> rfl

/-- `Unit`-target specialization of `passthrough_unit_guard_sound` (0-bit `Comp` frame). -/
theorem passthrough_unit_guard_unit_sound {A B : Ty}
    (f1 : Term A B) (sel : Term A B) (f2 : Term B Ty.unit)
    (hpass : ∀ env a b, eval env f1 a = some b → eval env sel a = some b) :
    comp (pair (comp f1 unit) (comp sel f2)) unit ≈ comp f1 f2 := by
  intro env a
  simp only [eval]
  cases hf : eval env f1 a with
  | none => rfl
  | some b =>
    have hs := hpass env a b hf
    simp [hs]
    cases eval env f2 b <;> rfl

/-- Flattening a left nested `Unit`-guard pair inside `comp (pair _ _) unit`. -/
theorem comp_pair_comp_unit_l_unit {A U1 U2 : Ty} (p1 : Term A U1) (e2 : Term A U2) :
    comp (pair (comp p1 unit) e2) unit ≈
      comp (pair p1 e2) unit := by
  intro env a
  simp [eval]
  cases eval env p1 a <;> cases eval env e2 a <;> rfl

/-- Flattening a right nested `Unit`-guard pair inside `comp (pair _ _) unit`. -/
theorem comp_pair_comp_unit_r_unit {A U1 U2 : Ty} (e1 : Term A U1) (p2 : Term A U2) :
    comp (pair e1 (comp p2 unit)) unit ≈
      comp (pair e1 p2) unit := by
  intro env a
  simp [eval]
  cases eval env e1 a <;> cases eval env p2 a <;> rfl

/-- Stripping a nested `comp p1 unit` left guard inside `comp (pair _ rest) (drop iden)`. -/
theorem comp_pair_comp_unit_l_drop {A U1 C : Ty} (p1 : Term A U1) (rest : Term A C) :
    comp (pair (comp p1 unit) rest) (drop iden) ≈
      comp (pair p1 rest) (drop iden) := by
  intro env a
  simp [eval]
  cases eval env p1 a <;> cases eval env rest a <;> rfl

/-! ### Cursor Hoisting Across Constants & Cross-`Case` / `let` Frame Rebalancing -/

/-- Hoist `take` across a right `unit` sibling. -/
theorem pair_take_unit_hoist {A B C : Ty} (f : Term A C) :
    pair (take (B := B) f) unit ≈ take (pair f unit) := by
  intro env ⟨a, _b⟩
  simp [eval]

/-- Hoist `take` across a left `unit` sibling. -/
theorem pair_unit_take_hoist {A B C : Ty} (g : Term A C) :
    pair unit (take (B := B) g) ≈ take (pair unit g) := by
  intro env ⟨a, _b⟩
  simp [eval]

/-- Hoist `take` across a right `comp unit k` constant sibling. -/
theorem pair_take_comp_unit_hoist {A B C D : Ty} (f : Term A C) (k : Term Ty.unit D) :
    pair (take (B := B) f) (comp unit k) ≈ take (pair f (comp unit k)) := by
  intro env ⟨a, _b⟩
  simp [eval]

/-- Hoist `take` across a left `comp unit k` constant sibling. -/
theorem pair_comp_unit_take_hoist {A B C D : Ty} (k : Term Ty.unit D) (g : Term A C) :
    pair (comp unit k) (take (B := B) g) ≈ take (pair (comp unit k) g) := by
  intro env ⟨a, _b⟩
  simp [eval]

/-- Hoist `drop` across a right `unit` sibling. -/
theorem pair_drop_unit_hoist {A B C : Ty} (f : Term B C) :
    pair (drop (A := A) f) unit ≈ drop (pair f unit) := by
  intro env ⟨_a, b⟩
  simp [eval]

/-- Hoist `drop` across a left `unit` sibling. -/
theorem pair_unit_drop_hoist {A B C : Ty} (g : Term B C) :
    pair unit (drop (A := A) g) ≈ drop (pair unit g) := by
  intro env ⟨_a, b⟩
  simp [eval]

/-- Hoist `drop` across a right `comp unit k` constant sibling. -/
theorem pair_drop_comp_unit_hoist {A B C D : Ty} (f : Term B C) (k : Term Ty.unit D) :
    pair (drop (A := A) f) (comp unit k) ≈ drop (pair f (comp unit k)) := by
  intro env ⟨_a, b⟩
  simp [eval]

/-- Hoist `drop` across a left `comp unit k` constant sibling. -/
theorem pair_comp_unit_drop_hoist {A B C D : Ty} (k : Term Ty.unit D) (g : Term B C) :
    pair (comp unit k) (drop (A := A) g) ≈ drop (pair (comp unit k) g) := by
  intro env ⟨_a, b⟩
  simp [eval]

/-- Context-preserving frame rebalancing across a `let`-binding (`comp (pair v iden) body`). -/
theorem frame_rebalance_let_sound {F1 F2 V C : Ty}
    (e : Term F1 F2) (v1 : Term F1 V) (v2 : Term F2 V)
    (body1 : Term (Ty.prod V F1) C) (body2 : Term (Ty.prod V F2) C)
    (he : mayFail e = false)
    (hv : v1 ≈ comp e v2)
    (hb : ∀ env f1 f2 v, eval env e f1 = some f2 →
      eval env body1 (v, f1) = eval env body2 (v, f2)) :
    comp (pair v1 iden) body1 ≈ comp e (comp (pair v2 iden) body2) := by
  intro env f1
  obtain ⟨f2, hf2⟩ := eval_total_of_not_mayFail e env he f1
  have hv_eq := hv env f1
  simp only [eval, hf2] at hv_eq ⊢
  rw [hv_eq]
  cases eval env v2 f2 with
  | none => rfl
  | some v => exact hb env f1 f2 v hf2

/-- Context-preserving frame rebalancing across a `Case` (`comp (pair cond iden) (case cl cr)`). -/
theorem frame_rebalance_case_sound {F1 F2 A B C : Ty}
    (e : Term F1 F2) (cond1 : Term F1 (Ty.sum A B)) (cond2 : Term F2 (Ty.sum A B))
    (cl1 : Term (Ty.prod A F1) C) (cl2 : Term (Ty.prod A F2) C)
    (cr1 : Term (Ty.prod B F1) C) (cr2 : Term (Ty.prod B F2) C)
    (he : mayFail e = false)
    (hc : cond1 ≈ comp e cond2)
    (hl : ∀ env f1 f2 a, eval env e f1 = some f2 →
      eval env cl1 (a, f1) = eval env cl2 (a, f2))
    (hr : ∀ env f1 f2 b, eval env e f1 = some f2 →
      eval env cr1 (b, f1) = eval env cr2 (b, f2)) :
    comp (pair cond1 iden) (case cl1 cr1) ≈ comp e (comp (pair cond2 iden) (case cl2 cr2)) := by
  apply frame_rebalance_let_sound e cond1 cond2 (case cl1 cr1) (case cl2 cr2) he hc
  intro env f1 f2 v hfe
  cases v with
  | inl a => exact hl env f1 f2 a hfe
  | inr b => exact hr env f1 f2 b hfe

/-! ### Reverse Distributivity, Guard-Tree Algebra & Outlining Soundness -/

/-- Reverse `comp` distribution over `case` (reduces duplicated tail `k`). -/
theorem case_comp_hoist {A B C D E : Ty}
    (l : Term (Ty.prod A C) D) (r : Term (Ty.prod B C) D) (k : Term D E) :
    case (comp l k) (comp r k) ≈ comp (case l r) k :=
  fun env x => (comp_case_distrib l r k env x).symm

/-- Reverse `comp` distribution over `pair` for pure producer `f`. -/
theorem pair_comp_factor_pure {A B C D : Ty}
    (f : Term A B) (g : Term B C) (h : Term B D)
    (hf : mayFail f = false) :
    pair (comp f g) (comp f h) ≈ comp f (pair g h) :=
  fun env x => (comp_pair_distrib_pure f g h hf env x).symm

/-- Associativity of zero-bit (`unit`-discarded) guard conjunctions. -/
theorem pair_unit_assoc_unit {A B C D : Ty}
    (a : Term A B) (b : Term A C) (c : Term A D) :
    comp (pair (pair a b) c) unit ≈ comp (pair a (pair b c)) unit := by
  intro env x
  simp only [eval]
  cases eval env a x <;> cases eval env b x <;> cases eval env c x <;> rfl

/-- Commutativity of zero-bit (`unit`-discarded) guard conjunctions. -/
theorem pair_unit_comm_unit {A B C : Ty}
    (a : Term A B) (b : Term A C) :
    comp (pair a b) unit ≈ comp (pair b a) unit := by
  intro env x
  simp only [eval]
  cases eval env a x <;> cases eval env b x <;> rfl

/-- Congruence rule for outlining a shared `body` across both sides of a `pair`. -/
theorem outline_pair_sound {A B1 B2 C D : Ty}
    (l : Term A C) (r : Term A D)
    (p1 : Term A B1) (p2 : Term A B2)
    (body1 : Term B1 C) (body2 : Term B2 D)
    (hl : l ≈ comp p1 body1) (hr : r ≈ comp p2 body2) :
    pair l r ≈ pair (comp p1 body1) (comp p2 body2) := by
  intro env a
  change (match eval env l a with
          | none => none
          | some b => match eval env r a with | none => none | some c => some (b, c)) =
         (match eval env (comp p1 body1) a with
          | none => none
          | some b => match eval env (comp p2 body2) a with | none => none | some c => some (b, c))
  rw [hl env a, hr env a]

/-- Congruence rule for outlining a shared `body` on the left of a `comp`. -/
theorem outline_comp_sound {A B C D : Ty}
    (l : Term A C) (p1 : Term A B) (body : Term B C) (k : Term C D)
    (hl : l ≈ comp p1 body) :
    comp l k ≈ comp (comp p1 body) k := by
  intro env a
  change (match eval env l a with | none => none | some b => eval env k b) =
         (match eval env (comp p1 body) a with | none => none | some b => eval env k b)
  rw [hl env a]

/-! ### `assertl`/`assertr` Composition Hoisting & Context Decoupling -/

/-- Hoist post-composition `k` out of `assertl`. -/
theorem assertl_comp_hoist {A B C D E : Ty}
    (l : Term (Ty.prod A C) D) (k : Term D E) :
    assertl (B := B) (comp l k) ≈ comp (assertl (B := B) l) k := by
  intro env ⟨ab, c⟩
  cases ab <;> rfl

/-- Hoist post-composition `k` out of `assertr`. -/
theorem assertr_comp_hoist {A B C D E : Ty}
    (r : Term (Ty.prod B C) D) (k : Term D E) :
    assertr (A := A) (comp r k) ≈ comp (assertr (A := A) r) k := by
  intro env ⟨ab, c⟩
  cases ab <;> rfl

/-- Decouple an untouched context `ctx` out of `assertr` when the body only swaps `(opt, ctx)`. -/
theorem comp_pair_assertr_swap_ctx {X A B C : Ty}
    (opt : Term X (Ty.sum A B)) (ctx : Term X C) :
    comp (pair opt ctx) (assertr (pair (drop iden) (take iden)))
    ≈ pair ctx (comp (pair opt unit) (assertr (take iden))) := by
  intro env x
  cases hopt : eval env opt x <;> cases hctx : eval env ctx x
  case none.none => simp [eval, hopt, hctx]
  case none.some c => simp [eval, hopt, hctx]
  case some.none ab => cases ab <;> simp [eval, hopt, hctx]
  case some.some ab c => cases ab <;> simp [eval, hopt, hctx]

/-- Decouple an untouched context `ctx` out of `assertl` when the body only swaps `(opt, ctx)`. -/
theorem comp_pair_assertl_swap_ctx {X A B C : Ty}
    (opt : Term X (Ty.sum A B)) (ctx : Term X C) :
    comp (pair opt ctx) (assertl (pair (drop iden) (take iden)))
    ≈ pair ctx (comp (pair opt unit) (assertl (take iden))) := by
  intro env x
  cases hopt : eval env opt x <;> cases hctx : eval env ctx x
  case none.none => simp [eval, hopt, hctx]
  case none.some c => simp [eval, hopt, hctx]
  case some.none ab => cases ab <;> simp [eval, hopt, hctx]
  case some.some ab c => cases ab <;> simp [eval, hopt, hctx]

end Rules
end SimplicityOpt
