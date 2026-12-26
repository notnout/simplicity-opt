import SimplicityOpt.Core

/-!
# SimplicityOpt.Effects — Static `mayFail` Effect Analysis & Totality Theorem

Proves that any combinator term with `mayFail t = false` terminates with `some v`
on every input in EVERY sound `PrimEnv` (zero extra hypotheses).
-/


namespace SimplicityOpt
namespace Term

/-- Conservative static failure analysis mirroring `crates/simplicity-opt/src/effects.rs`. -/
def mayFail : ∀ {A B : Ty}, Term A B → Bool
  | _, _, iden      => false
  | _, _, unit      => false
  | _, _, comp s t  => mayFail s || mayFail t
  | _, _, injl t    => mayFail t
  | _, _, injr t    => mayFail t
  | _, _, case s t  => mayFail s || mayFail t
  | _, _, pair s t  => mayFail s || mayFail t
  | _, _, take t    => mayFail t
  | _, _, drop t    => mayFail t
  | _, _, fail      => true
  | _, _, assertl _ => true
  | _, _, assertr _ => true
  | _, _, prim _ mf => mf

/-- Any term with `mayFail t = false` always succeeds (`∃ v, eval env t a = some v`). -/
theorem eval_total_of_not_mayFail {A B : Ty} (t : Term A B) (env : PrimEnv)
    (hmf : mayFail t = false) (a : Val A) :
    ∃ b : Val B, eval env t a = some b := by
  induction t with
  | iden => exact ⟨a, rfl⟩
  | unit => exact ⟨(), rfl⟩
  | comp s r ihs ihr =>
    simp only [mayFail, Bool.or_eq_false_iff] at hmf
    obtain ⟨b, hb⟩ := ihs hmf.1 a
    obtain ⟨c, hc⟩ := ihr hmf.2 b
    exact ⟨c, by simp [eval, hb, hc]⟩
  | injl s ih =>
    exact (ih hmf a).elim fun b hb => ⟨Sum.inl b, by simp [eval, hb]⟩
  | injr s ih =>
    exact (ih hmf a).elim fun c hc => ⟨Sum.inr c, by simp [eval, hc]⟩
  | case s r ihs ihr =>
    simp only [mayFail, Bool.or_eq_false_iff] at hmf
    rcases a with ⟨ab, c⟩
    cases ab with
    | inl x => exact ihs hmf.1 (x, c)
    | inr y => exact ihr hmf.2 (y, c)
  | pair s r ihs ihr =>
    simp only [mayFail, Bool.or_eq_false_iff] at hmf
    obtain ⟨b, hb⟩ := ihs hmf.1 a
    obtain ⟨c, hc⟩ := ihr hmf.2 a
    exact ⟨(b, c), by simp [eval, hb, hc]⟩
  | take s ih => exact ih hmf a.1
  | drop s ih => exact ih hmf a.2
  | fail => simp [mayFail] at hmf
  | assertl _ => simp [mayFail] at hmf
  | assertr _ => simp [mayFail] at hmf
  | prim k mf =>
    cases mf with
    | false => exact env.sound k a
    | true  => simp [mayFail] at hmf

end Term
end SimplicityOpt
