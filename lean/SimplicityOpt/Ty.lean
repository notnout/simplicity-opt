/-!
# SimplicityOpt.Ty — Simplicity Types and Value Semantics

Direct zero-Mathlib Lean 4 mirror of `BlockstreamResearch/simplicity/Coq/Simplicity/Ty.v`.
Every Simplicity type is built from `unit`, `sum`, and `prod`.
-/

namespace SimplicityOpt

/-- Core Simplicity types. -/
inductive Ty : Type where
  | unit : Ty
  | sum  : Ty → Ty → Ty
  | prod : Ty → Ty → Ty
  deriving DecidableEq, Repr

namespace Ty

/-- Bit width of a finalized Simplicity type (matches `rust-simplicity` `Final::bit_width`). -/
def bitWidth : Ty → Nat
  | unit     => 0
  | sum a b  => 1 + max a.bitWidth b.bitWidth
  | prod a b => a.bitWidth + b.bitWidth

/-- Denotation of a Simplicity type as a Lean type. -/
def Val : Ty → Type
  | unit     => Unit
  | sum a b  => Sum (Val a) (Val b)
  | prod a b => Prod (Val a) (Val b)

@[simp] theorem bitWidth_unit : bitWidth unit = 0 := rfl
@[simp] theorem bitWidth_sum (a b : Ty) : bitWidth (sum a b) = 1 + max a.bitWidth b.bitWidth := rfl
@[simp] theorem bitWidth_prod (a b : Ty) : bitWidth (prod a b) = a.bitWidth + b.bitWidth := rfl

end Ty

export Ty (Val)

end SimplicityOpt
