import SimplicityOpt.Ty

/-!
# SimplicityOpt.Core — The 9 Core Simplicity Combinators + Partial Failure Semantics

Direct zero-Mathlib mirror of `BlockstreamResearch/simplicity/Coq/Simplicity/Core.v`
lifted into the `Option` failure monad (`none` = abort/assertion failure, `some v` = value).
Opaque primitives (`jet`, `witness`, `word`) are indexed by `(k : Nat, mf : Bool)` where
`mf = false` means verified total (guaranteed `some v`) and `mf = true` means may fail.
-/


namespace SimplicityOpt

/-- Sound interpretation of opaque primitives: every `mf = false` primitive is total. -/
structure PrimEnv where
  evalPrim : ∀ {A B : Ty}, Nat → Bool → Val A → Option (Val B)
  sound    : ∀ {A B : Ty} (k : Nat) (a : Val A), ∃ b : Val B, evalPrim k false a = some b

/-- Dependent-typed Simplicity combinator AST.
    `prim k true` = primitive that may fail (e.g. `verify`, `bip_0340_verify`, `check_lock_*`).
    `prim k false` = verified total primitive (e.g. `sha_256_block`, `add_32`, `word`, `witness`). -/
inductive Term : Ty → Ty → Type where
  | iden    : ∀ {A}, Term A A
  | comp    : ∀ {A B C}, Term A B → Term B C → Term A C
  | unit    : ∀ {A}, Term A Ty.unit
  | injl    : ∀ {A B C}, Term A B → Term A (Ty.sum B C)
  | injr    : ∀ {A B C}, Term A C → Term A (Ty.sum B C)
  | case    : ∀ {A B C D}, Term (Ty.prod A C) D → Term (Ty.prod B C) D → Term (Ty.prod (Ty.sum A B) C) D
  | pair    : ∀ {A B C}, Term A B → Term A C → Term A (Ty.prod B C)
  | take    : ∀ {A B C}, Term A C → Term (Ty.prod A B) C
  | drop    : ∀ {A B C}, Term B C → Term (Ty.prod A B) C
  | fail    : ∀ {A B}, Term A B
  | assertl : ∀ {A B C D}, Term (Ty.prod A C) D → Term (Ty.prod (Ty.sum A B) C) D
  | assertr : ∀ {A B C D}, Term (Ty.prod B C) D → Term (Ty.prod (Ty.sum A B) C) D
  | prim    : ∀ {A B}, Nat → Bool → Term A B

namespace Term

/-- Exact partial denotational semantics of Simplicity combinators. -/
def eval (env : PrimEnv) : ∀ {A B : Ty}, Term A B → Val A → Option (Val B)
  | _, _, iden,      a      => some a
  | _, _, comp s t,  a      => match eval env s a with
                               | none   => none
                               | some b => eval env t b
  | _, _, unit,      _      => some ()
  | _, _, injl t,    a      => match eval env t a with
                               | none   => none
                               | some b => some (Sum.inl b)
  | _, _, injr t,    a      => match eval env t a with
                               | none   => none
                               | some c => some (Sum.inr c)
  | _, _, case s t,  (ab,c) => match ab with
                               | Sum.inl a => eval env s (a, c)
                               | Sum.inr b => eval env t (b, c)
  | _, _, pair s t,  a      => match eval env s a with
                               | none   => none
                               | some b => match eval env t a with
                                           | none   => none
                                           | some c => some (b, c)
  | _, _, take t,    (a, _) => eval env t a
  | _, _, drop t,    (_, b) => eval env t b
  | _, _, fail,      _      => none
  | _, _, assertl s, (ab,c) => match ab with
                               | Sum.inl a => eval env s (a, c)
                               | Sum.inr _ => none
  | _, _, assertr t, (ab,c) => match ab with
                               | Sum.inl _ => none
                               | Sum.inr b => eval env t (b, c)
  | _, _, prim k mf, a      => env.evalPrim k mf a

/-- Unconditional semantic equivalence across ALL sound primitive environments and inputs. -/
def Equiv {A B : Ty} (t1 t2 : Term A B) : Prop :=
  ∀ (env : PrimEnv) (a : Val A), eval env t1 a = eval env t2 a

theorem Equiv.refl {A B : Ty} (t : Term A B) : Equiv t t :=
  fun _ _ => rfl

theorem Equiv.symm {A B : Ty} {t1 t2 : Term A B} (h : Equiv t1 t2) : Equiv t2 t1 :=
  fun env a => (h env a).symm

theorem Equiv.trans {A B : Ty} {t1 t2 t3 : Term A B} (h1 : Equiv t1 t2) (h2 : Equiv t2 t3) :
    Equiv t1 t3 :=
  fun env a => (h1 env a).trans (h2 env a)

end Term

infixr:50 " ≈ " => Term.Equiv

end SimplicityOpt
