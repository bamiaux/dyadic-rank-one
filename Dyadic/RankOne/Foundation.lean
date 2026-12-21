module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rank-One algebraic foundations

The definitions in this module describe coefficient vectors, formal forms,
and their unordered-pair product. They do not depend on a solver.
-/

namespace Dyadic.RankOne

/-- The finite dyadic coefficient ring `ℤ/(2^w)`. -/
abbrev DyadicRing (w : ℕ) := ZMod (2 ^ w)

/-- A coefficient vector of length `n` over `DyadicRing w`. -/
abbrev CoeffVector (n w : ℕ) := Fin n → DyadicRing w

/-- A formal quadratic form has one coefficient per unordered pair,
including repeated pairs. -/
abbrev FormalQuadraticForm (n w : ℕ) := Sym2 (Fin n) → DyadicRing w

/-- The unordered-pair index for dense coefficients of a form. -/
abbrev CoefficientIndex (n : ℕ) := Sym2 (Fin n)

/-- The formal product has diagonal coefficient `uᵢvᵢ` and crossed
coefficient `uᵢvⱼ + uⱼvᵢ`. -/
def formalProduct (u v : CoeffVector n w) : FormalQuadraticForm n w :=
  Sym2.lift ⟨
    fun i j => if i = j then u i * v i else u i * v j + u j * v i,
    by
      intro i j
      by_cases hij : i = j
      · subst j
        simp
      · simp only [hij, Ne.symm hij, ite_false]
        exact _root_.add_comm (u i * v j) (u j * v i)
  ⟩

@[simp]
theorem formalProduct_apply (u v : CoeffVector n w) (i j : Fin n) :
    formalProduct u v s(i, j) =
      if i = j then u i * v i else u i * v j + u j * v i := rfl

/-- The formal product is symmetric in its two factors. -/
theorem formalProduct_comm (u v : CoeffVector n w) :
    formalProduct u v = formalProduct v u := by
  funext p
  induction p using Sym2.ind with
  | _ i j =>
      by_cases hij : i = j
      · subst j
        simp only [formalProduct_apply]
        exact _root_.mul_comm _ _
      · simp [formalProduct_apply, hij]
        calc
          u i * v j + u j * v i = v j * u i + v i * u j := by
            rw [_root_.mul_comm (u i) (v j), _root_.mul_comm (u j) (v i)]
          _ = v i * u j + v j * u i := _root_.add_comm _ _

/-- A zero left factor gives the zero form. -/
@[simp]
theorem formalProduct_zero_left (v : CoeffVector n w) :
    formalProduct 0 v = 0 := by
  funext p
  induction p using Sym2.ind with
  | _ i j => by_cases hij : i = j <;> simp [formalProduct_apply, hij]

/-- A zero right factor gives the zero form. -/
@[simp]
theorem formalProduct_zero_right (u : CoeffVector n w) :
    formalProduct u 0 = 0 := by
  rw [formalProduct_comm]
  exact formalProduct_zero_left u

/-- The formal product is additive in its left factor. -/
theorem formalProduct_add_left (u₁ u₂ v : CoeffVector n w) :
    formalProduct (u₁ + u₂) v =
      formalProduct u₁ v + formalProduct u₂ v := by
  funext p
  induction p using Sym2.ind with
  | _ i j => by_cases hij : i = j <;> simp [formalProduct_apply, hij] <;> ring

/-- The formal product is additive in its right factor. -/
theorem formalProduct_add_right (u v₁ v₂ : CoeffVector n w) :
    formalProduct u (v₁ + v₂) =
      formalProduct u v₁ + formalProduct u v₂ := by
  rw [formalProduct_comm, formalProduct_add_left,
    formalProduct_comm v₁ u, formalProduct_comm v₂ u]

/-- Scalar multiplication in the left factor scales the formal product. -/
theorem formalProduct_smul_left (a : DyadicRing w) (u v : CoeffVector n w) :
    formalProduct (a • u) v = a • formalProduct u v := by
  funext p
  induction p using Sym2.ind with
  | _ i j =>
      by_cases hij : i = j
      · subst j
        simp [formalProduct_apply]
        ring
      · simp [formalProduct_apply, hij]
        ring

/-- Scalar multiplication in the right factor scales the formal product. -/
theorem formalProduct_smul_right (a : DyadicRing w) (u v : CoeffVector n w) :
    formalProduct u (a • v) = a • formalProduct u v := by
  rw [formalProduct_comm, formalProduct_smul_left, formalProduct_comm]

/-- A form is rank one exactly when it is a formal product of two vectors. -/
def IsFormalRankOne (Q : FormalQuadraticForm n w) : Prop :=
  ∃ u v, formalProduct u v = Q

end Dyadic.RankOne
