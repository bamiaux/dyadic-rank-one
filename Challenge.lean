module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# Exact dyadic rank-one factorization

This file is the statement surface for the exact decision contract and the
deterministic dense query lower bound. The proof development is checked
separately by Comparator.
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

/-- A form is formally rank one exactly when it is a formal product of two
coefficient vectors. -/
def IsFormalRankOne (Q : FormalQuadraticForm n w) : Prop :=
  ∃ u v, formalProduct u v = Q

/-- A factor witness or an exact negative decision. -/
inductive RankOneResult (n w : ℕ) where
  | found (left right : CoeffVector n w)
  | notFactorizable
  deriving DecidableEq

namespace RankOneResult

/-- The exact meaning of a positive or negative decision. -/
def IsCorrectFor (result : RankOneResult n w)
    (Q : FormalQuadraticForm n w) : Prop :=
  match result with
  | .found left right => formalProduct left right = Q
  | .notFactorizable => ¬ IsFormalRankOne Q

end RankOneResult

/-- The canonical first basis vector used by the zero-input contract. -/
def firstBasisVector (n w : ℕ) : CoeffVector n w :=
  fun i => if i.val = 0 then 1 else 0

/-- Exact found/rejected semantics and the canonical zero-input result for a
factorization solver. This predicate does not assert that a solver exists. -/
def RankOneDecisionSpec
    (run : ∀ {n w : ℕ}, 1 ≤ n → 1 ≤ w →
      FormalQuadraticForm n w → RankOneResult n w) : Prop :=
  ∀ {n w} (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w),
    (run hn hw Q).IsCorrectFor Q ∧
      (Q = 0 → run hn hw Q = .found (firstBasisVector n w) 0)

/-- A supplied constructor for the exact decision contract. -/
def constructiveRankOneDecision {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) : RankOneResult n w := by
  sorry

/-- The supplied constructor is correct on every positive-dimensional input,
including the specified canonical output on zero. -/
theorem constructiveRankOneDecision_spec :
    RankOneDecisionSpec constructiveRankOneDecision := by
  sorry

namespace RootFreeSpec

/-- The residue ring with coefficients reduced modulo `2^w`. -/
abbrev R (w : ℕ) := DyadicRing w

/-- The 2-adic valuation of a residue, with zero assigned the width bound. -/
def valuation {w : ℕ} (x : R w) : ℕ :=
  if x = 0 then w else x.val.factorization 2

/-- The minimum of a finite family of natural numbers, capped by `bound`. -/
def boundedMin (bound : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) : ℕ := Finset.univ.fold min bound f

/-- The least coefficient valuation of a form, capped by its ring width. -/
def content {n w : ℕ} (Q : FormalQuadraticForm n w) : ℕ :=
  min w (boundedMin w fun ij : Fin n × Fin n => valuation (Q s(ij.1, ij.2)))

/-- Divide the canonical representative by `2^e` and reduce at width `w - e`. -/
def exactQuotient {w e : ℕ} (x : R w) : R (w - e) :=
  ((x.val / 2 ^ e : ℕ) : R (w - e))

/-- Apply the exact coefficient quotient to every entry of a form. -/
def active {n w : ℕ} (Q : FormalQuadraticForm n w) (e : ℕ) (_he : e ≤ w) :
    FormalQuadraticForm n (w - e) := fun p => exactQuotient (Q p)

/-- Fold one row from column `j` through the final column, in increasing order. -/
def rowLoop {n : ℕ} {α : Type} (f : α → Fin n → Fin n → α) (i : Fin n) :
    (remaining j : ℕ) → j + remaining = n → α → α
  | 0, _, _, acc => acc
  | remaining + 1, j, h, acc =>
      let hj : j < n := by
        rw [← h]
        exact Nat.lt_add_of_pos_right (Nat.succ_pos remaining)
      let h' : (j + 1) + remaining = n := by
        calc
          (j + 1) + remaining = j + (1 + remaining) := Nat.add_assoc _ _ _
          _ = j + (remaining + 1) := by rw [Nat.add_comm 1 remaining]
          _ = n := h
      rowLoop f i remaining (j + 1) h' (f acc i ⟨j, hj⟩)

/-- Fold rows from `i` to the final row, visiting only upper-triangular entries. -/
def rowsLoop {n : ℕ} {α : Type} (f : α → Fin n → Fin n → α) :
    (remaining i : ℕ) → i + remaining = n → α → α
  | 0, _, _, acc => acc
  | remaining + 1, i, h, acc =>
      let hi : i < n := by
        rw [← h]
        exact Nat.lt_add_of_pos_right (Nat.succ_pos remaining)
      let h' : (i + 1) + remaining = n := by
        calc
          (i + 1) + remaining = i + (1 + remaining) := Nat.add_assoc _ _ _
          _ = i + (remaining + 1) := by rw [Nat.add_comm 1 remaining]
          _ = n := h
      let rowAcc := rowLoop f ⟨i, hi⟩ (n - i) i
        (Nat.add_sub_of_le (Nat.le_of_lt hi)) acc
      rowsLoop f remaining (i + 1) h' rowAcc

/-- Fold the upper triangle in row-major order, including its diagonal. -/
def triangleFold {n : ℕ} {α : Type} (f : α → Fin n → Fin n → α) (init : α) : α :=
  rowsLoop f n 0 (Nat.zero_add n) init

/-- Preserve a found pair, or record the first upper-triangular pair passing `p`. -/
def triangleFindStep {n : ℕ} (p : Fin n → Fin n → Bool)
    (acc : Option (Fin n × Fin n)) (i j : Fin n) : Option (Fin n × Fin n) :=
  match acc with
  | some ij => some ij
  | none => if decide (i.val ≤ j.val) && p i j then some (i, j) else none

/-- Return the first row-major upper-triangular pair satisfying `p`, if any. -/
def triangleFind? {n : ℕ} (p : Fin n → Fin n → Bool) : Option (Fin n × Fin n) :=
  triangleFold (triangleFindStep p) none

/-- Return the first diagonal index satisfying `p`, if any. -/
def triangleFindDiagonal? {n : ℕ} (p : Fin n → Bool) : Option (Fin n) :=
  (triangleFind? (fun i j => decide (i = j) && p i)).map Prod.fst

/-- The polar coefficient: double a diagonal entry and retain a mixed entry. -/
def doubledEntry {n m : ℕ} (P : FormalQuadraticForm n m) (i j : Fin n) : R m :=
  if i = j then 2 * P s(i, i) else P s(i, j)

/-- The canonical representative divided by two and reduced in the same ring. -/
def half {m : ℕ} (x : R m) : R m := ((x.val / 2 : ℕ) : R m)

/-- Use the pivot diagonal, or the canonical half of its mixed coefficient. -/
def centerCoordinate {n m : ℕ} (P : FormalQuadraticForm n m)
    (pivot k : Fin n) : R m :=
  if k = pivot then P s(pivot, pivot) else half (P s(pivot, k))

/-- The vector obtained by centering the row at `pivot`. -/
def centerVector {n m : ℕ} (P : FormalQuadraticForm n m) (pivot : Fin n) :
    CoeffVector n m := fun k => centerCoordinate P pivot k

/-- The square defect of the centered row at its diagonal pivot. -/
def squareTarget {n m : ℕ} (P : FormalQuadraticForm n m) (pivot : Fin n) :
    FormalQuadraticForm n m :=
  formalProduct (centerVector P pivot) (centerVector P pivot) -
    P s(pivot, pivot) • P

/-- Compare two forms coefficientwise over the ordered upper triangle. -/
def same {n m : ℕ} (P Q : FormalQuadraticForm n m) : Bool :=
  triangleFold (fun ok i j => ok && decide (P s(i, j) = Q s(i, j))) true

/-- Check whether the proposed product `u*v` equals `Q` coefficientwise. -/
def candidateCheck {n m : ℕ} (Q : FormalQuadraticForm n m)
    (u v : CoeffVector n m) : Bool :=
  triangleFold (fun ok i j => ok && decide (formalProduct u v s(i, j) = Q s(i, j))) true

/-- The polar identity associated to an odd mixed coefficient at `(i,j)`. -/
def polarRhs {n m : ℕ} (P : FormalQuadraticForm n m) (i j : Fin n) :
    FormalQuadraticForm n m :=
  let D := doubledEntry P i
  let F := doubledEntry P j
  P s(i, j) • formalProduct D F - P s(i, i) • formalProduct F F -
    P s(j, j) • formalProduct D D

/-- Check the mixed-pivot polar identity, excluding two odd pivot diagonals. -/
def crossTest {n m : ℕ} (P : FormalQuadraticForm n m) (i j : Fin n) : Bool :=
  let a := P s(i, i)
  let b := P s(i, j)
  let c := P s(j, j)
  decide (¬ (a.val % 2 = 1 ∧ c.val % 2 = 1)) &&
    same (polarRhs P i j) ((b ^ 2 - 4 * a * c) • P)

/-- The diagonal at width one, or a canonical half of the polar row otherwise. -/
def squareRow {n m : ℕ} (T : FormalQuadraticForm n m) (j : Fin n) :
    CoeffVector n m := fun k =>
      if m = 1 then T s(k, k) else half (doubledEntry T j k)

/-- Check the scalar square residue and the full coefficientwise square equation. -/
def squarePivot {n m : ℕ} (T : FormalQuadraticForm n m) (j : Fin n) : Bool :=
  let d := T s(j, j)
  let K := squareRow T j
  decide (d.val % 8 = 1) && candidateCheck (d • T) K K

/-- Find the first off-diagonal coefficient of valuation zero. -/
def firstOddCross? {n m : ℕ} (P : FormalQuadraticForm n m) :
    Option (Fin n × Fin n) :=
  triangleFind? (fun i j => decide (i ≠ j ∧ valuation (P s(i, j)) = 0))

/-- Find the first diagonal coefficient of valuation zero. -/
def firstOddDiagonal? {n m : ℕ} (P : FormalQuadraticForm n m) : Option (Fin n) :=
  triangleFindDiagonal? (fun i => decide (valuation (P s(i, i)) = 0))

/-- Accept a primitive square exactly when a diagonal pivot passes `squarePivot`. -/
def primitiveSquare {n m : ℕ} (T : FormalQuadraticForm n m) : Bool :=
  match firstOddDiagonal? T with
  | none => false
  | some j => squarePivot T j

/-- Remove full content and test whether the remaining primitive form is a square. -/
def squareTest {n m : ℕ} (S : FormalQuadraticForm n m) : Bool :=
  let e := content S
  if e = m then true else
    decide (e % 2 = 0) && primitiveSquare (active S e (Nat.min_le_left m _))

/-- Use the first odd mixed pivot, or reduce the all-even-mixed case to a square. -/
def primitiveTest {n m : ℕ} (P : FormalQuadraticForm n m) : Bool :=
  match firstOddCross? P with
  | some (i, j) => crossTest P i j
  | none =>
    match firstOddDiagonal? P with
    | none => false
    | some i => squareTest (squareTarget P i)

/-- Root-free coefficient criterion for formal rank one over `ZMod (2^w)`. -/
def test {n w : ℕ} (Q : FormalQuadraticForm n w) : Bool :=
  let e := content Q
  if e = w then true else primitiveTest (active Q e (Nat.min_le_left w _))

end RootFreeSpec

/-- The transparent coefficient test is equivalent to formal rank-one membership. -/
theorem rootFreeCriterion_iff {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    RootFreeSpec.test Q = true ↔ IsFormalRankOne Q := by
  sorry

/-- The transparent criterion agrees with the exact found/rejected output. -/
theorem rootFreeCriterion_agrees {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    RootFreeSpec.test Q =
      match constructiveRankOneDecision hn hw Q with
      | .found _ _ => true
      | .notFactorizable => false := by
  sorry

/-- A deterministic adaptive decision tree. -/
inductive QueryTree (ι α β : Type) where
  | answer : β → QueryTree ι α β
  | query : ι → (α → QueryTree ι α β) → QueryTree ι α β

namespace QueryTree

/-- Evaluate a decision tree against an oracle. -/
def run : QueryTree ι α β → (ι → α) → β
  | .answer b, _ => b
  | .query i next, oracle => run (next (oracle i)) oracle

/-- The sequence of coordinates queried on one execution path. -/
def queriedCoordinates : QueryTree ι α β → (ι → α) → List ι
  | .answer _, _ => []
  | .query i next, oracle => i :: queriedCoordinates (next (oracle i)) oracle

/-- The number of distinct coordinates queried on one path. -/
def distinctQueryCount [DecidableEq ι]
    (tree : QueryTree ι α β) (oracle : ι → α) : ℕ :=
  (queriedCoordinates tree oracle).dedup.length

/-- The tree decides formal rank one exactly on every dense coefficient input. -/
def CorrectForRankOne
    (tree : QueryTree (CoefficientIndex n) (DyadicRing w) Bool) : Prop :=
  ∀ Q, tree.run Q = true ↔ IsFormalRankOne Q

/-- Worst-case actual reads over the finite oracle domain. -/
noncomputable def worstCaseQueryDepth [Fintype ι] [Fintype α]
    (tree : QueryTree ι α β) : ℕ := by
  classical
  exact Finset.univ.sup fun oracle : ι → α =>
    (tree.queriedCoordinates oracle).length

/-- Agreement on the original queried path preserves the whole path. -/
theorem queriedCoordinates_eq_of_eq_on_queried
    (tree : QueryTree ι α β) (x y : ι → α)
    (h : ∀ i ∈ queriedCoordinates tree x, y i = x i) :
    queriedCoordinates tree y = queriedCoordinates tree x := by
  sorry

end QueryTree

/-- The left factor in the dense lower-bound witness. -/
def qStarLeft (n w : ℕ) : CoeffVector n w :=
  fun i => if i.val = 1 ∨ i.val = 2 then 1 else 0

/-- The right factor in the dense lower-bound witness. -/
def qStarRight (n w : ℕ) : CoeffVector n w :=
  fun i => if i.val = 0 ∨ i.val = 1 ∨ i.val = 2 then 1 else 0

/-- The coefficientwise-sensitive rank-one input, used for `n ≥ 3`. -/
def qStar (n w : ℕ) : FormalQuadraticForm n w :=
  formalProduct (qStarLeft n w) (qStarRight n w)

/-- The witness `qStar` is formally rank one at every positive width. -/
theorem qStar_isFormalRankOne (n w : ℕ) : IsFormalRankOne (qStar n w) := by
  sorry

/-- Every exact deterministic adaptive coefficient-query decision tree for
formal rank one reads all `n(n+1)/2` coefficients on `qStar`, for `n ≥ 3`
and every positive width. -/
theorem rankOneDecisionLowerBound
    (n w : ℕ) (hn : 3 ≤ n) (hw : 1 ≤ w)
    (tree : QueryTree (CoefficientIndex n) (DyadicRing w) Bool)
    (hcorrect : tree.CorrectForRankOne) :
    tree.distinctQueryCount (qStar n w) ≥ n * (n + 1) / 2 := by
  sorry

/-- For `n ≥ 2`, an exact deterministic decision tree has worst-case query
depth `n(n+1)/2`, and a loader attains that depth on every input. -/
theorem rankOneDecisionDepthOptimal (n w : ℕ) (hn : 2 ≤ n) (hw : 1 ≤ w) :
    (∃ tree : QueryTree (CoefficientIndex n) (DyadicRing w) Bool,
      tree.CorrectForRankOne ∧ tree.worstCaseQueryDepth = n * (n + 1) / 2) ∧
    (∀ tree : QueryTree (CoefficientIndex n) (DyadicRing w) Bool,
      tree.CorrectForRankOne → n * (n + 1) / 2 ≤ tree.worstCaseQueryDepth) := by
  sorry

/-- In dimension one, a constant-true tree decides rank one with no reads. -/
theorem rankOneDecisionDepth_one (w : ℕ) (hw : 1 ≤ w) :
    ∃ tree : QueryTree (CoefficientIndex 1) (DyadicRing w) Bool,
      tree.CorrectForRankOne ∧ tree.worstCaseQueryDepth = 0 := by
  sorry

/-- Constructing factors in dimension one takes exactly one oracle read. -/
theorem rankOneConstructiveQueryDepthOptimal (w : ℕ) (hw : 1 ≤ w) :
    (∃ tree : QueryTree (CoefficientIndex 1) (DyadicRing w)
        (CoeffVector 1 w × CoeffVector 1 w),
      (∀ Q, formalProduct ((tree.run Q).1) ((tree.run Q).2) = Q) ∧
        tree.run (fun _ => 0) =
          ((fun _ : Fin 1 => 1), fun _ => (0 : DyadicRing w)) ∧
        tree.worstCaseQueryDepth = 1) ∧
    (∀ tree : QueryTree (CoefficientIndex 1) (DyadicRing w)
        (CoeffVector 1 w × CoeffVector 1 w),
      (∀ Q, formalProduct ((tree.run Q).1) ((tree.run Q).2) = Q) →
        1 ≤ tree.worstCaseQueryDepth) := by
  sorry

namespace CoupledNewtonSpec

abbrev Scalar (w : ℕ) := ZMod (2 ^ w)

def polynomial (A B C t : Scalar w) : Scalar w := A * t ^ 2 + B * t + C

def derivative (A B t : Scalar w) : Scalar w := 2 * A * t + B

def Even (x : Scalar w) : Prop := ∃ q, x = 2 * q

def Odd (x : Scalar w) : Prop := ∃ q, x = 1 + 2 * q

def initialBit (x : Scalar w) : Scalar w :=
  ((ZMod.val x % 2 : ℕ) : Scalar w)

def step (A B C t u : Scalar w) : Scalar w × Scalar w :=
  let t' := t - u * polynomial A B C t
  (t', u * (2 - u * derivative A B t'))

def rounds (A B C : Scalar w) : ℕ → Scalar w × Scalar w → Scalar w × Scalar w
  | 0, state => state
  | n + 1, state => rounds A B C n (step A B C state.1 state.2)

end CoupledNewtonSpec

/-- The mathematical contract for the coupled Newton iteration, stated
independently of its first-order implementation. -/
theorem coupledNewton_iteration_contract (w : ℕ) (hwidth : 1 ≤ w)
    (A B C : CoupledNewtonSpec.Scalar w)
    (hB : CoupledNewtonSpec.Odd B)
    (hcompatible : CoupledNewtonSpec.Even
      (CoupledNewtonSpec.polynomial A B C
        (CoupledNewtonSpec.initialBit C))) :
    let result := CoupledNewtonSpec.rounds A B C (Nat.clog 2 w)
      (CoupledNewtonSpec.initialBit C, 1)
    CoupledNewtonSpec.polynomial A B C result.1 = 0 ∧
      1 - result.2 * CoupledNewtonSpec.derivative A B result.1 = 0 := by
  sorry

end Dyadic.RankOne
