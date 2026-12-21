module

public import Dyadic.RankOne.QueryComplexity
public import Dyadic.RankOne.CoupledNewton
public import Dyadic.RankOne.Constructive
public import Dyadic.RankOne.RootFree

@[expose] public section

/-!
# Proved Rank-One results

Comparator checks these declarations against the statement-only declarations
in `Challenge.lean`.
-/

namespace Dyadic.RankOne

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

/-- Evaluate the certified one-candidate factorization procedure and convert
failure into the exact negative result. -/
def constructiveRankOneDecision {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) : RankOneResult n w :=
  match factorRankOne? hn hw Q with
  | none => .notFactorizable
  | some (left, right) => .found left right

namespace RootFreeSpec

abbrev R (w : ℕ) := DyadicRing w

def valuation {w : ℕ} (x : R w) : ℕ :=
  if x = 0 then w else x.val.factorization 2

def boundedMin (bound : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) : ℕ := Finset.univ.fold min bound f

def content {n w : ℕ} (Q : FormalQuadraticForm n w) : ℕ :=
  min w (boundedMin w fun ij : Fin n × Fin n => valuation (Q s(ij.1, ij.2)))

def exactQuotient {w e : ℕ} (x : R w) : R (w - e) :=
  ((x.val / 2 ^ e : ℕ) : R (w - e))

def active {n w : ℕ} (Q : FormalQuadraticForm n w) (e : ℕ) (_he : e ≤ w) :
    FormalQuadraticForm n (w - e) := fun p => exactQuotient (Q p)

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

def triangleFold {n : ℕ} {α : Type} (f : α → Fin n → Fin n → α) (init : α) : α :=
  rowsLoop f n 0 (Nat.zero_add n) init

def triangleFindStep {n : ℕ} (p : Fin n → Fin n → Bool)
    (acc : Option (Fin n × Fin n)) (i j : Fin n) : Option (Fin n × Fin n) :=
  match acc with
  | some ij => some ij
  | none => if decide (i.val ≤ j.val) && p i j then some (i, j) else none

def triangleFind? {n : ℕ} (p : Fin n → Fin n → Bool) : Option (Fin n × Fin n) :=
  triangleFold (triangleFindStep p) none

def triangleFindDiagonal? {n : ℕ} (p : Fin n → Bool) : Option (Fin n) :=
  (triangleFind? (fun i j => decide (i = j) && p i)).map Prod.fst

def doubledEntry {n m : ℕ} (P : FormalQuadraticForm n m) (i j : Fin n) : R m :=
  if i = j then 2 * P s(i, i) else P s(i, j)

def half {m : ℕ} (x : R m) : R m := ((x.val / 2 : ℕ) : R m)

def centerCoordinate {n m : ℕ} (P : FormalQuadraticForm n m)
    (pivot k : Fin n) : R m :=
  if k = pivot then P s(pivot, pivot) else half (P s(pivot, k))

def centerVector {n m : ℕ} (P : FormalQuadraticForm n m) (pivot : Fin n) :
    CoeffVector n m := fun k => centerCoordinate P pivot k

def squareTarget {n m : ℕ} (P : FormalQuadraticForm n m) (pivot : Fin n) :
    FormalQuadraticForm n m :=
  formalProduct (centerVector P pivot) (centerVector P pivot) -
    P s(pivot, pivot) • P

def same {n m : ℕ} (P Q : FormalQuadraticForm n m) : Bool :=
  triangleFold (fun ok i j => ok && decide (P s(i, j) = Q s(i, j))) true

def candidateCheck {n m : ℕ} (Q : FormalQuadraticForm n m)
    (u v : CoeffVector n m) : Bool :=
  triangleFold (fun ok i j => ok && decide (formalProduct u v s(i, j) = Q s(i, j))) true

def polarRhs {n m : ℕ} (P : FormalQuadraticForm n m) (i j : Fin n) :
    FormalQuadraticForm n m :=
  let D := doubledEntry P i
  let F := doubledEntry P j
  P s(i, j) • formalProduct D F - P s(i, i) • formalProduct F F -
    P s(j, j) • formalProduct D D

def crossTest {n m : ℕ} (P : FormalQuadraticForm n m) (i j : Fin n) : Bool :=
  let a := P s(i, i)
  let b := P s(i, j)
  let c := P s(j, j)
  decide (¬ (a.val % 2 = 1 ∧ c.val % 2 = 1)) &&
    same (polarRhs P i j) ((b ^ 2 - 4 * a * c) • P)

def squareRow {n m : ℕ} (T : FormalQuadraticForm n m) (j : Fin n) :
    CoeffVector n m := fun k =>
      if m = 1 then T s(k, k) else half (doubledEntry T j k)

def squarePivot {n m : ℕ} (T : FormalQuadraticForm n m) (j : Fin n) : Bool :=
  let d := T s(j, j)
  let K := squareRow T j
  decide (d.val % 8 = 1) && candidateCheck (d • T) K K

def firstOddCross? {n m : ℕ} (P : FormalQuadraticForm n m) :
    Option (Fin n × Fin n) :=
  triangleFind? (fun i j => decide (i ≠ j ∧ valuation (P s(i, j)) = 0))

def firstOddDiagonal? {n m : ℕ} (P : FormalQuadraticForm n m) : Option (Fin n) :=
  triangleFindDiagonal? (fun i => decide (valuation (P s(i, i)) = 0))

def primitiveSquare {n m : ℕ} (T : FormalQuadraticForm n m) : Bool :=
  match firstOddDiagonal? T with
  | none => false
  | some j => squarePivot T j

def squareTest {n m : ℕ} (S : FormalQuadraticForm n m) : Bool :=
  let e := content S
  if e = m then true else
    decide (e % 2 = 0) && primitiveSquare (active S e (Nat.min_le_left m _))

def primitiveTest {n m : ℕ} (P : FormalQuadraticForm n m) : Bool :=
  match firstOddCross? P with
  | some (i, j) => crossTest P i j
  | none =>
    match firstOddDiagonal? P with
    | none => false
    | some i => squareTest (squareTarget P i)

def test {n w : ℕ} (Q : FormalQuadraticForm n w) : Bool :=
  let e := content Q
  if e = w then true else primitiveTest (active Q e (Nat.min_le_left w _))

end RootFreeSpec

private theorem rootFreeSpec_rowLoop_eq {n : ℕ} {α : Type}
    (f : α → Fin n → Fin n → α) (i : Fin n) :
    ∀ remaining j (h : j + remaining = n) (acc : α),
      RootFreeSpec.rowLoop f i remaining j h acc =
        triangleRowLoop f i remaining j h acc := by
  intro remaining
  induction remaining with
  | zero => intro j h acc; simp [RootFreeSpec.rowLoop, triangleRowLoop]
  | succ remaining ih =>
      intro j h acc
      simp only [RootFreeSpec.rowLoop, triangleRowLoop]
      rw [ih]

private theorem rootFreeSpec_rowsLoop_eq {n : ℕ} {α : Type}
    (f : α → Fin n → Fin n → α) :
    ∀ remaining i (h : i + remaining = n) (acc : α),
      RootFreeSpec.rowsLoop f remaining i h acc =
        triangleRowsLoop f remaining i h acc := by
  intro remaining
  induction remaining with
  | zero => intro i h acc; simp [RootFreeSpec.rowsLoop, triangleRowsLoop]
  | succ remaining ih =>
      intro i h acc
      simp only [RootFreeSpec.rowsLoop, triangleRowsLoop]
      rw [rootFreeSpec_rowLoop_eq]
      rw [triangleRow]
      exact ih (i + 1) _ _

private theorem rootFreeSpec_triangleFold_eq {n : ℕ} {α : Type}
    (f : α → Fin n → Fin n → α) (init : α) :
    RootFreeSpec.triangleFold f init = triangleFold f init := by
  unfold RootFreeSpec.triangleFold triangleFold
  exact rootFreeSpec_rowsLoop_eq f n 0 (by omega) init

private theorem rootFreeSpec_content_eq_formContentReference {n w : ℕ}
    (Q : FormalQuadraticForm n w) :
    RootFreeSpec.content Q = formContentReference Q := by
  change min w (formContentReference Q) = formContentReference Q
  apply min_eq_right
  unfold formContentReference boundedMin
  rw [Finset.fold_min_le]
  exact Or.inl le_rfl

private theorem rootFreeSpec_content_eq_formContent {n w : ℕ}
    (hw : 1 ≤ w) (Q : FormalQuadraticForm n w) :
    RootFreeSpec.content Q = formContent Q := by
  calc
    RootFreeSpec.content Q = formContentReference Q :=
      rootFreeSpec_content_eq_formContentReference Q
    _ = formContentFast Q := (formContentFast_eq_formContentReference hw Q).symm
    _ = formContent Q := rfl

private theorem rootFreeSpec_firstOddCross_eq {n m : ℕ}
    (P : FormalQuadraticForm n m) :
    RootFreeSpec.firstOddCross? P = firstOddCross? P := by
  unfold RootFreeSpec.firstOddCross? firstOddCross?
  unfold RootFreeSpec.triangleFind? triangleFind?
  unfold RootFreeSpec.triangleFindStep triangleFindStep
  rw [rootFreeSpec_triangleFold_eq]
  rfl

private theorem rootFreeSpec_firstOddDiagonal_eq {n m : ℕ}
    (P : FormalQuadraticForm n m) :
    RootFreeSpec.firstOddDiagonal? P = firstOddDiagonal? P := by
  unfold RootFreeSpec.firstOddDiagonal? firstOddDiagonal?
  unfold RootFreeSpec.triangleFindDiagonal? triangleFindDiagonal?
  unfold RootFreeSpec.triangleFind? triangleFind?
  unfold RootFreeSpec.triangleFindStep triangleFindStep
  rw [rootFreeSpec_triangleFold_eq]
  rfl

private theorem rootFreeSpec_same_eq {n m : ℕ}
    (P Q : FormalQuadraticForm n m) :
    RootFreeSpec.same P Q = RootFree.same P Q := by
  unfold RootFreeSpec.same RootFree.same
  exact rootFreeSpec_triangleFold_eq _ _

private theorem rootFreeSpec_candidateCheck_eq {n m : ℕ}
    (Q : FormalQuadraticForm n m) (u v : CoeffVector n m) :
    RootFreeSpec.candidateCheck Q u v = candidateCheck Q u v := by
  unfold RootFreeSpec.candidateCheck candidateCheck
  exact rootFreeSpec_triangleFold_eq _ _

private theorem rootFreeSpec_active_eq {n w : ℕ}
    (Q : FormalQuadraticForm n w) (e : ℕ) (he : e ≤ w) :
    RootFreeSpec.active Q e he = activeFormAt Q e he := rfl

private theorem rootFreeSpec_crossTest_eq {n m : ℕ}
    (P : FormalQuadraticForm n m) (i j : Fin n) :
    RootFreeSpec.crossTest P i j = RootFree.crossTest P i j := by
  simp only [RootFreeSpec.crossTest, RootFree.crossTest]
  rw [show RootFreeSpec.polarRhs P i j = RootFree.polarRhs P i j from rfl]
  rw [rootFreeSpec_same_eq]

private theorem rootFreeSpec_squarePivot_eq {n m : ℕ}
    (T : FormalQuadraticForm n m) (j : Fin n) :
    RootFreeSpec.squarePivot T j = RootFree.squarePivot T j := by
  have hrow : RootFreeSpec.squareRow T j = RootFree.squareRow T j := rfl
  unfold RootFreeSpec.squarePivot RootFree.squarePivot
  rw [hrow]
  dsimp
  apply congrArg (fun b => decide ((T s(j, j)).val % 8 = 1) && b)
  exact rootFreeSpec_candidateCheck_eq _ _ _

private theorem rootFreeSpec_primitiveSquare_eq {n m : ℕ}
    (T : FormalQuadraticForm n m) :
    RootFreeSpec.primitiveSquare T = RootFree.primitiveSquare T := by
  unfold RootFreeSpec.primitiveSquare RootFree.primitiveSquare
  rw [firstOddDiagonalExec_eq, ← rootFreeSpec_firstOddDiagonal_eq]
  cases h : RootFreeSpec.firstOddDiagonal? T with
  | none => rfl
  | some j => exact rootFreeSpec_squarePivot_eq T j

private theorem rootFreeSpec_primitiveSquare_active_eq {n w : ℕ}
    (Q : FormalQuadraticForm n w) {e₁ e₂ : ℕ} (he : e₁ = e₂)
    (h₁ : e₁ ≤ w) (h₂ : e₂ ≤ w) :
    RootFreeSpec.primitiveSquare (RootFreeSpec.active Q e₁ h₁) =
      RootFree.primitiveSquare (activeFormAt Q e₂ h₂) := by
  cases he
  exact rootFreeSpec_primitiveSquare_eq _

private theorem rootFreeSpec_squareTest_eq {n m : ℕ} (hm : 1 ≤ m)
    (S : FormalQuadraticForm n m) :
    RootFreeSpec.squareTest S = RootFree.squareTest S := by
  unfold RootFreeSpec.squareTest RootFree.squareTest
  have hc := rootFreeSpec_content_eq_formContent hm S
  by_cases he : RootFreeSpec.content S = m
  · have hf : formContent S = m := hc.symm.trans he
    simp [he, hf]
  · have hf : formContent S ≠ m := by
      intro h
      exact he (hc.trans h)
    have hmod : decide (RootFreeSpec.content S % 2 = 0) =
        decide (formContent S % 2 = 0) := by rw [hc]
    have hpivot : RootFreeSpec.primitiveSquare
        (RootFreeSpec.active S (RootFreeSpec.content S) (Nat.min_le_left m _)) =
        RootFree.primitiveSquare
          (activeFormAt S (formContent S) (formContent_le_width S)) := by
      exact rootFreeSpec_primitiveSquare_active_eq S hc _ _
    simp only [he, hf, ↓reduceIte]
    rw [hmod, hpivot]

private theorem rootFreeSpec_primitiveTest_eq {n m : ℕ} (hm : 1 ≤ m)
    (P : FormalQuadraticForm n m) :
    RootFreeSpec.primitiveTest P = RootFree.primitiveTest P := by
  unfold RootFreeSpec.primitiveTest RootFree.primitiveTest
  rw [firstOddCrossExec_eq, ← rootFreeSpec_firstOddCross_eq]
  cases hcross : RootFreeSpec.firstOddCross? P with
  | some ij =>
      rcases ij with ⟨i, j⟩
      exact rootFreeSpec_crossTest_eq P i j
  | none =>
      rw [firstOddDiagonalExec_eq, ← rootFreeSpec_firstOddDiagonal_eq]
      cases hdiag : RootFreeSpec.firstOddDiagonal? P with
      | none => rfl
      | some i => exact rootFreeSpec_squareTest_eq hm _

private theorem rootFreeSpec_primitiveTest_active_eq {n w : ℕ}
    (Q : FormalQuadraticForm n w) {e₁ e₂ : ℕ} (he : e₁ = e₂)
    (h₁ : e₁ ≤ w) (h₂ : e₂ ≤ w) (hm : 1 ≤ w - e₂) :
    RootFreeSpec.primitiveTest (RootFreeSpec.active Q e₁ h₁) =
      RootFree.primitiveTest (activeFormAt Q e₂ h₂) := by
  cases he
  exact rootFreeSpec_primitiveTest_eq hm _

theorem rootFreeSpec_test_eq_decideRankOne {n w : ℕ}
    (hw : 1 ≤ w) (Q : FormalQuadraticForm n w) :
    RootFreeSpec.test Q = decideRankOne Q := by
  unfold RootFreeSpec.test decideRankOne
  have hc := rootFreeSpec_content_eq_formContent hw Q
  by_cases he : RootFreeSpec.content Q = w
  · have hf : formContent Q = w := hc.symm.trans he
    simp [he, hf]
  · have hf : formContent Q ≠ w := by
      intro h
      exact he (hc.trans h)
    have hpos : formContent Q < w := lt_of_le_of_ne (formContent_le_width Q) hf
    have hactive : RootFreeSpec.primitiveTest
        (RootFreeSpec.active Q (RootFreeSpec.content Q) (Nat.min_le_left w _)) =
        RootFree.primitiveTest
          (activeFormAt Q (formContent Q) (formContent_le_width Q)) := by
      exact rootFreeSpec_primitiveTest_active_eq Q hc _ _ (by omega)
    simp only [he, hf, ↓reduceIte]
    exact hactive

theorem rootFreeCriterion_iff {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    RootFreeSpec.test Q = true ↔ IsFormalRankOne Q := by
  rw [rootFreeSpec_test_eq_decideRankOne hw Q]
  exact decideRankOne_iff hn hw Q

theorem rootFreeCriterion_agrees {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    RootFreeSpec.test Q =
      match constructiveRankOneDecision hn hw Q with
      | .found _ _ => true
      | .notFactorizable => false := by
  rw [rootFreeSpec_test_eq_decideRankOne hw Q,
    decideRankOne_eq_isSome hn hw Q]
  cases h : factorRankOne? hn hw Q <;>
    simp [constructiveRankOneDecision, h]

theorem constructiveRankOneDecision_spec :
    RankOneDecisionSpec constructiveRankOneDecision := by
  intro n w hn hw Q
  constructor
  · cases hresult : factorRankOne? hn hw Q with
    | none =>
        simp only [constructiveRankOneDecision, hresult,
          RankOneResult.IsCorrectFor]
        intro hfactor
        obtain ⟨u, v, hfound⟩ :=
          factorRankOne?_complete_of_factorization hn hw Q hfactor
        rw [hresult] at hfound
        contradiction
    | some uv =>
        rcases uv with ⟨u, v⟩
        simp only [constructiveRankOneDecision, hresult,
          RankOneResult.IsCorrectFor]
        exact factorRankOne?_sound hn hw Q hresult
  · intro hzero
    subst Q
    change constructiveRankOneDecision hn hw 0 = .found (firstBasisVector n w) 0
    rw [constructiveRankOneDecision, factorRankOne?_zero hn hw]
    rfl

theorem qStar_isFormalRankOne (n w : ℕ) :
    IsFormalRankOne (qStar n w) :=
  qStar_isFormalRankOne_core n w

theorem rankOneDecisionLowerBound
    (n w : ℕ) (hn : 3 ≤ n) (hw : 1 ≤ w)
    (tree : QueryTree (CoefficientIndex n) (DyadicRing w) Bool)
    (hcorrect : tree.CorrectForRankOne) :
    tree.distinctQueryCount (qStar n w) ≥ n * (n + 1) / 2 := by
  exact denseQueryLowerBound hn hw tree hcorrect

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

private theorem coupledNewtonSpec_step_eq (w : ℕ) (A B C t u : CoupledNewtonSpec.Scalar w) :
    CoupledNewtonSpec.step A B C t u = CoupledNewton.step A B C t u := by
  rfl

private theorem coupledNewtonSpec_rounds_eq (w : ℕ) (A B C : CoupledNewtonSpec.Scalar w)
    (n : ℕ) (state : CoupledNewtonSpec.Scalar w × CoupledNewtonSpec.Scalar w) :
    CoupledNewtonSpec.rounds A B C n state = CoupledNewton.rounds A B C n state := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih =>
      simp only [CoupledNewtonSpec.rounds, CoupledNewton.rounds]
      rw [coupledNewtonSpec_step_eq]
      exact ih _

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
  have hcompatible' : CoupledNewton.Even
      (CoupledNewton.polynomial A B C (CoupledNewton.initialBit C)) := by
    rcases hcompatible with ⟨q, hq⟩
    exact ⟨q, by
      simpa [CoupledNewtonSpec.polynomial, CoupledNewtonSpec.initialBit,
        CoupledNewton.polynomial, CoupledNewton.initialBit, pow_one] using hq⟩
  have hresult := CoupledNewton.rounds_exact w hwidth A B C
    (CoupledNewton.initialBit C) hB hcompatible'
  simpa [coupledNewtonSpec_rounds_eq,
    CoupledNewtonSpec.polynomial, CoupledNewtonSpec.derivative,
    CoupledNewtonSpec.initialBit, CoupledNewton.rounds, CoupledNewton.step,
    CoupledNewton.polynomial, CoupledNewton.derivative,
    CoupledNewton.initialBit] using hresult

end Dyadic.RankOne
