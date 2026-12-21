module

public import Dyadic.RankOne.Constructive
public import Dyadic.RankOne.DiagonalExecution
public import Dyadic.RankOne.TriangleExecution
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

@[simp] private theorem natShiftOne_eq_pow (e : ℕ) :
    (1 <<< e) = 2 ^ e := by
  simp [Nat.shiftLeft_eq]

/-- A local source execution. Its value is operational; the remaining fields
are ghost accounting for charged primitives and source reads. -/
structure CandidateLocalRun (α : Type) where
  value : α
  chargedSteps : ℕ
  originalReads : ℕ
  peakAuxWords : ℕ

/-- Primitive schedule for one coefficient of the active view: read one
immutable Q cell, form the bounded power-of-two divisor with a shift, perform
exact division, and reduce/cast into the active ring. Each listed primitive
has unit charge in this source model. The four charges are one original read,
one exponent shift, one quotient/reduction, and one ring conversion. -/
def activeCoefficientExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (_he : e ≤ w) (_hstrict : e < w) (p : CoefficientIndex n) :
    CandidateLocalRun (Rw (w - e)) :=
  let raw := Q p
  let divisor := (1 <<< e)
  let quotient := raw.val / divisor
  let result := (quotient : Rw (w - e))
  ⟨result, 1 + 1 + 1 + 1, 1, 2⟩

theorem activeCoefficientExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (p : CoefficientIndex n) :
    let run := activeCoefficientExecute Q he hstrict p
    run.value = activeFormAt Q e he p ∧ run.chargedSteps = 4 ∧
      run.originalReads = 1 ∧ run.peakAuxWords ≤ 2 := by
  simp [activeCoefficientExecute, activeFormAt, exactDivPowTwo]

/-- Candidate execution is entered only at a positive active width. -/
theorem candidateActiveWidth_positive {w e : ℕ} (hstrict : e < w) :
    0 < w - e := by omega

/-- Width-one and width-zero halves are zero. The guarded implementation below
uses this fact instead of shifting by the physical width. -/
private theorem half_eq_zero_of_width_le_one {m : ℕ} (hm : m ≤ 1)
    (x : Rw m) : half x = 0 := by
  cases m with
  | zero =>
      have hx := ZMod.val_lt x
      change x.val < 1 at hx
      have hv : x.val = 0 := by omega
      simp [half, hv]
  | succ m =>
      have hm0 : m = 0 := by omega
      subst m
      have hx := ZMod.val_lt x
      change x.val < 2 at hx
      have hdiv : x.val / 2 = 0 := by omega
      simp [half, hdiv]

/-- Half without a physical-width shift: widths at most one return zero. -/
def halfSafe {m : ℕ} (x : Rw m) : Rw m :=
  if m ≤ 1 then 0 else half x

theorem halfSafe_eq {m : ℕ} (x : Rw m) : halfSafe x = half x := by
  by_cases hm : m ≤ 1
  · simp [halfSafe, hm, half_eq_zero_of_width_le_one hm x]
  · simp [halfSafe, hm]

/-- Exact active division guards the full-width exponent. At `e=m` the
canonical representative is below `2^m`, so the quotient is zero and no
physical-width shift is performed. -/
def exactDivideSafeExecute {m e : ℕ} (_he : e ≤ m) (x : Rw m) :
    CandidateLocalRun (Rw (m - e)) :=
  if e = m then ⟨0, 1, 0, 1⟩ else
    let divisor := (1 <<< e)
    let quotient := x.val / divisor
    let result := (quotient : Rw (m - e))
    ⟨result, 1 + 1 + 1 + 1, 0, 2⟩

private theorem exactDivPowTwo_full_width {m : ℕ} (x : Rw m) :
    exactDivPowTwo (Nat.le_refl m) x = 0 := by
  have hx := ZMod.val_lt x
  have hdiv : x.val / 2 ^ m = 0 := Nat.div_eq_of_lt hx
  simp [exactDivPowTwo, hdiv]

theorem exactDivideSafeExecute_contract {m e : ℕ}
    (he : e ≤ m) (x : Rw m) :
    let run := exactDivideSafeExecute he x
    run.value = exactDivPowTwo he x ∧ run.chargedSteps ≤ 4 ∧
      run.originalReads = 0 ∧ run.peakAuxWords ≤ 2 := by
  by_cases hem : e = m
  · subst e
    simp [exactDivideSafeExecute, exactDivPowTwo_full_width]
  · simp [exactDivideSafeExecute, hem, exactDivPowTwo]

/-- The scale lift is realized as one bounded left shift followed by a cast.
The strict exponent hypothesis rules out shifting by the physical width. -/
def scaleLiftExecute {w e : ℕ} (_he : e ≤ w) (_hstrict : e < w)
    (x : Rw (w - e)) : CandidateLocalRun (Rw w) :=
  let shifted := x.val <<< e
  let result := (shifted : Rw w)
  ⟨result, 2, 0, 2⟩

theorem scaleLiftExecute_contract {w e : ℕ} (he : e ≤ w) (hstrict : e < w)
    (x : Rw (w - e)) :
    let run := scaleLiftExecute he hstrict x
    run.value = scaleLift he x ∧ run.chargedSteps = 2 ∧
      run.originalReads = 0 ∧ run.peakAuxWords ≤ 2 := by
  simp [scaleLiftExecute, scaleLift_apply, Nat.shiftLeft_eq]
  ring

/-- Widen a canonical representative by a cast. No shift is used. -/
def reprLiftExecute {w k : ℕ} (_hk : k ≤ w) (x : Rw k) :
    CandidateLocalRun (Rw w) :=
  ⟨(x.val : Rw w), 1, 0, 1⟩

theorem reprLiftExecute_contract {w k : ℕ} (hk : k ≤ w) (x : Rw k) :
    let run := reprLiftExecute hk x
    run.value = reprLift hk x ∧ run.chargedSteps = 1 ∧
      run.originalReads = 0 ∧ run.peakAuxWords ≤ 1 := by
  simp [reprLiftExecute, reprLift]

/-- The diagonal entry access reads the active coefficient once, then charges
the equality test and (only on the diagonal) multiplication by two. -/
def doubledEntryExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (i j : Fin n) :
    CandidateLocalRun (Rw (w - e)) :=
  let access := activeCoefficientExecute Q he hstrict s(i, j)
  let value := if i = j then 2 * access.value else access.value
  ⟨value, access.chargedSteps + 1 + (if i = j then 1 else 0),
    access.originalReads, max access.peakAuxWords 2⟩

theorem doubledEntryExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (i j : Fin n) :
    let run := doubledEntryExecute Q he hstrict i j
    run.value = doubledEntry (activeFormAt Q e he) i j ∧
      run.chargedSteps ≤ 6 ∧ run.originalReads = 1 ∧ run.peakAuxWords ≤ 2 := by
  by_cases hij : i = j <;> simp [doubledEntryExecute, doubledEntry,
    activeCoefficientExecute, activeFormAt, exactDivPowTwo, hij]

/-- Center-coordinate access derives its value from one original Q cell. The
half case has an explicit narrow-width guard. -/
def centerCoordinateExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (pivot k : Fin n) :
    CandidateLocalRun (Rw (w - e)) :=
  let access := activeCoefficientExecute Q he hstrict s(pivot, k)
  let value := if k = pivot then access.value else halfSafe access.value
  let halfCharge := if k = pivot then 0 else 2
  ⟨value, access.chargedSteps + 1 + halfCharge, access.originalReads,
    max access.peakAuxWords 3⟩

theorem centerCoordinateExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (pivot k : Fin n) :
    let run := centerCoordinateExecute Q he hstrict pivot k
    run.value = centerCoordinate (activeFormAt Q e he) pivot k ∧
      run.chargedSteps ≤ 7 ∧ run.originalReads = 1 ∧ run.peakAuxWords ≤ 3 := by
  by_cases hpk : k = pivot
  · subst k
    simp [centerCoordinateExecute, centerCoordinate, activeCoefficientExecute,
      activeFormAt, exactDivPowTwo]
  · simp [centerCoordinateExecute, centerCoordinate, activeCoefficientExecute,
      activeFormAt, exactDivPowTwo, halfSafe_eq, hpk]

def reuseCandidateValue {α : Type} (x : α) : CandidateLocalRun α :=
  ⟨x, 0, 0, 0⟩

/-- A requested square-target coefficient is evaluated from four explicit,
charged active reads: the pivot diagonal, two center entries and the target
entry. The fixed schedule keeps the accounting independent of coincidences. -/
def squareTargetCoefficientExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (pivot a b : Fin n) :
    CandidateLocalRun (Rw (w - e)) :=
  let pivotRead := activeCoefficientExecute Q he hstrict s(pivot, pivot)
  let aIsPivot := decide (a = pivot)
  let bIsPivot := decide (b = pivot)
  let same := decide (a = b)
  let aRead := activeCoefficientExecute Q he hstrict s(pivot, a)
  let bRead := activeCoefficientExecute Q he hstrict s(pivot, b)
  let targetRead := activeCoefficientExecute Q he hstrict s(a, b)
  let centerA := if aIsPivot then pivotRead.value else halfSafe aRead.value
  let centerB := if bIsPivot then pivotRead.value else halfSafe bRead.value
  let square := if same then centerA * centerA else 2 * centerA * centerB
  let value := square - pivotRead.value * targetRead.value
  let reads := pivotRead.originalReads + aRead.originalReads +
    bRead.originalReads + targetRead.originalReads
  let accessSteps := pivotRead.chargedSteps + aRead.chargedSteps +
    bRead.chargedSteps + targetRead.chargedSteps
  let halfSteps := (if aIsPivot then 0 else 2) + (if bIsPivot then 0 else 2)
  let arithmeticSteps := if same then 3 else 4
  /- The live-read stages retain the three equality flags and every prior
     coefficient value: four words before `aRead`, five before `bRead`, and
     six before `targetRead`. The ten-word arithmetic stage reuses the four
     coefficient slots for centers and products. -/
  let readPeak := max pivotRead.peakAuxWords
    (max (4 + aRead.peakAuxWords)
      (max (5 + bRead.peakAuxWords) (6 + targetRead.peakAuxWords)))
  ⟨value, accessSteps + 4 + halfSteps + arithmeticSteps, reads,
    max 10 readPeak⟩

/-- Every nested active-coefficient read fits the square-target schedule,
including earlier coefficient values and the three cached equality flags. -/
theorem squareTargetCoefficientExecute_frame_fit {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (pivot a b : Fin n) :
    let pivotRead := activeCoefficientExecute Q he hstrict s(pivot, pivot)
    let aRead := activeCoefficientExecute Q he hstrict s(pivot, a)
    let bRead := activeCoefficientExecute Q he hstrict s(pivot, b)
    let targetRead := activeCoefficientExecute Q he hstrict s(a, b)
    max pivotRead.peakAuxWords
      (max (4 + aRead.peakAuxWords)
        (max (5 + bRead.peakAuxWords)
          (max (6 + targetRead.peakAuxWords) 10))) ≤ 10 := by
  norm_num [activeCoefficientExecute]

private theorem squareTarget_coefficient_formula {n m : ℕ}
    (P : FormalQuadraticForm n m) (pivot a b : Fin n) :
    squareTarget P pivot s(a, b) =
      (if a = b then centerCoordinate P pivot a * centerCoordinate P pivot a
       else 2 * centerCoordinate P pivot a * centerCoordinate P pivot b) -
        P s(pivot, pivot) * P s(a, b) := by
  by_cases hab : a = b
  · subst b
    simp [squareTarget, centerVector, formalProduct_apply]
  · simp [squareTarget, centerVector, formalProduct_apply, hab]
    ring

theorem squareTargetCoefficientExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (pivot a b : Fin n) :
    let run := squareTargetCoefficientExecute Q he hstrict pivot a b
    run.value = squareTarget (activeFormAt Q e he) pivot s(a, b) ∧
      run.chargedSteps ≤ 30 ∧ run.originalReads = 4 ∧ run.peakAuxWords ≤ 10 := by
  have hformula := squareTarget_coefficient_formula
    (activeFormAt Q e he) pivot a b
  have hreads :
      (squareTargetCoefficientExecute Q he hstrict pivot a b).originalReads = 4 := by
      simp [squareTargetCoefficientExecute, activeCoefficientExecute]
  have hsteps :
      (squareTargetCoefficientExecute Q he hstrict pivot a b).chargedSteps ≤ 30 := by
    simp [squareTargetCoefficientExecute, activeCoefficientExecute]
    split_ifs <;> omega
  refine ⟨?_, hsteps, hreads, ?_⟩
  · rw [hformula]
    by_cases hai : a = pivot <;> by_cases hsame : a = b <;>
      by_cases hbi : b = pivot <;>
      simp [squareTargetCoefficientExecute, activeCoefficientExecute,
        activeFormAt, exactDivPowTwo, halfSafe_eq,
        centerCoordinate, hai, hsame, hbi, eq_comm]
  · simpa [squareTargetCoefficientExecute, max_assoc, max_left_comm, max_comm] using
      (squareTargetCoefficientExecute_frame_fit Q he hstrict pivot a b)

/-- Charged odd-cross evaluation. The diagonal coefficient and the two doubled
entries are explicit local executions; `dik` is shared by both outputs. -/
def evalLMOddCrossExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (i j : Fin n)
    (root derivativeInverse : Rw (w - e)) (k : Fin n) :
    CandidateLocalRun (Rw (w - e) × Rw (w - e)) :=
  let a := activeCoefficientExecute Q he hstrict s(i, i)
  let dik := doubledEntryExecute Q he hstrict i k
  let djk := doubledEntryExecute Q he hstrict j k
  let x := djk.value - root * dik.value
  let left := -derivativeInverse * x
  let right := dik.value - a.value * left
  ⟨(left, right), a.chargedSteps + dik.chargedSteps + djk.chargedSteps + 7,
    a.originalReads + dik.originalReads + djk.originalReads,
    max 12 (max a.peakAuxWords
      (max (1 + dik.peakAuxWords) (2 + djk.peakAuxWords)))⟩

def evalLMZeroExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (pivot : Fin n)
    (pivotInverse : Rw (w - e)) (k : Fin n) :
    CandidateLocalRun (Rw (w - e) × Rw (w - e)) :=
  let center := centerCoordinateExecute Q he hstrict pivot k
  let left := pivotInverse * center.value
  ⟨(left, center.value), center.chargedSteps + 2,
    center.originalReads, max 6 center.peakAuxWords⟩

def evalLMSquareExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (pivot squarePivot : Fin n)
    (pivotInverse : Rw (w - e)) (halfContent : ℕ)
    (htwice : halfContent + halfContent ≤ w - e)
    (rootInverse : Rw (w - e - (halfContent + halfContent))) (k : Fin n) :
    CandidateLocalRun (Rw (w - e) × Rw (w - e)) :=
  let m := w - e
  let residual := m - (halfContent + halfContent)
  let residualOne := decide (residual = 1)
  let sEntry := if residualOne then
    squareTargetCoefficientExecute Q he hstrict pivot k k
    else squareTargetCoefficientExecute Q he hstrict pivot squarePivot k
  let tEntry := exactDivideSafeExecute htwice sEntry.value
  /- The cached width setup charges three scalar operations: `w - e`, the
     addition `halfContent + halfContent`, and subtraction from `m`. The
     cached `residualOne` test and its dispatch cost two more units. These
     five units are shared by both branches.
   * In the residual-one path, `raw` is `T(k,k)` and no pivot comparison,
     doubling, half, or root multiplication is evaluated.
   * Otherwise, the suffix charges a pivot comparison (one), conditional
     doubling (one only when the indices match), guarded half (two), and root
     multiplication (one). -/
  let raw := if residualOne then tEntry.value else
    let doubled := if squarePivot = k then 2 * tEntry.value else tEntry.value
    rootInverse * halfSafe doubled
  let widened := reprLiftExecute (by omega : residual ≤ m - halfContent) raw
  let correction := scaleLiftExecute (by omega : halfContent ≤ m)
    (by omega : halfContent < m) widened.value
  let center := centerCoordinateExecute Q he hstrict pivot k
  let left := pivotInverse * (center.value + correction.value)
  let right := center.value - correction.value
  /- The frame follows the live schedule: square-target result; retained
     quotient during the residual branch; raw value during repr lift;
     widened value during scale lift; correction during center access; then
     the fixed final arithmetic stage. -/
  let localPeak := max sEntry.peakAuxWords
    (max (1 + tEntry.peakAuxWords)
      (max 8 (max (1 + widened.peakAuxWords)
        (max (1 + correction.peakAuxWords)
      (max (1 + center.peakAuxWords) 5)))))
  ⟨(left, right),
    sEntry.chargedSteps + tEntry.chargedSteps +
      3 + 2 + (if residual = 1 then 0 else
        1 + (if squarePivot = k then 1 else 0) + 2 + 1) +
      widened.chargedSteps + correction.chargedSteps + center.chargedSteps + 3,
    sEntry.originalReads + tEntry.originalReads + widened.originalReads +
      correction.originalReads + center.originalReads,
    max 20 localPeak⟩

/-- Charged evaluation of both candidate coordinates at one index. All input
coefficients are accessed through the local execution primitives above. -/
def evalLMExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (params : CandidateBranch n (w - e))
    (k : Fin n) : CandidateLocalRun (Rw (w - e) × Rw (w - e)) := by
  cases params with
  | oddCross i j root derivativeInverse =>
      exact evalLMOddCrossExecute Q he hstrict i j root derivativeInverse k
  | diagonalZero pivot pivotInverse =>
      exact evalLMZeroExecute Q he hstrict pivot pivotInverse k
  | diagonalSquare pivot squarePivot pivotInverse halfContent htwice rootInverse =>
      exact evalLMSquareExecute Q he hstrict pivot squarePivot pivotInverse
        halfContent htwice rootInverse k

/-- The odd-cross evaluator keeps its first coefficient while the first
doubled access runs, then keeps that value and the first doubled value during
the second access. -/
theorem evalLMOddCrossExecute_frame_fit {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (i j k : Fin n) :
    let a := activeCoefficientExecute Q he hstrict s(i, i)
    let dik := doubledEntryExecute Q he hstrict i k
    let djk := doubledEntryExecute Q he hstrict j k
    max a.peakAuxWords (max (1 + dik.peakAuxWords) (2 + djk.peakAuxWords)) ≤ 12 := by
  let a := activeCoefficientExecute Q he hstrict s(i, i)
  let dik := doubledEntryExecute Q he hstrict i k
  let djk := doubledEntryExecute Q he hstrict j k
  have ha := activeCoefficientExecute_contract Q he hstrict s(i, i)
  have hik := doubledEntryExecute_contract Q he hstrict i k
  have hjk := doubledEntryExecute_contract Q he hstrict j k
  have haPeak : a.peakAuxWords ≤ 2 := by simpa [a] using ha.2.2.2
  have hikPeak : dik.peakAuxWords ≤ 2 := by simpa [dik] using hik.2.2.2
  have hjkPeak : djk.peakAuxWords ≤ 2 := by simpa [djk] using hjk.2.2.2
  simp only [max_le_iff]
  omega

theorem evalLMOddCrossExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (i j : Fin n) (root derivativeInverse : Rw (w - e)) (k : Fin n) :
    let run := evalLMOddCrossExecute Q he hstrict i j root derivativeInverse k
    run.value = evalLM (activeFormAt Q e he)
        (.oddCross i j root derivativeInverse) k ∧
      run.chargedSteps ≤ 23 ∧ run.originalReads ≤ 3 ∧
      run.peakAuxWords ≤ 12 := by
  have ha := activeCoefficientExecute_contract Q he hstrict s(i, i)
  have hdik := doubledEntryExecute_contract Q he hstrict i k
  have hdjk := doubledEntryExecute_contract Q he hstrict j k
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [evalLMOddCrossExecute, evalLM]
    rw [ha.1, hdik.1, hdjk.1]
  · rcases ha with ⟨_, has, _, _⟩
    rcases hdik with ⟨_, hiks, _, _⟩
    rcases hdjk with ⟨_, hjks, _, _⟩
    dsimp [evalLMOddCrossExecute]
    omega
  · rcases ha with ⟨_, _, har, _⟩
    rcases hdik with ⟨_, _, hikr, _⟩
    rcases hdjk with ⟨_, _, hjkr, _⟩
    dsimp [evalLMOddCrossExecute]
    omega
  · simpa [evalLMOddCrossExecute] using
      (evalLMOddCrossExecute_frame_fit Q he hstrict i j k)

theorem evalLMZeroExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (pivot : Fin n) (pivotInverse : Rw (w - e)) (k : Fin n) :
    let run := evalLMZeroExecute Q he hstrict pivot pivotInverse k
    run.value = evalLM (activeFormAt Q e he)
        (.diagonalZero pivot pivotInverse) k ∧
      run.chargedSteps ≤ 9 ∧ run.originalReads = 1 ∧
      run.peakAuxWords ≤ 6 := by
  have hc := centerCoordinateExecute_contract Q he hstrict pivot k
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [evalLMZeroExecute, evalLM]
    rw [hc.1]
  · rcases hc with ⟨_, hcs, _, _⟩
    dsimp [evalLMZeroExecute]
    omega
  · rcases hc with ⟨_, _, hcr, _⟩
    dsimp [evalLMZeroExecute]
    omega
  · rcases hc with ⟨_, _, _, hcp⟩
    dsimp [evalLMZeroExecute]
    omega

theorem evalLMSquareExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (pivot squarePivot : Fin n) (pivotInverse : Rw (w - e))
    (halfContent : ℕ) (htwice : halfContent + halfContent ≤ w - e)
    (rootInverse : Rw (w - e - (halfContent + halfContent))) (k : Fin n) :
    let run := evalLMSquareExecute Q he hstrict pivot squarePivot pivotInverse
      halfContent htwice rootInverse k
    run.value = evalLM (activeFormAt Q e he)
        (.diagonalSquare pivot squarePivot pivotInverse halfContent htwice rootInverse) k ∧
      run.chargedSteps ≤ 57 ∧ run.originalReads ≤ 5 ∧
      run.peakAuxWords ≤ 20 := by
  let m := w - e
  let residual := m - (halfContent + halfContent)
  let residualOne := decide (residual = 1)
  let idx : Fin n := if residualOne then k else squarePivot
  let S := squareTarget (activeFormAt Q e he) pivot
  let entryRun := if residualOne then
    squareTargetCoefficientExecute Q he hstrict pivot k k
    else squareTargetCoefficientExecute Q he hstrict pivot squarePivot k
  let T : FormalQuadraticForm n residual := fun p => exactDivPowTwo htwice (S p)
  let divideRun := exactDivideSafeExecute htwice entryRun.value
  let rawRun := if residualOne then divideRun.value else
    rootInverse * halfSafe (if squarePivot = k then 2 * divideRun.value else divideRun.value)
  let widthLift : CandidateLocalRun (Rw (m - halfContent)) :=
    reprLiftExecute (w := m - halfContent) (k := residual)
      (by omega) rawRun
  let correctionRun : CandidateLocalRun (Rw m) := scaleLiftExecute
    (w := m) (e := halfContent)
    (by omega)
    (by omega) widthLift.value
  let centerRun := centerCoordinateExecute Q he hstrict pivot k
  have hentryContract : entryRun.value = S s(idx, k) ∧
      entryRun.chargedSteps ≤ 30 ∧ entryRun.originalReads = 4 ∧
      entryRun.peakAuxWords ≤ 10 := by
    by_cases hr : residual = 1
    · simpa [entryRun, residualOne, hr, idx, S] using
        (squareTargetCoefficientExecute_contract Q he hstrict pivot k k)
    · simpa [entryRun, residualOne, hr, idx, S] using
        (squareTargetCoefficientExecute_contract Q he hstrict pivot squarePivot k)
  have hentry : entryRun.value = S s(idx, k) := by
    exact hentryContract.1
  have hdivide := exactDivideSafeExecute_contract htwice entryRun.value
  have hdivValue : divideRun.value = T s(idx, k) := by
    dsimp [divideRun, T]
    rw [hdivide.1, hentry]
  have hraw : rawRun =
      (if residual = 1 then T s(k, k) else
        rootInverse * half (doubledEntry T squarePivot k)) := by
    by_cases hr : residual = 1
    · simp [rawRun, residualOne, hr]
      rw [hdivValue]
      simp [idx, residualOne, hr]
    · simp [rawRun, residualOne, hr]
      rw [halfSafe_eq]
      rw [hdivValue]
      by_cases hk : squarePivot = k
      · subst k
        simp [idx, doubledEntry]
      · simp [idx, residualOne, hr, hk, doubledEntry]
  have hwidth := reprLiftExecute_contract
    (w := m - halfContent) (k := residual) (by omega) rawRun
  have hcorrection := scaleLiftExecute_contract
    (w := m) (e := halfContent)
    (by omega)
    (by omega)
    widthLift.value
  have hcenter := centerCoordinateExecute_contract Q he hstrict pivot k
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [evalLMSquareExecute, residualOne, evalLM]
    rw [hcenter.1, hcorrection.1, hwidth.1, hraw]
  ·
    change entryRun.chargedSteps + divideRun.chargedSteps +
      3 + 2 + (if residual = 1 then 0 else
        1 + (if squarePivot = k then 1 else 0) + 2 + 1) +
      widthLift.chargedSteps + correctionRun.chargedSteps + centerRun.chargedSteps + 3 ≤ 57
    have hEntrySteps := hentryContract.2.1
    have hDivideSteps : divideRun.chargedSteps ≤ 4 := by
      simpa [divideRun] using hdivide.2.1
    have hWidthSteps : widthLift.chargedSteps = 1 := by
      simpa [widthLift] using hwidth.2.1
    have hCorrectionSteps : correctionRun.chargedSteps = 2 := by
      simpa [correctionRun] using hcorrection.2.1
    have hCenterSteps : centerRun.chargedSteps ≤ 7 := by
      simpa [centerRun] using hcenter.2.1
    have hbranch : 3 + 2 + (if residual = 1 then 0 else
        1 + (if squarePivot = k then 1 else 0) + 2 + 1) ≤ 10 := by
      split_ifs <;> omega
    omega
  ·
    change entryRun.originalReads + divideRun.originalReads + widthLift.originalReads +
      correctionRun.originalReads + centerRun.originalReads ≤ 5
    have hDivideReads : divideRun.originalReads = 0 := by
      simpa [divideRun] using hdivide.2.2.1
    have hWidthReads : widthLift.originalReads = 0 := by
      simpa [widthLift] using hwidth.2.2.1
    have hCorrectionReads : correctionRun.originalReads = 0 := by
      simpa [correctionRun] using hcorrection.2.2.1
    have hCenterReads : centerRun.originalReads = 1 := by
      simpa [centerRun] using hcenter.2.2.1
    omega
  ·
    change max 20 (max entryRun.peakAuxWords
      (max (1 + divideRun.peakAuxWords)
        (max 8 (max (1 + widthLift.peakAuxWords)
          (max (1 + correctionRun.peakAuxWords)
            (max (1 + centerRun.peakAuxWords) 5)))))) ≤ 20
    have hDividePeak : divideRun.peakAuxWords ≤ 2 := by
      simpa [divideRun] using hdivide.2.2.2
    have hWidthPeak : widthLift.peakAuxWords ≤ 1 := by
      simpa [widthLift] using hwidth.2.2.2
    have hCorrectionPeak : correctionRun.peakAuxWords ≤ 2 := by
      simpa [correctionRun] using hcorrection.2.2.2
    have hCenterPeak : centerRun.peakAuxWords ≤ 3 := by
      simpa [centerRun] using hcenter.2.2.2
    have hEntryPeak := hentryContract.2.2.2
    simp only [max_le_iff]
    omega

theorem evalLMExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) (k : Fin n) :
    let run := evalLMExecute Q he hstrict params k
    run.value = evalLM (activeFormAt Q e he) params k ∧
      run.chargedSteps ≤ 57 ∧ run.originalReads ≤ 5 ∧
      run.peakAuxWords ≤ 20 := by
  cases params with
  | oddCross i j root derivativeInverse =>
      change (evalLMOddCrossExecute Q he hstrict i j root derivativeInverse k).value =
          evalLM (activeFormAt Q e he) (.oddCross i j root derivativeInverse) k ∧
        (evalLMOddCrossExecute Q he hstrict i j root derivativeInverse k).chargedSteps ≤ 57 ∧
        (evalLMOddCrossExecute Q he hstrict i j root derivativeInverse k).originalReads ≤ 5 ∧
        (evalLMOddCrossExecute Q he hstrict i j root derivativeInverse k).peakAuxWords ≤ 20
      rcases evalLMOddCrossExecute_contract Q he hstrict i j root derivativeInverse k with
        ⟨hv, hs, hr, hp⟩
      exact ⟨hv, by omega, by omega, by omega⟩
  | diagonalZero pivot pivotInverse =>
      change (evalLMZeroExecute Q he hstrict pivot pivotInverse k).value =
          evalLM (activeFormAt Q e he) (.diagonalZero pivot pivotInverse) k ∧
        (evalLMZeroExecute Q he hstrict pivot pivotInverse k).chargedSteps ≤ 57 ∧
        (evalLMZeroExecute Q he hstrict pivot pivotInverse k).originalReads ≤ 5 ∧
        (evalLMZeroExecute Q he hstrict pivot pivotInverse k).peakAuxWords ≤ 20
      rcases evalLMZeroExecute_contract Q he hstrict pivot pivotInverse k with
        ⟨hv, hs, hr, hp⟩
      exact ⟨hv, by omega, by omega, by omega⟩
  | diagonalSquare pivot squarePivot pivotInverse halfContent htwice rootInverse =>
      simpa [evalLMExecute] using
        (evalLMSquareExecute_contract Q he hstrict pivot squarePivot pivotInverse
          halfContent htwice rootInverse k)

def evalLMLeft {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (params : CandidateBranch n (w - e)) :
    CoeffVector n (w - e) :=
  fun k => (evalLM (activeFormAt Q e he) params k).1

def evalLMRight {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (params : CandidateBranch n (w - e)) :
    CoeffVector n (w - e) :=
  fun k => (evalLM (activeFormAt Q e he) params k).2

def candidateCheckContextWords : ℕ := 8
def candidateCheckLocalReserveWords : ℕ := 32
def candidateCheckFrameWords : ℕ := 40

theorem candidateCheckFrame_split :
    candidateCheckContextWords + candidateCheckLocalReserveWords =
      candidateCheckFrameWords := by decide

/-- The diagonal update retains the first returned pair while reading the
target coefficient. Eight context words cover the branch/view context; the
local stage also reserves eight words for product, comparison and Boolean
combination. -/
def candidateCheckDiagonalFrameNeed {α β : Type}
    (first : CandidateLocalRun α) (target : CandidateLocalRun β) : ℕ :=
  candidateCheckContextWords +
    max first.peakAuxWords (max (2 + target.peakAuxWords) 8)

/-- Cross updates retain the first pair during the second evaluation and both
pairs during target access. Twelve local words cover the final four-live-value
product/sum/comparison stage; context is counted once. -/
def candidateCheckCrossFrameNeed {α β γ : Type}
    (first : CandidateLocalRun α) (second : CandidateLocalRun β)
    (target : CandidateLocalRun γ) : ℕ :=
  candidateCheckContextWords + max first.peakAuxWords
    (max (2 + second.peakAuxWords)
      (max (4 + target.peakAuxWords) 12))

theorem candidateCheckDiagonalFrameNeed_le_reserved {α β : Type}
    (first : CandidateLocalRun α) (target : CandidateLocalRun β)
    (hfirst : first.peakAuxWords ≤ 20) (htarget : target.peakAuxWords ≤ 2) :
    candidateCheckDiagonalFrameNeed first target ≤ candidateCheckFrameWords := by
  have hlocal : max first.peakAuxWords (max (2 + target.peakAuxWords) 8) ≤
      candidateCheckLocalReserveWords := by
    change max first.peakAuxWords (max (2 + target.peakAuxWords) 8) ≤ 32
    apply max_le
    · omega
    · apply max_le
      · omega
      · decide
  unfold candidateCheckDiagonalFrameNeed
  rw [← candidateCheckFrame_split]
  exact Nat.add_le_add_left hlocal _

theorem candidateCheckCrossFrameNeed_le_reserved {α β γ : Type}
    (first : CandidateLocalRun α) (second : CandidateLocalRun β)
    (target : CandidateLocalRun γ)
    (hfirst : first.peakAuxWords ≤ 20) (hsecond : second.peakAuxWords ≤ 20)
    (htarget : target.peakAuxWords ≤ 2) :
    candidateCheckCrossFrameNeed first second target ≤ candidateCheckFrameWords := by
  have hlocal : max first.peakAuxWords
      (max (2 + second.peakAuxWords) (max (4 + target.peakAuxWords) 12)) ≤
      candidateCheckLocalReserveWords := by
    change max first.peakAuxWords
      (max (2 + second.peakAuxWords) (max (4 + target.peakAuxWords) 12)) ≤ 32
    apply max_le
    · omega
    · apply max_le
      · omega
      · apply max_le <;> omega
  unfold candidateCheckCrossFrameNeed
  rw [← candidateCheckFrame_split]
  exact Nat.add_le_add_left hlocal _

/-- One verifier update. It evaluates the first candidate pair once and reuses
it on the diagonal; the second pair is evaluated only for a crossed entry.
The fixed eight-step suffix charges branch selection, products/sum, comparison,
Boolean combination and return. The 40-slot callback frame reserves 32 words
for live pair/read/arithmetic overlap and 8 for retained branch parameters and
the active view context. -/
def candidateCheckUpdate {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (params : CandidateBranch n (w - e))
    (all : Bool) (i j : Fin n) : TriangleUpdate Bool :=
  let first := evalLMExecute Q he hstrict params i
  if _hij : i = j then
    let target := activeCoefficientExecute Q he hstrict s(i, j)
    let good := decide (first.value.1 * first.value.2 = target.value)
    ⟨all && good, first.chargedSteps + target.chargedSteps + 8,
      max candidateCheckFrameWords (candidateCheckDiagonalFrameNeed first target),
      first.originalReads + target.originalReads⟩
  else
    let second := evalLMExecute Q he hstrict params j
    let target := activeCoefficientExecute Q he hstrict s(i, j)
    let product := first.value.1 * second.value.2 + second.value.1 * first.value.2
    let good := decide (product = target.value)
    ⟨all && good, first.chargedSteps + second.chargedSteps +
      target.chargedSteps + 8,
      max candidateCheckFrameWords (candidateCheckCrossFrameNeed first second target),
      first.originalReads + second.originalReads + target.originalReads⟩

theorem candidateCheckUpdate_frame_fit {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) (all : Bool) (i j : Fin n) :
    (candidateCheckUpdate Q he hstrict params all i j).extraWords ≤
      candidateCheckFrameWords := by
  by_cases heq : i = j
  · subst j
    let first := evalLMExecute Q he hstrict params i
    let target := activeCoefficientExecute Q he hstrict s(i, i)
    have hfirst : first.peakAuxWords ≤ 20 := by
      simpa [first] using (evalLMExecute_contract Q he hstrict params i).2.2.2
    have htarget : target.peakAuxWords ≤ 2 := by
      simp [target, activeCoefficientExecute]
    have hfit := candidateCheckDiagonalFrameNeed_le_reserved first target hfirst htarget
    simp [candidateCheckUpdate, first, target, hfit]
  · let first := evalLMExecute Q he hstrict params i
    let second := evalLMExecute Q he hstrict params j
    let target := activeCoefficientExecute Q he hstrict s(i, j)
    have hfirst : first.peakAuxWords ≤ 20 := by
      simpa [first] using (evalLMExecute_contract Q he hstrict params i).2.2.2
    have hsecond : second.peakAuxWords ≤ 20 := by
      simpa [second] using (evalLMExecute_contract Q he hstrict params j).2.2.2
    have htarget : target.peakAuxWords ≤ 2 := by
      simp [target, activeCoefficientExecute]
    have hfit := candidateCheckCrossFrameNeed_le_reserved first second target
      hfirst hsecond htarget
    simp [candidateCheckUpdate, heq, first, second, target, hfit]

def candidateCheckDenote {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (params : CandidateBranch n (w - e))
    (all : Bool) (i j : Fin n) : Bool :=
  all && decide (formalProduct (evalLMLeft Q he params) (evalLMRight Q he params)
    s(i, j) = activeFormAt Q e he s(i, j))

theorem candidateCheckUpdate_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) (all : Bool) (i j : Fin n)
    (_hij : i.val ≤ j.val) :
    let run := candidateCheckUpdate Q he hstrict params all i j
    run.value = candidateCheckDenote Q he params all i j ∧
      run.steps ≤ 126 ∧ run.extraWords ≤ 40 ∧ run.reads ≤ 11 := by
  have hfirst := evalLMExecute_contract Q he hstrict params i
  have htarget := activeCoefficientExecute_contract Q he hstrict s(i, j)
  by_cases heq : i = j
  · subst j
    have hfirst' := hfirst.1
    have htarget' := htarget.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [candidateCheckUpdate, candidateCheckDenote, evalLMLeft,
        evalLMRight, formalProduct_apply, hfirst', htarget']
    · simp [candidateCheckUpdate]
      have hs := hfirst.2.1
      have ht := htarget.2.1
      omega
    · exact candidateCheckUpdate_frame_fit Q he hstrict params all i i
    · simp [candidateCheckUpdate]
      have hr := hfirst.2.2.1
      have ht := htarget.2.2.1
      omega
  · have hsecond := evalLMExecute_contract Q he hstrict params j
    have hfirst' := hfirst.1
    have hsecond' := hsecond.1
    have htarget' := htarget.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [candidateCheckUpdate, candidateCheckDenote, evalLMLeft,
        evalLMRight, formalProduct_apply, heq, hfirst', hsecond', htarget']
    · simp [candidateCheckUpdate, heq]
      have hs := hfirst.2.1
      have hs' := hsecond.2.1
      have ht := htarget.2.1
      omega
    · exact candidateCheckUpdate_frame_fit Q he hstrict params all i j
    · simp [candidateCheckUpdate, heq]
      have hr := hfirst.2.2.1
      have hr' := hsecond.2.2.1
      have ht := htarget.2.2.1
      omega

/-- A diagonal verifier callback uses one evaluator and one coefficient
access: 69 charged steps, six original reads, and a frame fitting its
40-word reservation. This is the diagonal specialization of the general
callback execution, not a detached estimate. -/
theorem candidateCheckDiagonalUpdate_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) (all : Bool) (i : Fin n) :
    let run := candidateCheckUpdate Q he hstrict params all i i
    run.steps ≤ 69 ∧ run.extraWords ≤ candidateCheckFrameWords ∧
      run.reads ≤ 6 := by
  let first := evalLMExecute Q he hstrict params i
  let target := activeCoefficientExecute Q he hstrict s(i, i)
  have hfirst := evalLMExecute_contract Q he hstrict params i
  have htarget := activeCoefficientExecute_contract Q he hstrict s(i, i)
  have hframe := candidateCheckUpdate_frame_fit Q he hstrict params all i i
  simp only [candidateCheckUpdate]
  change first.chargedSteps + target.chargedSteps + 8 ≤ 69 ∧
    max candidateCheckFrameWords (candidateCheckDiagonalFrameNeed first target) ≤
      candidateCheckFrameWords ∧ first.originalReads + target.originalReads ≤ 6
  have hfirstSteps : first.chargedSteps ≤ 57 := by simpa [first] using hfirst.2.1
  have hfirstReads : first.originalReads ≤ 5 := by simpa [first] using hfirst.2.2.1
  have htargetSteps : target.chargedSteps = 4 := by
    simpa [target] using htarget.2.1
  have htargetReads : target.originalReads = 1 := by
    simpa [target] using htarget.2.2.1
  refine ⟨by omega, ?_, by omega⟩
  simpa [candidateCheckUpdate, first, target] using hframe

theorem candidateCheckUpdate_bound_spec {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) :
    TriangleUpdateBoundSpec (candidateCheckUpdate Q he hstrict params)
      (candidateCheckDenote Q he params) (fun _ => True) (fun _ => 1)
      1 40 126 11 := by
  constructor
  · intro a ha
    omega
  · intro a i j ha hij
    have h := candidateCheckUpdate_contract Q he hstrict params a i j hij
    rcases h with ⟨hv, hs, hb, hr⟩
    exact ⟨hv, trivial, hs, hb⟩
  · intro a i j ha hij
    exact (candidateCheckUpdate_contract Q he hstrict params a i j hij).2.2.2

def candidateCheckExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (params : CandidateBranch n (w - e)) :
    TriangleRun Bool :=
  triangleExecute (candidateCheckUpdate Q he hstrict params) (fun _ => 1) true

theorem candidateCheckExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) :
    let run := candidateCheckExecute Q he hstrict params
    run.value = candidateCheck (activeFormAt Q e he)
        (evalLMLeft Q he params) (evalLMRight Q he params) ∧
      run.steps ≤ 6 + 11 * n + 131 * triangular n ∧
      run.peak ≤ 47 ∧ run.reads ≤ 11 * triangular n ∧
      run.updates = triangular n := by
  have h := triangleExecute_bound_spec
    (candidateCheckUpdate_bound_spec Q he hstrict params) true trivial
  rcases h with ⟨hv, _, hs, hp, hr, hu⟩
  refine ⟨?_, ?_, ?_, hr, hu⟩
  · change (triangleExecute (candidateCheckUpdate Q he hstrict params)
      (fun _ => 1) true).value =
      triangleFold (candidateCheckDenote Q he params) true
    exact hv
  · change (triangleExecute (candidateCheckUpdate Q he hstrict params)
      (fun _ => 1) true).steps ≤ 6 + 11 * n + 131 * triangular n
    omega
  · change (triangleExecute (candidateCheckUpdate Q he hstrict params)
      (fun _ => 1) true).peak ≤ 47
    omega

def candidateEmitValue {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (_hstrict : e < w) (params : CandidateBranch n (w - e))
    (k : Fin n) : Rw w × Rw w :=
  (scaleLift he (evalLM (activeFormAt Q e he) params k).1,
   reprLift (Nat.sub_le w e) (evalLM (activeFormAt Q e he) params k).2)

/-- Expected output prefix after processing indices `k-1` down through zero.
The list is the emitted output itself; it is excluded from auxiliary storage. -/
def candidateEmitPrefix {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (params : CandidateBranch n (w - e)) :
    (k : ℕ) → k ≤ n → List (Rw w × Rw w) → List (Rw w × Rw w)
  | 0, _, out => out
  | k + 1, hk, out =>
      candidateEmitPrefix Q he hstrict params k (by omega)
        (candidateEmitValue Q he hstrict params ⟨k, by omega⟩ :: out)
termination_by k _ _ => k

/-- Denotational ordered sequence of output pairs through coordinate `k-1`. -/
def candidateEmitExpected {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (params : CandidateBranch n (w - e)) :
    (k : ℕ) → k ≤ n → List (Rw w × Rw w)
  | 0, _ => []
  | k + 1, hk =>
      candidateEmitExpected Q he hstrict params k (by omega) ++
        [candidateEmitValue Q he hstrict params ⟨k, by omega⟩]
termination_by k _ => k

private theorem candidateEmitPrefix_eq_expected_append {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) :
    ∀ (k : ℕ) (hk : k ≤ n) (out : List (Rw w × Rw w)),
      candidateEmitPrefix Q he hstrict params k hk out =
        candidateEmitExpected Q he hstrict params k hk ++ out := by
  intro k
  induction k with
  | zero => intro hk out; simp [candidateEmitPrefix, candidateEmitExpected]
  | succ k ih =>
      intro hk out
      simp only [candidateEmitPrefix, candidateEmitExpected]
      rw [ih (by omega) (candidateEmitValue Q he hstrict params ⟨k, by omega⟩ :: out)]
      simp [List.append_assoc]

structure CandidateEmitRun (n w : ℕ) where
  /-- Final output payload, not auxiliary scratch. -/
  outputs : List (Rw w × Rw w)
  /-- Remaining fields are ghost execution analysis, not loop state. -/
  chargedSteps : ℕ
  peakAuxWords : ℕ
  originalReads : ℕ
  writes : ℕ
  iterations : ℕ

def candidateEmitControlWords : ℕ := 6
def candidateEmitContextWords : ℕ := 8
def candidateEmitFrameWords : ℕ := 38

/-- Peak required by one emission iteration. The evaluator's scratch, retained
pair during the left lift, retained pair plus left result during the right
lift, and the final four-value output/return overlap are all included. -/
def candidateEmitFrameNeed {α β γ : Type}
    (eval : CandidateLocalRun α) (left : CandidateLocalRun β)
    (right : CandidateLocalRun γ) : ℕ :=
  candidateEmitControlWords + candidateEmitContextWords +
    max eval.peakAuxWords
      (max (2 + left.peakAuxWords) (max (3 + right.peakAuxWords) 4)) + 4

theorem candidateEmitFrameNeed_le_reserved {α β γ : Type}
    (eval : CandidateLocalRun α) (left : CandidateLocalRun β)
    (right : CandidateLocalRun γ)
    (heval : eval.peakAuxWords ≤ 20) (hleft : left.peakAuxWords ≤ 2)
    (hright : right.peakAuxWords ≤ 1) :
    candidateEmitFrameNeed eval left right ≤ candidateEmitFrameWords := by
  have hstage : max eval.peakAuxWords
      (max (2 + left.peakAuxWords) (max (3 + right.peakAuxWords) 4)) ≤ 20 := by
    simp only [max_le_iff]
    omega
  simp only [candidateEmitFrameNeed, candidateEmitControlWords,
    candidateEmitContextWords, candidateEmitFrameWords]
  omega

def candidateEmitTransition {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (params : CandidateBranch n (w - e))
    (k : ℕ) (hk : k < n) (s : CandidateEmitRun n w) : CandidateEmitRun n w :=
  let idx : Fin n := ⟨k, hk⟩
  let eval := evalLMExecute Q he hstrict params idx
  let left := scaleLiftExecute he hstrict eval.value.1
  let right := reprLiftExecute (Nat.sub_le w e) eval.value.2
  ⟨(left.value, right.value) :: s.outputs,
    s.chargedSteps + 5 + eval.chargedSteps + left.chargedSteps + right.chargedSteps,
    max s.peakAuxWords (max candidateEmitFrameWords
      (candidateEmitFrameNeed eval left right)), s.originalReads + eval.originalReads,
    s.writes + 2, s.iterations + 1⟩

theorem candidateEmitTransition_frame_fit {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) (k : Fin n) :
    let eval := evalLMExecute Q he hstrict params k
    let left := scaleLiftExecute he hstrict eval.value.1
    let right := reprLiftExecute (Nat.sub_le w e) eval.value.2
    candidateEmitFrameNeed eval left right ≤ candidateEmitFrameWords := by
  let eval := evalLMExecute Q he hstrict params k
  let left := scaleLiftExecute he hstrict eval.value.1
  let right := reprLiftExecute (Nat.sub_le w e) eval.value.2
  have heval := evalLMExecute_contract Q he hstrict params k
  have hleft := scaleLiftExecute_contract he hstrict eval.value.1
  have hright := reprLiftExecute_contract (Nat.sub_le w e) eval.value.2
  have hevalPeak : eval.peakAuxWords ≤ 20 := by
    simpa [eval] using heval.2.2.2
  have hleftPeak : left.peakAuxWords ≤ 2 := by
    simpa [left] using hleft.2.2.2
  have hrightPeak : right.peakAuxWords ≤ 1 := by
    simpa [right] using hright.2.2.2
  exact candidateEmitFrameNeed_le_reserved eval left right
    hevalPeak hleftPeak hrightPeak

/-- Every emitter counter is bounded by the input dimension and therefore fits
in the same logarithmic control-word bound as the triangular traversal. -/
theorem candidateEmit_control_word_bound {n k : ℕ} (hk : k ≤ n) :
    k < 2 ^ Nat.clog 2 (n + 1) :=
  triangle_control_word_bound hk

/-- Tail-recursive emission loop. It visits indices in descending order and
prepends each completed pair, so the final output is in ascending coordinate
order. It runs only local coefficient/branch evaluation and lift primitives.
Each pair is written to the final payload in two unit-cost output writes. The
38-word phase frame reserves six index/program slots, eight branch/context
words, 20 evaluator temporaries, and four live returned/output values. -/
def candidateEmitLoop {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (params : CandidateBranch n (w - e)) :
    (k : ℕ) → k ≤ n → CandidateEmitRun n w → CandidateEmitRun n w
  | 0, _, s =>
      ⟨s.outputs, s.chargedSteps + 2, max s.peakAuxWords 38,
        s.originalReads, s.writes, s.iterations⟩
  | k + 1, hk, s =>
      candidateEmitLoop Q he hstrict params k (by omega)
        (candidateEmitTransition Q he hstrict params k (by omega) s)
termination_by k _ _ => k

/-- Initialize bounded control state. The list is the final emitted output;
its storage is outside the auxiliary-word measure. -/
def candidateEmitExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (params : CandidateBranch n (w - e)) :
    CandidateEmitRun n w :=
  candidateEmitLoop Q he hstrict params n (Nat.le_refl n) ⟨[], 3, 5, 0, 0, 0⟩

private theorem candidateEmitPrefix_length {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) :
    ∀ (k : ℕ) (hk : k ≤ n) (out : List (Rw w × Rw w)),
      (candidateEmitPrefix Q he hstrict params k hk out).length = k + out.length := by
  intro k
  induction k with
  | zero => intro hk out; simp [candidateEmitPrefix]
  | succ k ih =>
      intro hk out
      simp only [candidateEmitPrefix]
      rw [ih (by omega) (candidateEmitValue Q he hstrict params ⟨k, by omega⟩ :: out)]
      simp only [List.length_cons]
      omega

private theorem candidateEmitLoop_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) :
    ∀ (k : ℕ) (hk : k ≤ n) (s : CandidateEmitRun n w),
    let t := candidateEmitLoop Q he hstrict params k hk s
    t.outputs = candidateEmitPrefix Q he hstrict params k hk s.outputs ∧
      t.chargedSteps ≤ s.chargedSteps + 2 + 65 * k ∧
      t.peakAuxWords ≤ max s.peakAuxWords 38 ∧
      t.originalReads ≤ s.originalReads + 5 * k ∧
      t.writes = s.writes + 2 * k ∧ t.iterations = s.iterations + k := by
  intro k
  induction k with
  | zero =>
      intro hk s
      simp [candidateEmitLoop, candidateEmitPrefix]
  | succ k ih =>
      intro hk s
      let idx : Fin n := ⟨k, by omega⟩
      let eval := evalLMExecute Q he hstrict params idx
      let left := scaleLiftExecute he hstrict eval.value.1
      let right := reprLiftExecute (Nat.sub_le w e) eval.value.2
      let next := candidateEmitTransition Q he hstrict params k (by omega) s
      have heval := evalLMExecute_contract Q he hstrict params idx
      have hleft := scaleLiftExecute_contract he hstrict eval.value.1
      have hright := reprLiftExecute_contract (Nat.sub_le w e) eval.value.2
      have hfirstValue : eval.value.1 = (evalLM (activeFormAt Q e he) params idx).1 :=
        congrArg Prod.fst heval.1
      have hsecondValue : eval.value.2 = (evalLM (activeFormAt Q e he) params idx).2 :=
        congrArg Prod.snd heval.1
      have hframe : candidateEmitFrameNeed eval left right ≤ candidateEmitFrameWords := by
        simpa [eval, left, right] using
          (candidateEmitTransition_frame_fit Q he hstrict params idx)
      have hpair : (left.value, right.value) =
          candidateEmitValue Q he hstrict params idx := by
        apply Prod.ext
        · dsimp [left, candidateEmitValue]
          rw [hleft.1, hfirstValue]
        · dsimp [right, candidateEmitValue]
          rw [hright.1, hsecondValue]
      have hidxEq : idx = (⟨k, by omega⟩ : Fin n) := Fin.ext rfl
      have ht := ih (by omega) next
      rw [candidateEmitLoop]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ht.1]
        have hnextOut : next.outputs = (left.value, right.value) :: s.outputs := by
          simp [next, candidateEmitTransition, idx, eval, left, right]
        rw [hnextOut, hpair]
        rw [hidxEq]
        simp only [candidateEmitPrefix]
      · have hevalSteps := heval.2.1
        have hevalSteps' : eval.chargedSteps ≤ 57 := by
          simpa [eval] using hevalSteps
        have hleftSteps : left.chargedSteps = 2 := by
          simpa [left] using hleft.2.1
        have hrightSteps : right.chargedSteps = 1 := by
          simpa [right] using hright.2.1
        have htailSteps := ht.2.1
        calc
          (candidateEmitLoop Q he hstrict params k (by omega) next).chargedSteps ≤
              next.chargedSteps + 2 + 65 * k := htailSteps
          _ = s.chargedSteps + 5 + eval.chargedSteps +
              left.chargedSteps + right.chargedSteps + 2 + 65 * k := by
                simp [next, candidateEmitTransition, idx, eval, left, right]
          _ ≤ s.chargedSteps + 2 + 65 * (k + 1) := by
                rw [Nat.mul_succ]
                omega
      · have htailPeak := ht.2.2.1
        have hnextPeak : next.peakAuxWords = max s.peakAuxWords 38 := by
          change max s.peakAuxWords
            (max candidateEmitFrameWords (candidateEmitFrameNeed eval left right)) =
            max s.peakAuxWords 38
          rw [Nat.max_eq_left hframe]
          rfl
        calc
          (candidateEmitLoop Q he hstrict params k (by omega) next).peakAuxWords ≤
              max next.peakAuxWords 38 := htailPeak
          _ = max s.peakAuxWords 38 := by
                simp [hnextPeak]
      · have hevalReads := heval.2.2.1
        have hevalReads' : eval.originalReads ≤ 5 := by
          simpa [eval] using hevalReads
        have htailReads := ht.2.2.2.1
        calc
          (candidateEmitLoop Q he hstrict params k (by omega) next).originalReads ≤
              next.originalReads + 5 * k := htailReads
          _ = s.originalReads + eval.originalReads + 5 * k := by
                simp [next, candidateEmitTransition, eval]
                rw [hidxEq]
          _ ≤ s.originalReads + 5 * (k + 1) := by
                rw [Nat.mul_succ]
                omega
      · have htailWrites := ht.2.2.2.2.1
        have hnextWrites : next.writes = s.writes + 2 := by rfl
        calc
          (candidateEmitLoop Q he hstrict params k (by omega) next).writes =
              next.writes + 2 * k := htailWrites
          _ = s.writes + 2 * (k + 1) := by
                rw [hnextWrites, Nat.mul_succ]
                omega
      · have htailIterations := ht.2.2.2.2.2
        have hnextIterations : next.iterations = s.iterations + 1 := by rfl
        calc
          (candidateEmitLoop Q he hstrict params k (by omega) next).iterations =
              next.iterations + k := htailIterations
          _ = s.iterations + (k + 1) := by
                rw [hnextIterations]
                omega

theorem candidateEmitExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) :
    let run := candidateEmitExecute Q he hstrict params
    run.outputs = candidateEmitPrefix Q he hstrict params n (Nat.le_refl n) [] ∧
      run.chargedSteps ≤ 5 + 65 * n ∧ run.peakAuxWords ≤ 38 ∧
      run.originalReads ≤ 5 * n ∧ run.writes = 2 * n ∧ run.iterations = n := by
  have h := candidateEmitLoop_contract Q he hstrict params n (Nat.le_refl n)
    ⟨[], 3, 5, 0, 0, 0⟩
  simpa [candidateEmitExecute] using h

theorem candidateEmitExecute_expected {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) :
    (candidateEmitExecute Q he hstrict params).outputs =
      candidateEmitExpected Q he hstrict params n (Nat.le_refl n) := by
  rw [(candidateEmitExecute_contract Q he hstrict params).1]
  rw [candidateEmitPrefix_eq_expected_append]
  simp

theorem candidateEmitExecute_outputLength {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) :
    (candidateEmitExecute Q he hstrict params).outputs.length = n := by
  rw [(candidateEmitExecute_contract Q he hstrict params).1]
  simpa using candidateEmitPrefix_length Q he hstrict params n (Nat.le_refl n) []

/-- Resource and result record for one candidate phase. The emitted list is
the final output payload and is not counted as auxiliary storage. All numeric
resource observations are ghost analysis metadata, not operational counters. -/
structure CandidatePhaseRun (n w : ℕ) where
  accepted : Bool
  outputs : List (Rw w × Rw w)
  chargedSteps : ℕ
  peakAuxWords : ℕ
  originalReads : ℕ
  outputWrites : ℕ
  triangleChecks : ℕ
  outputIterations : ℕ

/-- Run the triangular verifier once and emit coordinates only on success.
The checker and emitter share `params`; the aggregate remains immutable input
and no intermediate factor vectors are built. -/
def candidatePhaseExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (params : CandidateBranch n (w - e)) :
    CandidatePhaseRun n w :=
  let check := candidateCheckExecute Q he hstrict params
  if check.value then
    let emit := candidateEmitExecute Q he hstrict params
    ⟨true, emit.outputs, check.steps + 2 + emit.chargedSteps,
      max check.peak (emit.peakAuxWords + 1),
      check.reads + emit.originalReads, emit.writes, check.updates,
      emit.iterations⟩
  else
    ⟨false, [], check.steps + 2, check.peak, check.reads, 0,
      check.updates, 0⟩

theorem candidatePhaseExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) :
    let check := candidateCheckExecute Q he hstrict params
    let run := candidatePhaseExecute Q he hstrict params
    run.accepted = check.value ∧
      run.outputs = (if check.value then
        candidateEmitExpected Q he hstrict params n (Nat.le_refl n) else []) ∧
      run.chargedSteps ≤ 13 + 76 * n + 131 * triangular n ∧
      run.peakAuxWords ≤ 47 ∧
      run.originalReads ≤ 5 * n + 11 * triangular n ∧
      run.outputWrites = (if check.value then 2 * n else 0) ∧
      run.triangleChecks = triangular n ∧
      run.outputIterations = (if check.value then n else 0) := by
  let check := candidateCheckExecute Q he hstrict params
  let emit := candidateEmitExecute Q he hstrict params
  rcases candidateCheckExecute_contract Q he hstrict params with
    ⟨hcheckValue, hcheckSteps, hcheckPeak, hcheckReads, hcheckUpdates⟩
  rcases candidateEmitExecute_contract Q he hstrict params with
    ⟨_hEmitPrefix, hEmitSteps, hEmitPeak, hEmitReads, hEmitWrites, hEmitIterations⟩
  have hcheckSteps' : check.steps ≤ 6 + 11 * n + 131 * triangular n := by
    simpa [check] using hcheckSteps
  have hcheckPeak' : check.peak ≤ 47 := by simpa [check] using hcheckPeak
  have hcheckReads' : check.reads ≤ 11 * triangular n := by
    simpa [check] using hcheckReads
  have hcheckUpdates' : check.updates = triangular n := by
    simpa [check] using hcheckUpdates
  have hEmitSteps' : emit.chargedSteps ≤ 5 + 65 * n := by
    simpa [emit] using hEmitSteps
  have hEmitPeak' : emit.peakAuxWords ≤ 38 := by
    simpa [emit] using hEmitPeak
  have hEmitReads' : emit.originalReads ≤ 5 * n := by
    simpa [emit] using hEmitReads
  have hEmitWrites' : emit.writes = 2 * n := by
    simpa [emit] using hEmitWrites
  have hEmitIterations' : emit.iterations = n := by
    simpa [emit] using hEmitIterations
  have hEmitOutputs' : emit.outputs =
      candidateEmitExpected Q he hstrict params n (Nat.le_refl n) := by
    simpa [emit] using candidateEmitExecute_expected Q he hstrict params
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : check.value <;> simp [candidatePhaseExecute, check, h]
  · by_cases h : check.value
    · simpa [candidatePhaseExecute, check, h] using hEmitOutputs'
    · simp [candidatePhaseExecute, check, h]
  · by_cases h : check.value
    · simp [candidatePhaseExecute, check, h]
      omega
    · simp [candidatePhaseExecute, check, h]
      omega
  · by_cases h : check.value
    · simp [candidatePhaseExecute, check, h]
      exact ⟨hcheckPeak', by omega⟩
    · simpa [candidatePhaseExecute, check, h] using hcheckPeak'
  · by_cases h : check.value
    · simp [candidatePhaseExecute, check, h]
      omega
    · simp [candidatePhaseExecute, check, h]
      omega
  · by_cases h : check.value
    · simpa [candidatePhaseExecute, check, h] using hEmitWrites'
    · simp [candidatePhaseExecute, check, h]
  · by_cases h : check.value
    · simpa [candidatePhaseExecute, check, h] using hcheckUpdates'
    · simpa [candidatePhaseExecute, check, h] using hcheckUpdates'
  · by_cases h : check.value
    · simpa [candidatePhaseExecute, check, h] using hEmitIterations'
    · simp [candidatePhaseExecute, check, h]

/-- The successful continuation of the reference solver has exactly the
pointwise factors produced by candidate emission. This isolates the changed
execution path from the existing branch-selection/Newton proofs. -/
theorem factorRankOne_candidateContinue {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    (hcontent : formContent Q ≠ w)
    (params : CandidateBranch n (w - formContent Q))
    (hparams : computeParamsAt Q (formContent Q) (formContent_le_width Q) = some params)
    (haccepted : (candidatePhaseExecute Q (formContent_le_width Q)
      (by have hc := formContent_le_width Q; omega) params).accepted = true) :
    factorRankOne? hn hw Q = some
      ((fun k => (candidateEmitValue Q (formContent_le_width Q)
          (by have hc := formContent_le_width Q; omega) params k).1),
       (fun k => (candidateEmitValue Q (formContent_le_width Q)
          (by have hc := formContent_le_width Q; omega) params k).2)) := by
  have hstrict : formContent Q < w := by
    have hc := formContent_le_width Q
    omega
  have hphase := candidatePhaseExecute_contract Q (formContent_le_width Q) hstrict params
  have hcheckAccepted :
      (candidateCheckExecute Q (formContent_le_width Q) hstrict params).value = true :=
    hphase.1.symm.trans haccepted
  have hcheckValue : candidateCheck
      (activeFormAt Q (formContent Q) (formContent_le_width Q))
      (evalLMLeft Q (formContent_le_width Q) params)
      (evalLMRight Q (formContent_le_width Q) params) = true :=
    (candidateCheckExecute_contract Q
      (formContent_le_width Q) hstrict params).1.symm.trans hcheckAccepted
  have hcheckValueInline : candidateCheck
      (activeFormAt Q (formContent Q) (formContent_le_width Q))
      (fun k => (evalLM (activeFormAt Q (formContent Q)
        (formContent_le_width Q)) params k).1)
      (fun k => (evalLM (activeFormAt Q (formContent Q)
        (formContent_le_width Q)) params k).2) = true := by
    change candidateCheck
      (activeFormAt Q (formContent Q) (formContent_le_width Q))
      (evalLMLeft Q (formContent_le_width Q) params)
      (evalLMRight Q (formContent_le_width Q) params) = true
    exact hcheckValue
  simp [factorRankOne?, hcontent, hparams, hcheckValueInline, candidateEmitValue]

theorem factorRankOne_candidateReject {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    (hcontent : formContent Q ≠ w)
    (params : CandidateBranch n (w - formContent Q))
    (hparams : computeParamsAt Q (formContent Q) (formContent_le_width Q) = some params)
    (hreject : (candidatePhaseExecute Q (formContent_le_width Q)
      (by have hc := formContent_le_width Q; omega) params).accepted = false) :
    factorRankOne? hn hw Q = none := by
  have hstrict : formContent Q < w := by
    have hc := formContent_le_width Q
    omega
  have hphase := candidatePhaseExecute_contract Q (formContent_le_width Q) hstrict params
  have hcheckReject :
      (candidateCheckExecute Q (formContent_le_width Q) hstrict params).value = false :=
    hphase.1.symm.trans hreject
  have hcheckValue : candidateCheck
      (activeFormAt Q (formContent Q) (formContent_le_width Q))
      (evalLMLeft Q (formContent_le_width Q) params)
      (evalLMRight Q (formContent_le_width Q) params) = false :=
    (candidateCheckExecute_contract Q
      (formContent_le_width Q) hstrict params).1.symm.trans hcheckReject
  have hcheckValueInline : candidateCheck
      (activeFormAt Q (formContent Q) (formContent_le_width Q))
      (fun k => (evalLM (activeFormAt Q (formContent Q)
        (formContent_le_width Q)) params k).1)
      (fun k => (evalLM (activeFormAt Q (formContent Q)
        (formContent_le_width Q)) params k).2) = false := by
    change candidateCheck
      (activeFormAt Q (formContent Q) (formContent_le_width Q))
      (evalLMLeft Q (formContent_le_width Q) params)
      (evalLMRight Q (formContent_le_width Q) params) = false
    exact hcheckValue
  simp [factorRankOne?, hcontent, hparams, hcheckValueInline]

/-- Bridge the emitted phase payload to the existing successful solver
continuation. The first conjunct preserves the factor functions exactly; the
second records the eagerly emitted pairs in coordinate order. -/
theorem factorRankOne_candidatePhase_bridge {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    (hcontent : formContent Q ≠ w)
    (params : CandidateBranch n (w - formContent Q))
    (hparams : computeParamsAt Q (formContent Q) (formContent_le_width Q) = some params)
    (haccepted : (candidatePhaseExecute Q (formContent_le_width Q)
      (by have hc := formContent_le_width Q; omega) params).accepted = true) :
    factorRankOne? hn hw Q = some
      ((fun k => (candidateEmitValue Q (formContent_le_width Q)
          (by have hc := formContent_le_width Q; omega) params k).1),
       (fun k => (candidateEmitValue Q (formContent_le_width Q)
          (by have hc := formContent_le_width Q; omega) params k).2)) ∧
    (candidatePhaseExecute Q (formContent_le_width Q)
      (by have hc := formContent_le_width Q; omega) params).outputs =
        candidateEmitExpected Q (formContent_le_width Q)
          (by have hc := formContent_le_width Q; omega) params n (Nat.le_refl n) := by
  have hstrict : formContent Q < w := by
    have hc := formContent_le_width Q
    omega
  have hfactor := factorRankOne_candidateContinue
    hn hw Q hcontent params hparams haccepted
  rcases candidatePhaseExecute_contract Q (formContent_le_width Q) hstrict params with
    ⟨hacceptedEq, houtputs, _hsteps, _hpeak, _hreads, _hwrites, _hchecks, _hiters⟩
  have hcheck : (candidateCheckExecute Q (formContent_le_width Q) hstrict params).value = true :=
    hacceptedEq.symm.trans haccepted
  refine ⟨hfactor, ?_⟩
  simpa [hcheck] using houtputs

end Dyadic.RankOne
