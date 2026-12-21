module

public import Dyadic.RankOne.CandidateExecution
public import Dyadic.RankOne.DiagonalContentExecution
public import Dyadic.RankOne.DiagonalPivotExecution

@[expose] public section

namespace Dyadic.RankOne

/-- Charged access to one coefficient of the active view. The value and all
resource observations come from `activeCoefficientExecute` on the immutable
original form. -/
def activeViewCoefficientExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (p : CoefficientIndex n) :
    CandidateLocalRun (Rw (w - e)) :=
  activeCoefficientExecute Q he hstrict p

theorem activeViewCoefficientExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (p : CoefficientIndex n) :
    let run := activeViewCoefficientExecute Q he hstrict p
    run.value = activeFormAt Q e he p ∧ run.chargedSteps = 4 ∧
      run.originalReads = 1 ∧ run.peakAuxWords ≤ 2 := by
  exact activeCoefficientExecute_contract Q he hstrict p

/-- Charged access to one square-target coefficient. This expands the target
from original `Q` coefficients through the existing local schedule. -/
def squareTargetViewCoefficientExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (pivot a b : Fin n) :
    CandidateLocalRun (Rw (w - e)) :=
  squareTargetCoefficientExecute Q he hstrict pivot a b

theorem squareTargetViewCoefficientExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (pivot a b : Fin n) :
    let run := squareTargetViewCoefficientExecute Q he hstrict pivot a b
    run.value = squareTarget (activeFormAt Q e he) pivot s(a, b) ∧
      run.chargedSteps ≤ 30 ∧ run.originalReads = 4 ∧
      run.peakAuxWords ≤ 10 := by
  exact squareTargetCoefficientExecute_contract Q he hstrict pivot a b

def firstOddCrossViewPredicate {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (i j : Fin n) : Bool :=
  decide (i ≠ j ∧ (activeFormAt Q e he s(i, j)).val % 2 = 1)

def firstOddCrossViewDenote {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (a : Option (Fin n × Fin n)) (i j : Fin n) :
    Option (Fin n × Fin n) :=
  triangleFindStep (firstOddCrossViewPredicate Q he) a i j

/-- One triangular visit for odd-cross selection. A diagonal coordinate is
skipped, and after the first hit the accumulator is retained without further
reads. On an unhit cross coordinate, the actual active-view access is followed
by its low-bit test and option update. Schedules, excluding the row-loop
charge of `triangleRunRow` (check, branch, increment, decrement, handoff):
retained hit `3` (accumulator-tag inspection, retain/write, return); diagonal
skip `4` (tag inspection, `i = j` test, retain/write, return); tested cross
`access + 5` (tag inspection, `i = j` test, representative `% 2`, comparison
to `1`, select/construct the option). -/
def firstOddCrossViewUpdate {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (a : Option (Fin n × Fin n))
    (i j : Fin n) : TriangleUpdate (Option (Fin n × Fin n)) :=
  match a with
  | some ij => ⟨some ij, 3, 6, 0⟩
  | none =>
      if i = j then ⟨none, 4, 6, 0⟩ else
        let access := activeViewCoefficientExecute Q he hstrict s(i, j)
        ⟨if access.value.val % 2 = 1 then some (i, j) else none,
          access.chargedSteps + 5, 6 + access.peakAuxWords,
          access.originalReads⟩

def firstOddCrossViewAccumulatorWords : ℕ := 3
def firstOddCrossViewCallbackContextWords : ℕ := 6
def firstOddCrossViewFrameWords : ℕ := 8

/-- The six context words are the retained optional pair (3, including its
tag), the candidate pair `(i, j)` (2), and the parity temporary (1). Together
with the active access peak they fit the eight-word callback frame. -/
theorem firstOddCrossViewFrame_fit {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (i j : Fin n) :
    firstOddCrossViewCallbackContextWords +
      (activeViewCoefficientExecute Q he hstrict s(i, j)).peakAuxWords ≤
        firstOddCrossViewFrameWords := by
  have h := activeViewCoefficientExecute_contract Q he hstrict s(i, j)
  dsimp [firstOddCrossViewCallbackContextWords, firstOddCrossViewFrameWords]
  omega

theorem firstOddCrossViewUpdate_bound_spec {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w) :
    TriangleUpdateBoundSpec (firstOddCrossViewUpdate Q he hstrict)
      (firstOddCrossViewDenote Q he) (fun _ => True)
      (fun _ => firstOddCrossViewAccumulatorWords)
      firstOddCrossViewAccumulatorWords firstOddCrossViewFrameWords 9 1 := by
  constructor
  · intro a _
    decide
  · intro a i j _ hij
    cases a with
    | some ij =>
        simp [firstOddCrossViewUpdate, firstOddCrossViewDenote, triangleFindStep,
          firstOddCrossViewFrameWords]
    | none =>
        by_cases heq : i = j
        · subst j
          simp [firstOddCrossViewUpdate, firstOddCrossViewDenote, triangleFindStep,
            firstOddCrossViewPredicate, firstOddCrossViewFrameWords]
        · let access := activeViewCoefficientExecute Q he hstrict s(i, j)
          have haccess := activeViewCoefficientExecute_contract Q he hstrict s(i, j)
          have hframe := firstOddCrossViewFrame_fit Q he hstrict i j
          have hframe' : 6 + access.peakAuxWords ≤ 8 := by
            simpa [firstOddCrossViewCallbackContextWords,
              firstOddCrossViewFrameWords, access] using hframe
          simp only [firstOddCrossViewUpdate, heq, ↓reduceIte]
          change (if access.value.val % 2 = 1 then some (i, j) else none) =
              firstOddCrossViewDenote Q he none i j ∧ True ∧
                access.chargedSteps + 5 ≤ 9 ∧ 6 + access.peakAuxWords ≤ 8
          refine ⟨?_, trivial, ?_, hframe'⟩
          · rw [haccess.1]
            simp [firstOddCrossViewDenote, triangleFindStep,
              firstOddCrossViewPredicate, heq, hij]
          · have hsteps : access.chargedSteps = 4 := haccess.2.1
            omega
  · intro a i j _ hij
    cases a with
    | some ij => simp [firstOddCrossViewUpdate]
    | none =>
        by_cases heq : i = j
        · simp [firstOddCrossViewUpdate, heq]
        · let access := activeViewCoefficientExecute Q he hstrict s(i, j)
          have hreads : access.originalReads = 1 := by
            simpa [access] using
              (activeViewCoefficientExecute_contract Q he hstrict s(i, j)).2.2.1
          simp [firstOddCrossViewUpdate, heq, access, hreads]

/-- One charged scan for the first odd cross coefficient in traversal order. -/
def firstOddCrossViewExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) :
    TriangleRun (Option (Fin n × Fin n)) :=
  triangleExecute (firstOddCrossViewUpdate Q he hstrict)
    (fun _ => firstOddCrossViewAccumulatorWords) none

theorem firstOddCrossViewExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w) :
    let run := firstOddCrossViewExecute Q he hstrict
    run.value = firstOddCrossFast? (activeFormAt Q e he) ∧
      run.steps ≤ 6 + 11 * n + 14 * triangular n ∧
      run.peak ≤ 17 ∧ run.reads ≤ triangular n ∧
      run.updates = triangular n := by
  have h := triangleExecute_bound_spec
    (firstOddCrossViewUpdate_bound_spec Q he hstrict) none (by trivial)
  refine ⟨?_, h.2.2.1, ?_, ?_, h.2.2.2.2.2⟩
  · change (triangleExecute (firstOddCrossViewUpdate Q he hstrict)
      (fun _ => firstOddCrossViewAccumulatorWords) none).value =
        triangleFold (triangleFindStep (firstOddCrossViewPredicate Q he)) none
    exact h.1
  · exact h.2.2.2.1
  · simpa only [firstOddCrossViewExecute, firstOddCrossViewAccumulatorWords,
      Nat.one_mul] using
      h.2.2.2.2.1

theorem firstOddCrossViewExecute_eq_reference {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (hm : 1 ≤ w - e) :
    (firstOddCrossViewExecute Q he hstrict).value =
      firstOddCross? (activeFormAt Q e he) := by
  calc
    (firstOddCrossViewExecute Q he hstrict).value =
        firstOddCrossFast? (activeFormAt Q e he) :=
          (firstOddCrossViewExecute_contract Q he hstrict).1
    _ = firstOddCross? (activeFormAt Q e he) :=
      firstOddCrossFast_eq hm (activeFormAt Q e he)

/-- Charged odd-diagonal probe. Schedule: the active access (4: read, shift,
divide, cast) plus `3` for the width guard `1 ≤ w - e`, the parity operation
(`% 2`, or the zero-width equality test), and the comparison/decide. The
post-probe first-match selection is charged by `diagonalFindUpdate`. -/
def chargedOddDiagonalViewProbe {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (i : Fin n) : DiagonalProbe :=
  let access := activeViewCoefficientExecute Q he hstrict s(i, i)
  ⟨if 1 ≤ w - e then decide (access.value.val % 2 = 1)
    else decide (access.value = 0),
    access.chargedSteps + 3, 4 + access.peakAuxWords, access.originalReads⟩

def oddDiagonalViewContextWords : ℕ := 5
def oddDiagonalViewCallbackWords : ℕ := 6

theorem chargedOddDiagonalViewProbe_spec {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w) :
    DiagonalProbeSpec (chargedOddDiagonalViewProbe Q he hstrict)
      (oddDiagonalHit (activeFormAt Q e he)) oddDiagonalViewCallbackWords 7 1 := by
  constructor
  intro i
  let P := activeFormAt Q e he
  let access := activeViewCoefficientExecute Q he hstrict s(i, i)
  have ha := activeViewCoefficientExecute_contract Q he hstrict s(i, i)
  have hp := oddDiagonalProbe_spec P
  have hprobe := hp.step i
  change (if 1 ≤ w - e then decide (access.value.val % 2 = 1)
      else decide (access.value = 0)) = oddDiagonalHit P i ∧
    access.chargedSteps + 3 ≤ 7 ∧
    4 + access.peakAuxWords ≤ oddDiagonalViewCallbackWords ∧
    access.originalReads = 1
  rw [ha.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [P, oddDiagonalProbe, oddDiagonalHit] using hprobe.1
  · have hs : access.chargedSteps = 4 := ha.2.1
    omega
  · have hp' : access.peakAuxWords ≤ 2 := ha.2.2.2
    change 4 + access.peakAuxWords ≤ 6
    omega
  · exact ha.2.2.1

def firstOddDiagonalViewExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) : DiagonalRun (Option (Fin n)) :=
  diagonalFindExecute (chargedOddDiagonalViewProbe Q he hstrict)
    oddDiagonalViewContextWords

theorem firstOddDiagonalViewExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w) :
    let run := firstOddDiagonalViewExecute Q he hstrict
    run.value = firstOddDiagonal? (activeFormAt Q e he) ∧
      (∀ i, run.value = some i → oddDiagonalHit (activeFormAt Q e he) i = true ∧
        ∀ j (hji : j < i.val),
          oddDiagonalHit (activeFormAt Q e he) ⟨j, lt_trans hji i.isLt⟩ = false) ∧
      (run.value = none → ∀ i, oddDiagonalHit (activeFormAt Q e he) i = false) ∧
      run.steps ≤ 5 + 14 * n ∧ run.peak ≤ 15 ∧
      run.reads = n ∧ run.updates = n := by
  let P := activeFormAt Q e he
  let hit := oddDiagonalHit P
  have horder := triangleFindDiagonal_eq_diagonalFold hit
  have h := diagonalFindExecute_spec
    (retainedWords := oddDiagonalViewContextWords)
    (chargedOddDiagonalViewProbe_spec Q he hstrict)
  rcases h with ⟨hv, hfirst, hnone, hsteps, hpeak, hreads, hupdates⟩
  refine ⟨?_, hfirst, hnone, ?_, ?_, ?_, hupdates⟩
  · calc
      (firstOddDiagonalViewExecute Q he hstrict).value =
          diagonalFold (diagonalFindStep hit) none := by
            simpa [firstOddDiagonalViewExecute, P] using hv
      _ = triangleFindDiagonal? hit := horder.symm
      _ = firstOddDiagonal? P := rfl
  · simpa [firstOddDiagonalViewExecute, oddDiagonalViewContextWords,
      diagonalFindSelectionSteps] using hsteps
  · simpa [firstOddDiagonalViewExecute, oddDiagonalViewContextWords,
      oddDiagonalViewCallbackWords] using hpeak
  · simpa [firstOddDiagonalViewExecute, oddDiagonalViewContextWords,
      Nat.one_mul] using hreads

theorem firstOddDiagonalViewExecute_eq_fast {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (hm : 1 ≤ w - e) :
    (firstOddDiagonalViewExecute Q he hstrict).value =
      firstOddDiagonalFast? (activeFormAt Q e he) := by
  calc
    (firstOddDiagonalViewExecute Q he hstrict).value =
        firstOddDiagonal? (activeFormAt Q e he) :=
          (firstOddDiagonalViewExecute_contract Q he hstrict).1
    _ = firstOddDiagonalFast? (activeFormAt Q e he) :=
      (firstOddDiagonalFast_eq hm (activeFormAt Q e he)).symm

/-- Charged minimum-diagonal probe. Schedule: the square-target access
(at most 30) plus `16` for the valuation test — width guard (1), `d < m` (1),
`lowBitsZero x d` (4: shift-right, shift-left, equality, decide), `&&` (1),
`d + 1` (1), equality with `m` (1), the second test (at most 5), result
selection (1), and probe return (1). The `d ≥ m` fallback costs at most 12
and is covered. Post-probe selection is charged by `diagonalFindUpdate`. -/
def chargedMinimumDiagonalViewProbe {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (pivot : Fin n) (d : ℕ) (i : Fin n) : DiagonalProbe :=
  let access := squareTargetViewCoefficientExecute Q he hstrict pivot i i
  ⟨if 1 ≤ w - e then valuationMatchSafe access.value d
    else decide (access.value = 0 ∧ d = 0),
    access.chargedSteps + 16, 8 + access.peakAuxWords, access.originalReads⟩

def minimumDiagonalViewContextWords : ℕ := 6
def minimumDiagonalViewCallbackWords : ℕ := 18

theorem chargedMinimumDiagonalViewProbe_spec {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (pivot : Fin n) (d : ℕ) :
    DiagonalProbeSpec (chargedMinimumDiagonalViewProbe Q he hstrict pivot d)
      (minimumDiagonalHit (squareTarget (activeFormAt Q e he) pivot) d)
      minimumDiagonalViewCallbackWords 46 4 := by
  constructor
  intro i
  dsimp only [chargedMinimumDiagonalViewProbe]
  let S := squareTarget (activeFormAt Q e he) pivot
  let access := squareTargetViewCoefficientExecute Q he hstrict pivot i i
  have ha := squareTargetViewCoefficientExecute_contract Q he hstrict pivot i i
  have hp := minimumDiagonalProbe_spec S d
  have hprobe := hp.step i
  change (if 1 ≤ w - e then valuationMatchSafe access.value d
      else decide (access.value = 0 ∧ d = 0)) =
    minimumDiagonalHit S d i ∧ access.chargedSteps + 16 ≤ 46 ∧
    8 + access.peakAuxWords ≤ minimumDiagonalViewCallbackWords ∧
    access.originalReads = 4
  rw [ha.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [S, minimumDiagonalProbe, minimumDiagonalHit] using hprobe.1
  · have hs : access.chargedSteps ≤ 30 := ha.2.1
    omega
  · have hp' : access.peakAuxWords ≤ 10 := ha.2.2.2
    change 8 + access.peakAuxWords ≤ 18
    omega
  · simpa [access] using ha.2.2.1

def firstMinDiagonalViewExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (pivot : Fin n) (d : ℕ) :
    DiagonalRun (Option (Fin n)) :=
  diagonalFindExecute (chargedMinimumDiagonalViewProbe Q he hstrict pivot d)
    minimumDiagonalViewContextWords

theorem firstMinDiagonalViewExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (pivot : Fin n) (d : ℕ) :
    let run := firstMinDiagonalViewExecute Q he hstrict pivot d
    run.value = firstMinDiagonal? (squareTarget (activeFormAt Q e he) pivot) d ∧
      (∀ i, run.value = some i →
        minimumDiagonalHit (squareTarget (activeFormAt Q e he) pivot) d i = true ∧
        ∀ j (hji : j < i.val),
          minimumDiagonalHit (squareTarget (activeFormAt Q e he) pivot) d
            ⟨j, lt_trans hji i.isLt⟩ = false) ∧
      (run.value = none → ∀ i,
        minimumDiagonalHit (squareTarget (activeFormAt Q e he) pivot) d i = false) ∧
      run.steps ≤ 5 + 53 * n ∧ run.peak ≤ 28 ∧
      run.reads = 4 * n ∧ run.updates = n := by
  let S := squareTarget (activeFormAt Q e he) pivot
  let hit := minimumDiagonalHit S d
  have horder := triangleFindDiagonal_eq_diagonalFold hit
  have h := diagonalFindExecute_spec
    (retainedWords := minimumDiagonalViewContextWords)
    (chargedMinimumDiagonalViewProbe_spec Q he hstrict pivot d)
  rcases h with ⟨hv, hfirst, hnone, hsteps, hpeak, hreads, hupdates⟩
  refine ⟨?_, hfirst, hnone, ?_, ?_, ?_, hupdates⟩
  · calc
      (firstMinDiagonalViewExecute Q he hstrict pivot d).value =
          diagonalFold (diagonalFindStep hit) none := by
            simpa [firstMinDiagonalViewExecute, minimumDiagonalViewContextWords, S] using hv
      _ = triangleFindDiagonal? hit := horder.symm
      _ = firstMinDiagonal? S d := rfl
  · simpa [firstMinDiagonalViewExecute, minimumDiagonalViewContextWords,
      diagonalFindSelectionSteps] using hsteps
  · simpa [firstMinDiagonalViewExecute, minimumDiagonalViewContextWords,
      minimumDiagonalViewCallbackWords] using hpeak
  · simpa [firstMinDiagonalViewExecute, minimumDiagonalViewContextWords] using hreads

theorem firstMinDiagonalViewExecute_eq_fast {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (hm : 1 ≤ w - e) (pivot : Fin n) (d : ℕ) :
    (firstMinDiagonalViewExecute Q he hstrict pivot d).value =
      firstMinDiagonalFast? (squareTarget (activeFormAt Q e he) pivot) d := by
  calc
    (firstMinDiagonalViewExecute Q he hstrict pivot d).value =
        firstMinDiagonal? (squareTarget (activeFormAt Q e he) pivot) d :=
          (firstMinDiagonalViewExecute_contract Q he hstrict pivot d).1
    _ = firstMinDiagonalFast? (squareTarget (activeFormAt Q e he) pivot) d :=
      (firstMinDiagonalFast_eq hm (squareTarget (activeFormAt Q e he) pivot) d).symm

/-- One square-target diagonal OR update. Schedule: the access (at most 30)
plus `3` for the representative projection, the OR, and the accumulator
write. The loop handoff is charged by `diagonalExecuteLoop`. -/
def squareDiagonalOrUpdate {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (pivot : Fin n)
    (bits : ℕ) (i : Fin n) : DiagonalUpdate ℕ :=
  let access := squareTargetViewCoefficientExecute Q he hstrict pivot i i
  ⟨bits ||| access.value.val, access.chargedSteps + 3,
    6 + access.peakAuxWords, access.originalReads⟩

def squareDiagonalOrContextWords : ℕ := 6
def squareDiagonalOrFrameWords : ℕ := 16

theorem squareDiagonalOrUpdate_frame_fit {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (pivot i : Fin n) :
    squareDiagonalOrContextWords +
      (squareTargetViewCoefficientExecute Q he hstrict pivot i i).peakAuxWords ≤
        squareDiagonalOrFrameWords := by
  have h := squareTargetViewCoefficientExecute_contract Q he hstrict pivot i i
  dsimp [squareDiagonalOrContextWords, squareDiagonalOrFrameWords]
  omega

theorem squareDiagonalOrUpdate_spec {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (pivot : Fin n) :
    DiagonalUpdateSpec (squareDiagonalOrUpdate Q he hstrict pivot)
      (fun bits i => bits ||| (squareTarget (activeFormAt Q e he) pivot s(i, i)).val)
      (fun bits => bits < 2 ^ (w - e)) (fun _ => 1)
      1 squareDiagonalOrFrameWords 33 4 := by
  constructor
  · intro bits hbits
    exact le_rfl
  · intro bits i hbits
    let access := squareTargetViewCoefficientExecute Q he hstrict pivot i i
    have ha := squareTargetViewCoefficientExecute_contract Q he hstrict pivot i i
    have hframe := squareDiagonalOrUpdate_frame_fit Q he hstrict pivot i
    have hrange : access.value.val < 2 ^ (w - e) := ZMod.val_lt access.value
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change bits ||| access.value.val = _
      rw [ha.1]
    · exact Nat.or_lt_two_pow hbits hrange
    · change access.chargedSteps + 3 ≤ 33
      have hs : access.chargedSteps ≤ 30 := by
        simpa [access, squareTargetViewCoefficientExecute] using ha.2.1
      omega
    · change squareDiagonalOrContextWords + access.peakAuxWords ≤
        squareDiagonalOrFrameWords
      simpa [access] using hframe
    · change access.originalReads = 4
      exact ha.2.2.1

def squareDiagonalOrExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (pivot : Fin n) : DiagonalRun ℕ :=
  diagonalExecute (squareDiagonalOrUpdate Q he hstrict pivot) (fun _ => 1) 0

theorem squareDiagonalOrExecute_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (pivot : Fin n) :
    let run := squareDiagonalOrExecute Q he hstrict pivot
    run.value = diagonalBits (squareTarget (activeFormAt Q e he) pivot) ∧
      run.value < 2 ^ (w - e) ∧ run.steps ≤ 5 + 37 * n ∧
      run.peak ≤ 20 ∧ run.reads = 4 * n ∧ run.updates = n := by
  let S := squareTarget (activeFormAt Q e he) pivot
  have h := diagonalExecute_spec (squareDiagonalOrUpdate_spec Q he hstrict pivot)
    0 (Nat.two_pow_pos (w - e))
  have hfold := diagonalBits_eq_diagonalFold S
  simpa [squareDiagonalOrExecute, S, diagonalFold, Nat.one_mul] using
    And.intro (h.1.trans hfold.symm)
      ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

structure SquareDiagonalContentExecution where
  result : ℕ
  chargedSteps : ℕ
  peakAuxWords : ℕ
  originalReads : ℕ

/-- Square diagonal content: one OR aggregation followed by one CTZ search.
The `+1` is the aggregate/width handoff into `ctzExecute`; CTZ's own setup,
loop and return charges are inside its contract. -/
def executeSquareDiagonalContent {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (pivot : Fin n) :
    SquareDiagonalContentExecution :=
  let aggregation := squareDiagonalOrExecute Q he hstrict pivot
  let search := ctzExecute (w - e) aggregation.value
  { result := search.state.lo
    chargedSteps := aggregation.steps + 1 + search.chargedSteps
    peakAuxWords := max aggregation.peak search.peakWords
    originalReads := aggregation.reads }

theorem executeSquareDiagonalContent_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (pivot : Fin n) :
    let run := executeSquareDiagonalContent Q he hstrict pivot
    run.result = diagonalContentFast (squareTarget (activeFormAt Q e he) pivot) ∧
      run.result = diagonalContent (squareTarget (activeFormAt Q e he) pivot) ∧
      run.result ≤ w - e ∧ run.chargedSteps ≤
        13 + 37 * n + 17 * Nat.clog 2 (w - e) ∧
      run.peakAuxWords ≤ 20 ∧ run.originalReads = 4 * n := by
  let S := squareTarget (activeFormAt Q e he) pivot
  let aggregation := squareDiagonalOrExecute Q he hstrict pivot
  have ha := squareDiagonalOrExecute_contract Q he hstrict pivot
  have hc := ctzExecute_contract (w - e) aggregation.value ha.2.1
  have hresult : (ctzExecute (w - e) aggregation.value).state.lo =
      diagonalContentFast S := by
    calc
      (ctzExecute (w - e) aggregation.value).state.lo =
          ctzBounded (w - e) aggregation.value := hc.1
      _ = ctzBounded (w - e) (diagonalBits S) := by rw [ha.1]
      _ = diagonalContentFast S := rfl
  have hstepsA : aggregation.steps ≤ 5 + 37 * n := by
    simpa [aggregation] using ha.2.2.1
  have hstepsC : (ctzExecute (w - e) aggregation.value).chargedSteps ≤
      7 + 17 * Nat.clog 2 (w - e) := hc.2.1
  have hpeakA : aggregation.peak ≤ 20 := by
    simpa [aggregation] using ha.2.2.2.1
  have hpeakC : (ctzExecute (w - e) aggregation.value).peakWords ≤ 8 := hc.2.2.1
  have hreads : aggregation.reads = 4 * n := by
    simpa [aggregation] using ha.2.2.2.2.1
  have htime : aggregation.steps + 1 +
      (ctzExecute (w - e) aggregation.value).chargedSteps ≤
        13 + 37 * n + 17 * Nat.clog 2 (w - e) := by
    calc
      aggregation.steps + 1 + (ctzExecute (w - e) aggregation.value).chargedSteps ≤
          (5 + 37 * n) + 1 + (7 + 17 * Nat.clog 2 (w - e)) := by omega
      _ = 13 + 37 * n + 17 * Nat.clog 2 (w - e) := by omega
  dsimp only [executeSquareDiagonalContent]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [aggregation, S] using hresult
  · exact (hresult.trans (diagonalContentFast_eq_reference S))
  · exact hc.2.2.2.1.trans hc.2.2.2.2.1
  · simpa [aggregation] using htime
  · have hpeakC' : (ctzExecute (w - e)
      (squareDiagonalOrExecute Q he hstrict pivot).value).peakWords ≤ 8 := by
        simpa [aggregation] using hpeakC
    exact max_le hpeakA (Nat.le_trans hpeakC' (by omega))
  · simpa [aggregation] using hreads

end Dyadic.RankOne
