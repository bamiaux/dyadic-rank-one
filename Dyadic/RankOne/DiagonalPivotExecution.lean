module

public import Dyadic.RankOne.DiagonalContentExecution

@[expose] public section

namespace Dyadic.RankOne

private theorem widthZeroCoefficient_eq_zero {m : ℕ} (hm : m = 0)
    (x : Rw m) : x = 0 := by
  subst m
  apply (ZMod.val_eq_zero x).1
  have hx := ZMod.val_lt x
  change x.val < 1 at hx
  omega

/-- At the physical width, a bounded coefficient has all bits zero exactly
when it is the zero coefficient. This lets exact valuation matching avoid a
shift by the physical width. -/
theorem lowBitsZero_width_iff {m : ℕ} (x : Rw m) :
    lowBitsZero x.val m = true ↔ x = 0 := by
  rw [lowBitsZero_eq_true_iff_dvd]
  constructor
  · intro hd
    have hmod := Nat.mod_eq_zero_of_dvd hd
    have hlt := ZMod.val_lt x
    change x.val < 2 ^ m at hlt
    have hval : x.val % 2 ^ m = x.val := Nat.mod_eq_of_lt hlt
    apply (ZMod.val_eq_zero x).1
    omega
  · intro hx
    simp [hx]

/-- Exact valuation matching with a guarded last-bit case. When `d + 1 = m`,
the second low-bit test is replaced by a nonzero test, so the executable path
never shifts by the physical width. -/
def valuationMatchSafe {m : ℕ} (x : Rw m) (d : ℕ) : Bool :=
  if d < m then
    lowBitsZero x.val d &&
      (if d + 1 = m then decide (x ≠ 0) else !(lowBitsZero x.val (d + 1)))
  else valuationMatchFast x d

theorem valuationMatchSafe_eq_fast {m : ℕ} (x : Rw m) (d : ℕ) :
    valuationMatchSafe x d = valuationMatchFast x d := by
  by_cases hd : d < m
  · by_cases hlast : d + 1 = m
    · have hwidth : lowBitsZero x.val m = decide (x = 0) := by
        apply Bool.eq_iff_iff.mpr
        simp [lowBitsZero_width_iff]
      simp [valuationMatchSafe, valuationMatchFast, hd, hlast, hwidth]
    · simp [valuationMatchSafe, valuationMatchFast, hd, hlast]
  · simp [valuationMatchSafe, valuationMatchFast, hd]

def oddDiagonalHit {n m : ℕ} (S : FormalQuadraticForm n m) (i : Fin n) : Bool :=
  decide (dyadicVal (S s(i, i)) = 0)

/-- One diagonal read and a low-bit parity check. The read is performed in the
zero-width branch too, so the read count is exactly the number of visited
diagonals. Schedule (3): representative projection, `% 2`, and the comparison
to `1`. Post-probe first-match selection is charged separately by
`diagonalFindUpdate`. -/
def oddDiagonalProbe {n m : ℕ} (S : FormalQuadraticForm n m)
    (i : Fin n) : DiagonalProbe :=
  let x := S s(i, i)
  ⟨if 1 ≤ m then decide (x.val % 2 = 1) else decide (x.val = 0), 3, 2, 1⟩

theorem oddDiagonalProbe_spec {n m : ℕ} (S : FormalQuadraticForm n m) :
    DiagonalProbeSpec (oddDiagonalProbe S) (oddDiagonalHit S) 2 3 1 := by
  constructor
  intro i
  let x := S s(i, i)
  change (if 1 ≤ m then decide (x.val % 2 = 1) else decide (x.val = 0)) =
    decide (dyadicVal x = 0) ∧ 3 ≤ 3 ∧ 2 ≤ 2 ∧ 1 = 1
  by_cases hm : 1 ≤ m
  · have hspec := dyadicVal_zero_iff_mod_two hm x
    have hb : decide (x.val % 2 = 1) = decide (dyadicVal x = 0) := by
      apply Bool.eq_iff_iff.mpr
      simpa using hspec.symm
    simp [hm, hb]
  · have hm0 : m = 0 := by omega
    have hx : x = 0 := widthZeroCoefficient_eq_zero hm0 x
    simp [hx, hm0]

def firstOddDiagonalExecute {n m : ℕ} (S : FormalQuadraticForm n m) :
    DiagonalRun (Option (Fin n)) :=
  diagonalFindExecute (oddDiagonalProbe S) 0

theorem firstOddDiagonalExecute_contract {n m : ℕ}
    (S : FormalQuadraticForm n m) :
    let t := firstOddDiagonalExecute S
    t.value = firstOddDiagonal? S ∧
      (∀ i, t.value = some i → oddDiagonalHit S i = true ∧
        ∀ j (hji : j < i.val), oddDiagonalHit S ⟨j, lt_trans hji i.isLt⟩ = false) ∧
      (t.value = none → ∀ i, oddDiagonalHit S i = false) ∧
      t.steps ≤ 5 + 10 * n ∧ t.peak ≤ 6 ∧ t.reads = n ∧ t.updates = n := by
  have hs := diagonalFindExecute_spec (retainedWords := 0) (oddDiagonalProbe_spec S)
  have horder := triangleFindDiagonal_eq_diagonalFold (oddDiagonalHit S)
  dsimp only [firstOddDiagonalExecute]
  rcases hs with ⟨hvalue, hfirst, hnone, hsteps, hpeak, hreads, hupdates⟩
  refine ⟨?_, ?_, hnone, ?_, ?_, (by simpa using hreads), hupdates⟩
  · calc
      (diagonalFindExecute (oddDiagonalProbe S) 0).value =
          diagonalFold (diagonalFindStep (oddDiagonalHit S)) none := hvalue
      _ = triangleFindDiagonal? (oddDiagonalHit S) := horder.symm
      _ = firstOddDiagonal? S := rfl
  · exact hfirst
  · simpa [diagonalFindSelectionSteps] using hsteps
  · simpa using hpeak

theorem firstOddDiagonalExecute_eq_fast {n m : ℕ} (hm : 1 ≤ m)
    (S : FormalQuadraticForm n m) :
    (firstOddDiagonalExecute S).value = firstOddDiagonalFast? S := by
  calc
    (firstOddDiagonalExecute S).value = firstOddDiagonal? S :=
      (firstOddDiagonalExecute_contract S).1
    _ = firstOddDiagonalFast? S := (firstOddDiagonalFast_eq hm S).symm

def minimumDiagonalHit {n m : ℕ} (S : FormalQuadraticForm n m)
    (d : ℕ) (i : Fin n) : Bool :=
  decide (dyadicVal (S s(i, i)) = d)

/-- One diagonal read and a safe exact-valuation test. The nonzero predicate
for the final bit replaces `lowBitsZero x m`, avoiding a full-width shift.
Schedule (14): width guard (1), `d < m` (1), `lowBitsZero x d` (4:
shift-right, shift-left, equality, decide), `&&` (1), `d + 1` (1), equality
with `m` (1), the second test (at most 5: nonzero decide, or negate after
`lowBitsZero x (d+1)`), and result selection (1); the `d ≥ m` fallback
(`valuationMatchFast`) costs at most 12 and is covered. Post-probe selection
is charged by `diagonalFindUpdate`. -/
def minimumDiagonalProbe {n m : ℕ} (S : FormalQuadraticForm n m)
    (d : ℕ) (i : Fin n) : DiagonalProbe :=
  let x := S s(i, i)
  ⟨if 1 ≤ m then valuationMatchSafe x d else decide (x.val = 0 ∧ d = 0), 14, 3, 1⟩

theorem minimumDiagonalProbe_spec {n m : ℕ} (S : FormalQuadraticForm n m)
    (d : ℕ) :
    DiagonalProbeSpec (minimumDiagonalProbe S d) (minimumDiagonalHit S d) 3 14 1 := by
  constructor
  intro i
  let x := S s(i, i)
  change (if 1 ≤ m then valuationMatchSafe x d else decide (x.val = 0 ∧ d = 0)) =
    decide (dyadicVal x = d) ∧ 14 ≤ 14 ∧ 3 ≤ 3 ∧ 1 = 1
  by_cases hm : 1 ≤ m
  · have hsafe : valuationMatchSafe x d = valuationMatchFast x d :=
      valuationMatchSafe_eq_fast x d
    have hfast := valuationMatchFast_eq_true hm x d
    have hbool : valuationMatchFast x d = decide (dyadicVal x = d) := by
      cases hv : valuationMatchFast x d
      · have hne : dyadicVal x ≠ d := by
          intro heq
          have := (hfast.mpr heq)
          rw [hv] at this
          contradiction
        simp [hne]
      · have heq : dyadicVal x = d := hfast.mp hv
        simp [heq]
    simp [hm, hsafe, hbool]
  · have hm0 : m = 0 := by omega
    have hx : x = 0 := widthZeroCoefficient_eq_zero hm0 x
    simp [hx, hm0, eq_comm]

def firstMinDiagonalExecute {n m : ℕ} (S : FormalQuadraticForm n m)
    (d : ℕ) : DiagonalRun (Option (Fin n)) :=
  diagonalFindExecute (minimumDiagonalProbe S d) 1

theorem firstMinDiagonalExecute_contract {n m : ℕ}
    (S : FormalQuadraticForm n m) (d : ℕ) :
    let t := firstMinDiagonalExecute S d
    t.value = firstMinDiagonal? S d ∧
      (∀ i, t.value = some i → minimumDiagonalHit S d i = true ∧
        ∀ j (hji : j < i.val), minimumDiagonalHit S d ⟨j, lt_trans hji i.isLt⟩ = false) ∧
      (t.value = none → ∀ i, minimumDiagonalHit S d i = false) ∧
      t.steps ≤ 5 + 21 * n ∧ t.peak ≤ 8 ∧ t.reads = n ∧ t.updates = n := by
  have hs := diagonalFindExecute_spec (retainedWords := 1) (minimumDiagonalProbe_spec S d)
  have horder := triangleFindDiagonal_eq_diagonalFold (minimumDiagonalHit S d)
  dsimp only [firstMinDiagonalExecute]
  rcases hs with ⟨hvalue, hfirst, hnone, hsteps, hpeak, hreads, hupdates⟩
  refine ⟨?_, hfirst, hnone, ?_, ?_, (by simpa using hreads), hupdates⟩
  · calc
      (diagonalFindExecute (minimumDiagonalProbe S d) 1).value =
          diagonalFold (diagonalFindStep (minimumDiagonalHit S d)) none := hvalue
      _ = triangleFindDiagonal? (minimumDiagonalHit S d) := horder.symm
      _ = firstMinDiagonal? S d := rfl
  · simpa [diagonalFindSelectionSteps] using hsteps
  · simpa using hpeak

theorem firstMinDiagonalExecute_eq_fast {n m : ℕ} (hm : 1 ≤ m)
    (S : FormalQuadraticForm n m) (d : ℕ) :
    (firstMinDiagonalExecute S d).value = firstMinDiagonalFast? S d := by
  calc
    (firstMinDiagonalExecute S d).value = firstMinDiagonal? S d :=
      (firstMinDiagonalExecute_contract S d).1
    _ = firstMinDiagonalFast? S d := (firstMinDiagonalFast_eq hm S d).symm

/-- Combined source execution: compute diagonal content once, retain that
single word as the target valuation, then scan the diagonals for its first
match. -/
structure DiagonalContentPivotExecution (n : ℕ) where
  content : ℕ
  pivot : Option (Fin n)
  chargedSteps : ℕ
  peakAuxWords : ℕ
  logicalReads : ℕ

def executeDiagonalContentMinimumPivot {n m : ℕ}
    (S : FormalQuadraticForm n m) : DiagonalContentPivotExecution n :=
  let contentRun := executeDiagonalContent S
  let pivotRun := firstMinDiagonalExecute S contentRun.result
  { content := contentRun.result
    pivot := pivotRun.value
    chargedSteps := contentRun.chargedSteps + 1 + pivotRun.steps
    peakAuxWords := max contentRun.peakAuxWords pivotRun.peak
    logicalReads := contentRun.logicalReads + pivotRun.reads }

theorem executeDiagonalContentMinimumPivot_contract {n m : ℕ}
    (S : FormalQuadraticForm n m) :
    let execution := executeDiagonalContentMinimumPivot S
    execution.content = diagonalContent S ∧ execution.content ≤ m ∧
      execution.pivot = firstMinDiagonal? S (diagonalContent S) ∧
      execution.logicalReads = 2 * n ∧
      execution.chargedSteps ≤ 19 + 28 * n + 17 * Nat.clog 2 m ∧
      execution.peakAuxWords ≤ 8 := by
  let contentRun := executeDiagonalContent S
  let pivotRun := firstMinDiagonalExecute S contentRun.result
  have hc := executeDiagonalContent_contract S
  have hp := firstMinDiagonalExecute_contract S contentRun.result
  dsimp only [executeDiagonalContentMinimumPivot]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hc.2.1
  · exact hc.2.2.1
  · calc
      pivotRun.value = firstMinDiagonal? S contentRun.result := by
        simpa [pivotRun] using hp.1
      _ = firstMinDiagonal? S (diagonalContent S) := by rw [hc.2.1]
  · calc
      contentRun.logicalReads + pivotRun.reads = n + n := by
        rw [hc.2.2.2.1]
        simpa [pivotRun] using hp.2.2.2.2.2.1
      _ = 2 * n := by omega
  · have hstepsC : contentRun.chargedSteps ≤ 13 + 7 * n + 17 * Nat.clog 2 m :=
      (executeDiagonalContent_contract S).2.2.2.2.1
    have hstepsP : pivotRun.steps ≤ 5 + 21 * n := by
      simpa [pivotRun] using hp.2.2.2.1
    calc
      contentRun.chargedSteps + 1 + pivotRun.steps ≤
          (13 + 7 * n + 17 * Nat.clog 2 m) + 1 + (5 + 21 * n) :=
        Nat.add_le_add (Nat.add_le_add_right hstepsC 1) hstepsP
      _ = 19 + 28 * n + 17 * Nat.clog 2 m := by omega
  · have hpeakC : contentRun.peakAuxWords ≤ 8 :=
      (executeDiagonalContent_contract S).2.2.2.2.2.1
    have hpeakP : pivotRun.peak ≤ 8 := by
      simpa [pivotRun] using hp.2.2.2.2.1
    exact max_le hpeakC hpeakP

end Dyadic.RankOne
