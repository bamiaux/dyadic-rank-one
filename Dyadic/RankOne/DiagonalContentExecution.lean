module

public import Dyadic.RankOne.Constructive
public import Dyadic.RankOne.CTZ
public import Dyadic.RankOne.DiagonalExecution

@[expose] public section

namespace Dyadic.RankOne

/-- One immutable diagonal coefficient read and one OR replacement. -/
def diagonalOrUpdate {n m : ℕ} (S : FormalQuadraticForm n m)
    (a : ℕ) (i : Fin n) : DiagonalUpdate ℕ :=
  let word := (S s(i, i)).val
  ⟨a ||| word, 3, 2, 1⟩

theorem diagonalOrUpdate_spec {n m : ℕ} (S : FormalQuadraticForm n m) :
    DiagonalUpdateSpec (diagonalOrUpdate S)
      (fun a i => a ||| (S s(i, i)).val) (fun a => a < 2 ^ m)
      (fun _ => 1) 1 2 3 1 := by
  constructor
  · intro a ha
    exact le_rfl
  · intro a i ha
    have hword : (S s(i, i)).val < 2 ^ m := ZMod.val_lt _
    exact ⟨rfl, Nat.or_lt_two_pow ha hword, le_rfl, le_rfl, rfl⟩

/-- The diagonal fold has the same value as the reference triangular OR
definition; off-diagonal OR-zero updates preserve the accumulator. -/
theorem diagonalBits_eq_diagonalFold {n m : ℕ} (S : FormalQuadraticForm n m) :
    diagonalBits S =
      diagonalFold (fun a i => a ||| (S s(i, i)).val) 0 := by
  unfold diagonalBits
  have h := triangleFold_diagonal
    (fun a i => a ||| (S s(i, i)).val) 0
  have hstep :
      (fun bits i j => bits ||| (if i = j then (S s(i, i)).val else 0)) =
      (fun bits i j => if i = j then bits ||| (S s(i, i)).val else bits) := by
    funext bits i j
    by_cases hij : i = j <;> simp [hij]
  rw [hstep]
  exact h

def diagonalOrExecute {n m : ℕ} (S : FormalQuadraticForm n m) : DiagonalRun ℕ :=
  diagonalExecute (diagonalOrUpdate S) (fun _ => 1) 0

theorem diagonalOrExecute_spec {n m : ℕ} (S : FormalQuadraticForm n m) :
    let t := diagonalOrExecute S
    t.value = diagonalBits S ∧ t.value < 2 ^ m ∧
      t.steps ≤ 5 + 7 * n ∧ t.peak ≤ 6 ∧
      t.reads = n ∧ t.updates = n := by
  have hs := diagonalExecute_spec (diagonalOrUpdate_spec S) 0 (Nat.two_pow_pos m)
  simpa [diagonalOrExecute, diagonalBits_eq_diagonalFold] using hs

/-- Result of one charged diagonal OR scan followed by one bounded CTZ search.
Step, peak and read fields are abstract source-model observations. -/
structure DiagonalContentExecution where
  result : ℕ
  chargedSteps : ℕ
  peakAuxWords : ℕ
  logicalReads : ℕ

/-- Run one diagonal aggregation and pass its shared result directly to one
bounded CTZ execution. -/
def executeDiagonalContent {n m : ℕ} (S : FormalQuadraticForm n m) :
    DiagonalContentExecution :=
  let aggregation := diagonalOrExecute S
  let search := ctzExecute m aggregation.value
  { result := search.state.lo
    chargedSteps := aggregation.steps + 1 + search.chargedSteps
    peakAuxWords := max aggregation.peak search.peakWords
    logicalReads := aggregation.reads }

/-- Functional and resource contract for the actual shared diagonal
aggregation/CTZ composition. The handoff costs one step; the aggregation
locals end before the CTZ phase, whose eight-word peak includes the retained
aggregate input. -/
theorem executeDiagonalContent_contract {n m : ℕ}
    (S : FormalQuadraticForm n m) :
    let execution := executeDiagonalContent S
    execution.result = diagonalContentFast S ∧
      execution.result = diagonalContent S ∧ execution.result ≤ m ∧
      execution.logicalReads = n ∧
      execution.chargedSteps ≤ 13 + 7 * n + 17 * Nat.clog 2 m ∧
      execution.peakAuxWords ≤ 8 ∧
      (ctzExecute m (diagonalBits S)).state.hi ≤ m ∧
      ctzSafeTrace (diagonalBits S) m (Nat.clog 2 m) ⟨0, m⟩ := by
  let aggregation := diagonalOrExecute S
  have ha := diagonalOrExecute_spec S
  have hc := ctzExecute_contract m aggregation.value ha.2.1
  have hresult : (ctzExecute m aggregation.value).state.lo = diagonalContentFast S := by
    calc
      (ctzExecute m aggregation.value).state.lo = ctzBounded m aggregation.value := hc.1
      _ = ctzBounded m (diagonalBits S) := congrArg (ctzBounded m) ha.1
      _ = diagonalContentFast S := rfl
  have hstepsA : aggregation.steps ≤ 5 + 7 * n := by
    simpa [aggregation] using ha.2.2.1
  have hstepsC : (ctzExecute m aggregation.value).chargedSteps ≤
      7 + 17 * Nat.clog 2 m := hc.2.1
  have hpeakA : aggregation.peak ≤ 6 := by
    simpa [aggregation] using ha.2.2.2.1
  have hpeakC : (ctzExecute m aggregation.value).peakWords ≤ 8 := hc.2.2.1
  have hagg : aggregation.value = diagonalBits S := by
    simpa [aggregation] using ha.1
  have hround : (CoupledNewton.ceilLog₂Control m).state.completedRounds =
      Nat.clog 2 m := (CoupledNewton.ceilLog₂Control_spec m).1
  have htrace : ctzSafeTrace (diagonalBits S) m (Nat.clog 2 m) ⟨0, m⟩ := by
    rw [← hagg, ← hround]
    exact (ctzExecute_initial_trace m aggregation.value).2
  dsimp only [executeDiagonalContent]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hresult
  · exact hresult.trans (diagonalContentFast_eq_reference S)
  · exact hc.2.2.2.1.trans hc.2.2.2.2.1
  · exact ha.2.2.2.2.1
  · calc
      aggregation.steps + 1 + (ctzExecute m aggregation.value).chargedSteps =
          (aggregation.steps + (ctzExecute m aggregation.value).chargedSteps) + 1 := by omega
      _ ≤ ((5 + 7 * n) + (7 + 17 * Nat.clog 2 m)) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add hstepsA hstepsC) 1
      _ = 13 + 7 * n + 17 * Nat.clog 2 m := by omega
  · exact max_le (by have h := hpeakA; omega)
      (by simpa [aggregation] using hpeakC)
  · exact (ctzExecute_contract m (diagonalBits S) (by simpa [← ha.1] using ha.2.1)).2.2.2.2.1
  · exact htrace

theorem executeDiagonalContent_eq_reference {n m : ℕ}
    (S : FormalQuadraticForm n m) :
    (executeDiagonalContent S).result = diagonalContent S :=
  (executeDiagonalContent_contract S).2.1

end Dyadic.RankOne
