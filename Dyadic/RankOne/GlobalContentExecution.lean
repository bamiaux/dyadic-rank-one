module

public import Dyadic.RankOne.Constructive
public import Dyadic.RankOne.CTZ
public import Dyadic.RankOne.TriangleExecution

@[expose] public section

namespace Dyadic.RankOne

/-- Result of one charged OR aggregation followed by one bounded CTZ search.
The counters are ghost metadata in the abstract source model. -/
structure GlobalContentExecution where
  result : ℕ
  chargedSteps : ℕ
  peakAuxWords : ℕ
  logicalReads : ℕ

/-- Run the upper triangular OR fold once and pass its result directly to
one executable bounded CTZ search. The aggregate output occupies CTZ's input
slot during the handoff, while traversal-local slots have ended their lifetime. -/
def executeFormContent {n w : ℕ} (Q : FormalQuadraticForm n w) :
    GlobalContentExecution :=
  let aggregation := aggregateFormBitsExecute Q
  let search := ctzExecute w aggregation.value
  { result := search.state.lo
    chargedSteps := aggregation.steps + 1 + search.chargedSteps
    peakAuxWords := max aggregation.peak search.peakWords
    logicalReads := aggregation.reads }

/-- Correctness and resource contract for the actual shared execution.
The single handoff step is charged explicitly. Peak storage composes by max
because the aggregate traversal ends before CTZ control begins, and the
aggregate word is retained as CTZ's input word. -/
theorem executeFormContent_contract {n w : ℕ}
    (Q : FormalQuadraticForm n w) :
    let execution := executeFormContent Q
    execution.result = formContentFast Q ∧
    execution.result ≤ w ∧
    execution.result = formContentReference Q ∧
    execution.logicalReads = n * (n + 1) / 2 ∧
    execution.chargedSteps ≤
      14 + 11 * n + 8 * (n * (n + 1) / 2) + 17 * Nat.clog 2 w ∧
    execution.peakAuxWords ≤ 9 ∧
    (ctzExecute w (aggregateFormBits Q)).state.hi ≤ w ∧
    ctzSafeTrace (aggregateFormBits Q) w (Nat.clog 2 w) ⟨0, w⟩ ∧
    (∀ x, x ≤ n → x < 2 ^ Nat.clog 2 (n + 1)) := by
  let aggregation := aggregateFormBitsExecute Q
  have ha := aggregateFormBitsExecute_spec Q
  have hc := ctzExecute_contract w aggregation.value ha.2.1
  have htrace := ctzExecute_initial_trace w aggregation.value
  have href : formContentFast Q = formContentReference Q := by
    by_cases hw : 1 ≤ w
    · exact formContentFast_eq_formContentReference hw Q
    · have hw0 : w = 0 := by omega
      subst w
      have hzero : formContentReference Q = 0 := by
        change boundedMin 0 (fun ij : Fin n × Fin n => dyadicVal (Q s(ij.1, ij.2))) = 0
        have hn : ¬ 1 ≤ boundedMin 0
            (fun ij : Fin n × Fin n => dyadicVal (Q s(ij.1, ij.2))) := by
          intro h
          have hm := (le_boundedMin_iff (a := 1) (bound := 0)
            (fun ij : Fin n × Fin n => dyadicVal (Q s(ij.1, ij.2)))).mp h
          omega
        omega
      have hfast : formContentFast Q = 0 := by
        unfold formContentFast
        rw [ctzBounded_eq_truncatedFactorization]
        simp
      omega
  have hround : (CoupledNewton.ceilLog₂Control w).state.completedRounds = Nat.clog 2 w :=
    (CoupledNewton.ceilLog₂Control_spec w).1
  have hstepsA := ha.2.2.1
  have hstepsC := hc.2.1
  have hpeakA := ha.2.2.2.1
  have hpeakC := hc.2.2.1
  have hpeakC' : (ctzExecute w (aggregateFormBitsExecute Q).value).peakWords ≤ 8 := by
    simpa [aggregation] using hpeakC
  have hresult : (ctzExecute w aggregation.value).state.lo = formContentFast Q := by
    calc
      (ctzExecute w aggregation.value).state.lo = ctzBounded w aggregation.value := hc.1
      _ = ctzBounded w (aggregateFormBits Q) := congrArg (ctzBounded w) ha.1
      _ = formContentFast Q := rfl
  have haggRange : aggregateFormBits Q < 2 ^ w := by
    simpa [← ha.1] using ha.2.1
  dsimp only [executeFormContent]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hresult
  · exact hc.2.2.2.1.trans hc.2.2.2.2.1
  · exact hresult.trans href
  · exact ha.2.2.2.2.1
  · calc
      aggregation.steps + 1 + (ctzExecute w aggregation.value).chargedSteps =
          (aggregation.steps + (ctzExecute w aggregation.value).chargedSteps) + 1 := by omega
      _ ≤ ((6 + 11 * n + 8 * (n * (n + 1) / 2)) +
            (7 + 17 * Nat.clog 2 w)) + 1 := Nat.add_le_add_right (Nat.add_le_add hstepsA hstepsC) 1
      _ = 14 + 11 * n + 8 * (n * (n + 1) / 2) + 17 * Nat.clog 2 w := by omega
  · exact max_le hpeakA (by omega)
  · exact (ctzExecute_contract w (aggregateFormBits Q) haggRange).2.2.2.2.1
  · rw [← ha.1, ← hround]
    exact htrace.2
  · intro x hx
    exact triangle_control_word_bound hx

/-- The returned result is also the public runtime content function. -/
theorem executeFormContent_eq_formContent {n w : ℕ}
    (Q : FormalQuadraticForm n w) :
    (executeFormContent Q).result = formContent Q := by
  have h := (executeFormContent_contract Q).1
  simpa [formContent] using h

end Dyadic.RankOne
