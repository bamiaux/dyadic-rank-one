module

public import Dyadic.RankOne.RamEvalBlocks
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

def ramEvalSquareGenB4PrefixDataClobbers : Finset (Fin 8) := {dCell}

def ramEvalSquareGenB4PrefixCtrlClobbers : Finset (Fin 16) := {rDiff, rW}

/-- Shared prefix of B4: from 1165 through the common residual transform to
1172.  Equality between the pivot and cursor has not yet been inspected. -/
theorem ramEvalSquareGenB4Prefix {n w : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1165)
    (hsub : s.ctrl rOne ≤ s.ctrl rW) (hE : s.ctrl rE < w)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 7 [] ramEvalSquareGenB4PrefixDataClobbers
        ramEvalSquareGenB4PrefixCtrlClobbers ∧
      y.pc = 1172 ∧
      y.data dCell = (((s.data dCell * s.data dX) +
        (s.data dCell * s.data dX)) <<< s.ctrl rE) >>> s.ctrl rE - s.data dOut ∧
      y.ctrl rDiff = s.ctrl rW - s.ctrl rOne ∧
      y.ctrl rW = s.ctrl rI := by
  have f1165 : solverInstrAt 1165 = .subC rDiff rW rOne := rfl
  have f1166 : solverInstrAt 1166 = .movC rW rI := rfl
  have f1167 : solverInstrAt 1167 = .mulD dCell dCell dX := rfl
  have f1168 : solverInstrAt 1168 = .addD dCell dCell dCell := rfl
  have f1169 : solverInstrAt 1169 = .shlD dCell dCell rE := rfl
  have f1170 : solverInstrAt 1170 = .shrD dCell dCell rE := rfl
  have f1171 : solverInstrAt 1171 = .subD dCell dCell dOut := rfl
  refine ⟨_,EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, f1165, f1166, f1167, f1168, f1169, f1170, f1171, hsub, hE]
  all_goals
    intro i hi
    simp only [ramEvalSquareGenB4PrefixDataClobbers, ramEvalSquareGenB4PrefixCtrlClobbers, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp_all

end Dyadic.RankOne
