module

public import Dyadic.RankOne.RamEvalBlocks
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

def ramEvalSquareGenB1DataClobbers : Finset (Fin 8) := {dX}

def ramEvalSquareGenB1CtrlClobbers : Finset (Fin 16) := {rI, rRowEnd}

/-- B1 is the three-instruction handoff following the first packed read:
copy the pivot coefficient to `dX`, then prepare `(sqp,k)` at 1131. -/
theorem ramEvalSquareGenB1 {n w : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1128)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 3 [] ramEvalSquareGenB1DataClobbers
        ramEvalSquareGenB1CtrlClobbers ∧
      y.pc = 1131 ∧ y.data dX = s.data dCell ∧
        y.ctrl rI = s.ctrl rM ∧ y.ctrl rRowEnd = s.ctrl rCursor := by
  have f1128 : solverInstrAt 1128 = .movD dX dCell := rfl
  have f1129 : solverInstrAt 1129 = .movC rI rM := rfl
  have f1130 : solverInstrAt 1130 = .movC rRowEnd rCursor := rfl
  refine ⟨_,EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, f1128, f1129, f1130]
  all_goals
    intro i hi
    simp only [ramEvalSquareGenB1DataClobbers, ramEvalSquareGenB1CtrlClobbers, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp_all

end Dyadic.RankOne
