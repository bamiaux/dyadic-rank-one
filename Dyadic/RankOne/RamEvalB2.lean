module

public import Dyadic.RankOne.RamEvalBlocks
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

def ramEvalSquareGenB2DataClobbers : Finset (Fin 8) := {dCell, dOut}

def ramEvalSquareGenB2CtrlClobbers : Finset (Fin 16) :=
  {rTmp2, rW, rDiff, rI, rRowEnd}

/-- B2 follows the `(sqp,k)` packed read at 1148.  It forms the first
coordinate product, saves the coefficient and prepares the first center call
at 1207. -/
theorem ramEvalSquareGenB2 {n w : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1148)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 8 [] ramEvalSquareGenB2DataClobbers
        ramEvalSquareGenB2CtrlClobbers ∧
      y.pc = 1207 ∧
      y.data dCell = s.data dCell * s.data dX ∧
      y.data dOut = s.data dCell * s.data dX ∧
      y.ctrl rTmp2 = s.ctrl rW ∧
      y.ctrl rW = s.ctrl rDiff >>> s.ctrl rOne ∧
      y.ctrl rDiff = 2 ∧ y.ctrl rI = s.ctrl rW ∧
      y.ctrl rRowEnd = s.ctrl rM := by
  have f1148 : solverInstrAt 1148 = .mulD dCell dCell dX := rfl
  have f1149 : solverInstrAt 1149 = .movD dOut dCell := rfl
  have f1150 : solverInstrAt 1150 = .movC rTmp2 rW := rfl
  have f1151 : solverInstrAt 1151 = .shrC rW rDiff rOne := rfl
  have f1152 : solverInstrAt 1152 = .constC rDiff 2 := rfl
  have f1153 : solverInstrAt 1153 = .movC rI rTmp2 := rfl
  have f1154 : solverInstrAt 1154 = .movC rRowEnd rM := rfl
  have f1155 : solverInstrAt 1155 = .jump 1207 := rfl
  refine ⟨_,EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, f1148, f1149, f1150, f1151, f1152, f1153, f1154, f1155,
      show 2 < ctrlBound n w by have := le_512_ctrlBound n w; omega]
  all_goals
    intro i hi
    simp only [ramEvalSquareGenB2DataClobbers, ramEvalSquareGenB2CtrlClobbers, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp_all

end Dyadic.RankOne
