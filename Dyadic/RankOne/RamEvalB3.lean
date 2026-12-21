module

public import Dyadic.RankOne.RamEvalBlocks
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

def ramEvalSquareGenB3DataClobbers : Finset (Fin 8) := {dX}

def ramEvalSquareGenB3CtrlClobbers : Finset (Fin 16) :=
  {rDiff, rW, rTmp2, rI, rRowEnd}

/-- B3 follows the first center call at 1156.  It restores the residual
coordinate and prepares the second center call at 1207. -/
theorem ramEvalSquareGenB3 {n w : ℕ} (s : RamState n w) (s0 : ℕ)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1156)
    (hW : s.ctrl rW = s0 + 1) (hOne : s.ctrl rOne = 1)
    (hs0 : s0 ≤ w) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 9 [] ramEvalSquareGenB3DataClobbers
        ramEvalSquareGenB3CtrlClobbers ∧
      y.pc = 1207 ∧ y.data dX = s.data dCell ∧
      y.ctrl rDiff = 3 ∧ y.ctrl rW = s0 + 1 ∧
      y.ctrl rI = s.ctrl rI ∧ y.ctrl rRowEnd = s.ctrl rCursor := by
  have bound : s0 + 1 < ctrlBound n w := by apply lt_ctrlBound_of_le_two_mul; omega
  have f1156 : solverInstrAt 1156 = .subC rDiff rW rOne := rfl
  have f1157 : solverInstrAt 1157 = .movC rW rI := rfl
  have f1158 : solverInstrAt 1158 = .movD dX dCell := rfl
  have f1159 : solverInstrAt 1159 = .movC rTmp2 rW := rfl
  have f1160 : solverInstrAt 1160 = .addC rW rDiff rOne := rfl
  have f1161 : solverInstrAt 1161 = .constC rDiff 3 := rfl
  have f1162 : solverInstrAt 1162 = .movC rI rTmp2 := rfl
  have f1163 : solverInstrAt 1163 = .movC rRowEnd rCursor := rfl
  have f1164 : solverInstrAt 1164 = .jump 1207 := rfl
  refine ⟨_,EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, f1156, f1157, f1158, f1159, f1160, f1161, f1162, f1163, f1164, hW, hOne, Nat.add_sub_cancel, Nat.le_add_left, bound,
      show 3 < ctrlBound n w by have := le_512_ctrlBound n w; omega]
  all_goals
    intro i hi
    simp only [ramEvalSquareGenB3DataClobbers, ramEvalSquareGenB3CtrlClobbers, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp_all

end Dyadic.RankOne
