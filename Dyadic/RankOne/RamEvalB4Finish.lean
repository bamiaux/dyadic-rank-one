module

public import Dyadic.RankOne.RamEvalBlocks
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

def ramEvalSquareGenB4FinishDataClobbers : Finset (Fin 8) := {dCell, dX}
def ramEvalSquareGenB4FinishCtrlClobbers : Finset (Fin 16) :=
  {rW, rDiff, rRowEnd}

/-- Common B4 suffix, from the diagonal scaling at 1182 to the second center
call at 1207. -/
theorem ramEvalSquareGenB4Finish {n w e s0 : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1182)
    (hDiff : s.ctrl rDiff = s0) (hTmp : s.ctrl rTmp2 = 2 * s0 + e)
    (hOne : s.ctrl rOne = 1)
    (hres : 1 ≤ w - e - (s0 + s0)) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 9 [] ramEvalSquareGenB4FinishDataClobbers
        ramEvalSquareGenB4FinishCtrlClobbers ∧
      y.pc = 1207 ∧
      y.data dCell = (((s.data dCell * s.data dOne) <<< s.ctrl rTmp2) >>>
        s.ctrl rTmp2) <<< s0 ∧
      y.data dX = (((s.data dCell * s.data dOne) <<< s.ctrl rTmp2) >>>
        s.ctrl rTmp2) <<< s0 ∧
      y.ctrl rW = s0 + 1 ∧ y.ctrl rDiff = 4 ∧ y.ctrl rI = s.ctrl rI ∧
      y.ctrl rRowEnd = s.ctrl rCursor := by
  have h1 : s.ctrl rTmp2 < w := by omega
  have h2 : s0 < w := by omega
  have bound : s0 + 1 < ctrlBound n w := by apply lt_ctrlBound_of_le_two_mul; omega
  have f1182 : solverInstrAt 1182 = .mulD dCell dCell dOne := rfl
  have f1183 : solverInstrAt 1183 = .shlD dCell dCell rTmp2 := rfl
  have f1184 : solverInstrAt 1184 = .shrD dCell dCell rTmp2 := rfl
  have f1185 : solverInstrAt 1185 = .shlD dCell dCell rDiff := rfl
  have f1186 : solverInstrAt 1186 = .movD dX dCell := rfl
  have f1187 : solverInstrAt 1187 = .addC rW rDiff rOne := rfl
  have f1188 : solverInstrAt 1188 = .constC rDiff 4 := rfl
  have f1189 : solverInstrAt 1189 = .movC rRowEnd rCursor := rfl
  have f1190 : solverInstrAt 1190 = .jump 1207 := rfl
  refine ⟨_,EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, f1182, f1183, f1184, f1185, f1186, f1187, f1188, f1189, f1190, h1, h2, hDiff, hOne, bound,
      show 4 < ctrlBound n w by have := le_512_ctrlBound n w; omega]
  all_goals
    intro i hi
    simp only [ramEvalSquareGenB4FinishDataClobbers, ramEvalSquareGenB4FinishCtrlClobbers, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp_all

end Dyadic.RankOne
