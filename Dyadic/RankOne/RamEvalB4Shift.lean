module

public import Dyadic.RankOne.RamEvalBlocks
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

def ramEvalSquareGenB4ShiftDataClobbers : Finset (Fin 8) := {dCell}
def ramEvalSquareGenB4ShiftCtrlClobbers : Finset (Fin 16) := {rTmp2}

/-- Common B4 shift block, from 1176 to 1182.  Its shift bounds are explicit:
the residual is positive, so both `2*s0` and `2*s0+e` are below the machine
width. -/
theorem ramEvalSquareGenB4Shift {n w e s0 : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1176)
    (hDiff : s.ctrl rDiff = s0) (hE : s.ctrl rE = e)
    (hOne : s.ctrl rOne = 1) (hOneLt : 1 < w)
    (hres : 1 ≤ w - e - (s0 + s0)) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 6 [] ramEvalSquareGenB4ShiftDataClobbers
        ramEvalSquareGenB4ShiftCtrlClobbers ∧
      y.pc = 1182 ∧
      y.data dCell = (((s.data dCell >>> (s0 + s0)) <<< (s0 + s0 + e)) >>>
        (s0 + s0 + e)) >>> 1 ∧ y.ctrl rTmp2 = s0 + s0 + e := by
  have h1 : s0 + s0 < w := by omega
  have h2 : s0 + s0 + e < w := by omega
  have b1 : s0 + s0 < ctrlBound n w := by apply lt_ctrlBound_of_le_two_mul; omega
  have b2 : s0 + s0 + e < ctrlBound n w := by apply lt_ctrlBound_of_le_two_mul; omega
  have f1176 : solverInstrAt 1176 = .addC rTmp2 rDiff rDiff := rfl
  have f1177 : solverInstrAt 1177 = .shrD dCell dCell rTmp2 := rfl
  have f1178 : solverInstrAt 1178 = .addC rTmp2 rTmp2 rE := rfl
  have f1179 : solverInstrAt 1179 = .shlD dCell dCell rTmp2 := rfl
  have f1180 : solverInstrAt 1180 = .shrD dCell dCell rTmp2 := rfl
  have f1181 : solverInstrAt 1181 = .shrD dCell dCell rOne := rfl
  refine ⟨_,EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, f1176, f1177, f1178, f1179, f1180, f1181, hDiff, hOne, hE, hOneLt, h1, h2, b1, b2]
  all_goals
    intro i hi
    simp only [ramEvalSquareGenB4ShiftDataClobbers, ramEvalSquareGenB4ShiftCtrlClobbers, Finset.mem_singleton] at hi
    simp_all

end Dyadic.RankOne
