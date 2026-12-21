module

public import Dyadic.RankOne.RamEvalBlocks
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

def ramEvalSquareGenB5DataClobbers : Finset (Fin 8) := {dOut, dCell, dX}
def ramEvalSquareGenB5CtrlClobbers : Finset (Fin 16) := {rDiff, rW, rOne}

/-- Final setup block of the generic square evaluation path, from 1191 to
1198.  Its output is the numerator pair consumed by the last center call. -/
theorem ramEvalSquareGenB5 {n w s0 : ℕ} (s : RamState n w)
    (hn : 1 ≤ n) (hs0 : s0 ≤ w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1191)
    (hW : s.ctrl rW = s0 + 1) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 7 [] ramEvalSquareGenB5DataClobbers
        ramEvalSquareGenB5CtrlClobbers ∧
      y.pc = 1198 ∧
      y.data dOut = s.data dCell + s.data dX ∧
      y.data dCell = s.data dCell - s.data dX ∧
      y.data dX = (s.data dCell + s.data dX) * s.data dAcc ∧
      y.ctrl rDiff = 2 * s0 + 2 ∧
      y.ctrl rW = s.ctrl rI ∧ y.ctrl rOne = 1 := by
  have bound : 2 * s0 + 2 < ctrlBound n w := by
    apply lt_ctrlBound_of_le_two_mul; omega
  have twice : s.ctrl rW + s.ctrl rW = 2 * s0 + 2 := by omega
  have f1191 : solverInstrAt 1191 = .addC rDiff rW rW := rfl
  have f1192 : solverInstrAt 1192 = .movC rW rI := rfl
  have f1193 : solverInstrAt 1193 = .addD dOut dCell dX := rfl
  have f1194 : solverInstrAt 1194 = .subD dCell dCell dX := rfl
  have f1195 : solverInstrAt 1195 = .mulD dX dOut dAcc := rfl
  have f1196 : solverInstrAt 1196 = .constC rOne 1 := rfl
  have f1197 : solverInstrAt 1197 = .jump 1198 := rfl
  refine ⟨_,EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, f1191, f1192, f1193, f1194, f1195, f1196, f1197, bound, twice,
      show 1 < ctrlBound n w by have := le_512_ctrlBound n w; omega]
  all_goals
    intro i hi
    simp only [ramEvalSquareGenB5DataClobbers, ramEvalSquareGenB5CtrlClobbers, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    obtain ⟨a,b,c⟩ := hi; simp [a,b,c]

end Dyadic.RankOne
