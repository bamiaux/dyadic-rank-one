module

public import Dyadic.RankOne.RamEvalBlocks
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

def ramEvalSquareGenB4CmpCtrlClobbers : Finset (Fin 16) := {rCond}
def ramEvalSquareGenB4SubDataClobbers : Finset (Fin 8) := {dCell}

/-- Common comparison instruction at 1172, factored from the Eq and Ne
paths. -/
theorem ramEvalSquareGenB4Cmp {n w : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1172)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 1 [] ∅ ramEvalSquareGenB4CmpCtrlClobbers ∧
      y.pc = 1173 ∧ y.ctrl rCond = if s.ctrl rM = s.ctrl rCursor then 1 else 0 := by
  have f1172 : solverInstrAt 1172 = .cmpEQC rCond rM rCursor := rfl
  refine ⟨_,EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, f1172]
  intro i hi
  simp only [ramEvalSquareGenB4CmpCtrlClobbers, Finset.mem_singleton] at hi
  simp_all

/-- The Eq branch at 1173 executes the correction at 1175. -/
theorem ramEvalSquareGenB4EqBranch {n w : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1173)
    (hcond : s.ctrl rCond = 1) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 2 [] ramEvalSquareGenB4SubDataClobbers ∅ ∧
      y.pc = 1176 ∧ y.data dCell = s.data dCell - s.data dOut := by
  have f1173 : solverInstrAt 1173 = .jumpIfC rCond 1175 := rfl
  have f1175 : solverInstrAt 1175 = .subD dCell dCell dOut := rfl
  refine ⟨_,EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, f1173, f1175, hcond]
  intro i hi
  simp only [ramEvalSquareGenB4SubDataClobbers, Finset.mem_singleton] at hi
  simp_all

/-- The Ne branch skips the correction and reaches 1176 in the same three
instructions as the Eq path. -/
theorem ramEvalSquareGenB4NeBranch {n w : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1173)
    (hcond : s.ctrl rCond = 0) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 2 [] ∅ ∅ ∧
      y.pc = 1176 ∧ y.data dCell = s.data dCell := by
  have f1173 : solverInstrAt 1173 = .jumpIfC rCond 1175 := rfl
  have f1174 : solverInstrAt 1174 = .jump 1176 := rfl
  refine ⟨_,EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, f1173, f1174, hcond]

/-- Composed three-instruction Eq branch for B4. -/
theorem ramEvalSquareGenB4Eq {n w : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1172)
    (hEq : s.ctrl rM = s.ctrl rCursor) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 3 [] ramEvalSquareGenB4SubDataClobbers
        ramEvalSquareGenB4CmpCtrlClobbers ∧
      y.pc = 1176 ∧ y.data dCell = s.data dCell - s.data dOut := by
  obtain ⟨mid, hcmp, hmidpc, hcond⟩ := ramEvalSquareGenB4Cmp s hrun hpc hbd
  have hcondEq : mid.ctrl rCond = 1 := by simpa [hEq] using hcond
  obtain ⟨y, hbr, hypc, hydata⟩ :=
    ramEvalSquareGenB4EqBranch mid hcmp.endpointRunning hmidpc hcondEq
      hcmp.endpointBounded
  have htrans := ramSegmentContract_trans hcmp hbr
  have hmidCell : mid.data dCell = s.data dCell :=
    hcmp.dataFrame dCell (by simp)
  have hmidOut : mid.data dOut = s.data dOut :=
    hcmp.dataFrame dOut (by simp)
  rw [hmidCell, hmidOut] at hydata
  refine ⟨y, ?_, hypc, hydata⟩
  simpa [ramEvalSquareGenB4SubDataClobbers,
    ramEvalSquareGenB4CmpCtrlClobbers] using htrans

/-- Composed three-instruction Ne branch for B4. -/
theorem ramEvalSquareGenB4Ne {n w : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1172)
    (hNe : s.ctrl rM ≠ s.ctrl rCursor) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 3 [] ∅ ramEvalSquareGenB4CmpCtrlClobbers ∧
      y.pc = 1176 ∧ y.data dCell = s.data dCell := by
  obtain ⟨mid, hcmp, hmidpc, hcond⟩ := ramEvalSquareGenB4Cmp s hrun hpc hbd
  have hcondNe : mid.ctrl rCond = 0 := by rw [hcond]; simp [hNe]
  obtain ⟨y, hbr, hypc, hydata⟩ :=
    ramEvalSquareGenB4NeBranch mid hcmp.endpointRunning hmidpc hcondNe
      hcmp.endpointBounded
  have htrans := ramSegmentContract_trans hcmp hbr
  have hmidCell : mid.data dCell = s.data dCell :=
    hcmp.dataFrame dCell (by simp)
  rw [hmidCell] at hydata
  refine ⟨y, ?_, hypc, hydata⟩
  simpa [ramEvalSquareGenB4CmpCtrlClobbers] using htrans

end Dyadic.RankOne
