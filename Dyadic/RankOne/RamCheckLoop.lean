module

public import Dyadic.RankOne.RamCheckContext
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-! ## Small loop-control segments for the strict triangular verifier

The cell contracts deliberately end at PC 795.  These two contracts expose
the intervening loop control without unfolding any evaluator or comparison
block. -/

/-- At an inner-loop cursor below the dimension, the two real guard
instructions transfer PC 795 to the coefficient dispatch at PC 799. -/
theorem ramCheckEnterColumn {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 795)
    (hcursor : s.ctrl rCursor < s.ctrl rN) (hbd : CtrlBounded s) :
    ∃ y, RamSegmentContract s y 2 [] ∅ {rCond} ∧
      y.pc = 799 ∧ y.ctrl rCursor = s.ctrl rCursor ∧
      y.ctrl rLo = s.ctrl rLo := by
  refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_795, solverInstrAt_796, hcursor]
  intro i hi
  simp [Finset.mem_singleton] at hi
  simp_all

/-- On the terminal inner guard, the row counter advances once and control
returns to PC 791.  The caller supplies the semantic terminal condition
`cursor = n`; the source execution itself checks that condition. -/
theorem ramCheckAdvanceRow {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 795)
    (hcursor : s.ctrl rCursor = s.ctrl rN)
    (hone : s.ctrl rOne = 1) (hrow : s.ctrl rLo + 1 < ctrlBound n w)
    (hbd : CtrlBounded s) :
    ∃ y, RamSegmentContract s y 4 [] ∅ {rCond, rLo} ∧
      y.pc = 791 ∧ y.ctrl rLo = s.ctrl rLo + 1 ∧
      y.ctrl rCursor = s.ctrl rCursor := by
  refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_795, solverInstrAt_796, solverInstrAt_797, solverInstrAt_798, hcursor,
      hone, hrow, lt_self_iff_false]
  intro i hi
  simp [Finset.mem_insert] at hi
  simp_all

end Dyadic.RankOne
