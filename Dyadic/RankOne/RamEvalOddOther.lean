module

public import Dyadic.RankOne.RamEvalOddPivot

@[expose] public section

namespace Dyadic.RankOne

/-- Compatibility specialization of the unified odd-cross evaluator. -/
theorem ramEvalOddOther_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (i j k : Fin n) (t u : Rw (w - e))
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 918)
    (hDiff : s.ctrl rDiff = 0) (hW : s.ctrl rW = i.val)
    (hM : s.ctrl rM = j.val) (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e) (hCur : s.ctrl rCursor = k.val)
    (hdAcc : s.data dAcc = enc w t) (hdOne : s.data dOne = enc w u)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s)
    (hikv : i.val ≠ k.val) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 130 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1198 ∧
      y.st = RamStatus.running ∧
      truncBV w (w - e) (y.data dX) =
        enc w (evalLM (activeFormAt Q e he.le) (.oddCross i j t u) k).1 ∧
      truncBV w (w - e) (y.data dCell) =
        enc w (evalLM (activeFormAt Q e he.le) (.oddCross i j t u) k).2 ∧
      loadAddrsAt solverInstrAt steps s =
        [triAddr n i.val k.val, triAddr n j.val k.val, triAddr n i.val i.val,
         triAddr n i.val k.val] ∧
      (∀ d : Fin 8, d ≠ dX → d ≠ dCell → d ≠ dOut → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rI → c ≠ rRowEnd → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  have _legacyCase := hikv
  exact ramEvalOdd_correct hn hw he Q i j k t u s hrun hpc hDiff hW hM hN hOne hE hCur
    hdAcc hdOne hinput hbd

end Dyadic.RankOne
