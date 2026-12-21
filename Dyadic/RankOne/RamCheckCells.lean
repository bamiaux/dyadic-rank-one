module

public import Dyadic.RankOne.RamCheck
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

@[simp] theorem solverInstrAt_847 : solverInstrAt 847 = .mulD dX dTmp dX := rfl
@[simp] theorem solverInstrAt_848 : solverInstrAt 848 = .mulD dOut dSh1 dCell := rfl
@[simp] theorem solverInstrAt_849 : solverInstrAt 849 = .addD dX dX dOut := rfl
@[simp] theorem solverInstrAt_850 : solverInstrAt 850 = .movD dX dX := rfl
@[simp] theorem solverInstrAt_851 : solverInstrAt 851 = .movC rI rLo := rfl
@[simp] theorem solverInstrAt_852 : solverInstrAt 852 = .movC rRowEnd rCursor := rfl

/-! ## Cross-coefficient checker arm

The off-diagonal arm multiplies the retained first pair with the newly
evaluated pair, adds the two products, reads the active target coefficient,
and then shares the comparison suffix with the diagonal arm.
-/

/-- Compute the two products for one strict upper-triangular coefficient and
prepare its actual packed target access. -/
theorem ramCheckCrossProductEntry {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 847)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 6 [] ({dX} ∪ {dOut})
        ({rI} ∪ {rRowEnd}) ∧
      y.pc = 853 ∧
      y.data dX = s.data dTmp * s.data dX + s.data dSh1 * s.data dCell ∧
      y.ctrl rI = s.ctrl rLo ∧ y.ctrl rRowEnd = s.ctrl rCursor ∧
      runningPcVisitsAt solverInstrAt 896 6 s = 0 := by
  refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_847, solverInstrAt_848, solverInstrAt_849, solverInstrAt_850,
      solverInstrAt_851, solverInstrAt_852, runningPcVisitsAt, true_and]
  all_goals
    intro i hi
    simp at hi
    simp_all

def ramCheckCrossTargetCtrlClobbers : Finset (Fin 16) :=
  {rCond, rHi, rTmp, rTmp2, rMid, rAddr}

/-- Package the off-diagonal packed-input access as a segment contract. -/
theorem ramCheckCrossTargetSegment {n w e : ℕ} (hn : 1 ≤ n)
    (hw : 1 ≤ w) (he : e < w) (Q : FormalQuadraticForm n w)
    {a b : Fin n} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 853)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ steps y, steps ≤ 15 ∧
      RamSegmentContract s y steps [triAddr n a.val b.val] {dCell}
        ramCheckCrossTargetCtrlClobbers ∧
      y.pc = 894 ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      runningPcVisitsAt solverInstrAt 896 steps s = 0 := by
  obtain ⟨steps, y, hsteps, hfin, hpcY, hyrun, hcell, haddr, hloads,
      hdata, hctrl, hstores, hinput', houtput', hbd', hpreRun,
      hpreNe, hpreLt, hpreLt896, hnewton⟩ :=
    ramLoadActTargCross_correct hn hw he Q s hrun hpc ha hb hN hOne hE
      hinput hbd
  have hcontract : RamSegmentContract s y steps [triAddr n a.val b.val]
      {dCell} ramCheckCrossTargetCtrlClobbers := by
    refine ⟨hfin, hyrun, hbd', by omega, hinput', houtput', hloads,
      hstores, ?_, ?_, hpreRun, ?_, hnewton⟩
    · intro d hd
      have hne : d ≠ dCell := by
        intro heq
        subst d
        exact hd (by simp)
      exact hdata d hne
    · intro c hc
      have hc' : c ≠ rCond ∧ c ≠ rHi ∧ c ≠ rTmp ∧ c ≠ rTmp2 ∧
          c ≠ rMid ∧ c ≠ rAddr := by
        simpa [ramCheckCrossTargetCtrlClobbers, Finset.mem_insert,
          Finset.mem_singleton] using hc
      exact hctrl c hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2.1
        hc'.2.2.2.2.1 hc'.2.2.2.2.2
    · intro q hq
      exact ⟨hpreLt q hq, hpreNe q hq⟩
  have hnoCompare := runningPcVisitsAt_eq_zero_of_pc_ne solverInstrAt 896
    steps s (fun q hq => by
      have h := hpreLt896 q hq
      omega)
  exact ⟨steps, y, hsteps, hcontract, hpcY, hcell, haddr, hnoCompare⟩

def ramCheckCrossCellDataClobbers : Finset (Fin 8) :=
  (({dX} ∪ {dOut}) ∪ {dCell}) ∪ ramCheckCompareDataClobbers
def ramCheckCrossCellCtrlClobbers : Finset (Fin 16) :=
  (({rI} ∪ {rRowEnd}) ∪ ramCheckCrossTargetCtrlClobbers) ∪
    ramCheckCompareCtrlClobbers

/-- Execute one off-diagonal candidate check, using the retained first pair
and the freshly evaluated second pair. The sum, target read and comparison
form one certified execution, with exactly one logical target load. -/
theorem ramCheckCrossCell {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w)
    (params : CandidateBranch n (w - e)) (i j : Fin n) (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 847)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hLo : s.ctrl rLo = i.val) (hCursor : s.ctrl rCursor = j.val)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s)
    (hfirstLeft : truncBV w (w - e) (s.data dSh1) =
      enc w (evalLM (activeFormAt Q e he.le) params i).1)
    (hfirstRight : truncBV w (w - e) (s.data dTmp) =
      enc w (evalLM (activeFormAt Q e he.le) params i).2)
    (hsecondLeft : truncBV w (w - e) (s.data dX) =
      enc w (evalLM (activeFormAt Q e he.le) params j).1)
    (hsecondRight : truncBV w (w - e) (s.data dCell) =
      enc w (evalLM (activeFormAt Q e he.le) params j).2) :
    ∃ steps y, steps ≤ 28 ∧
      RamSegmentContract s y steps [triAddr n i.val j.val]
        ramCheckCrossCellDataClobbers ramCheckCrossCellCtrlClobbers ∧
      y.pc = 795 ∧ y.ctrl rCursor = j.val + 1 ∧
      (y.data dZero = if
        (evalLM (activeFormAt Q e he.le) params i).1 *
            (evalLM (activeFormAt Q e he.le) params j).2 +
          (evalLM (activeFormAt Q e he.le) params j).1 *
            (evalLM (activeFormAt Q e he.le) params i).2 =
              activeFormAt Q e he.le s(i, j)
        then s.data dZero else BitVec.ofNat w 0) ∧
      runningPcVisitsAt solverInstrAt 896 steps s = 1 := by
  obtain ⟨prod, hprod, hprodPc, hprodValue, hprodI, hprodRowEnd,
      hprodVisit⟩ :=
    ramCheckCrossProductEntry hrun hpc hbd
  have hprodIdx : prod.ctrl rI = i.val := by rw [hprodI, hLo]
  have hprodCol : prod.ctrl rRowEnd = j.val := by rw [hprodRowEnd, hCursor]
  have hprodN : prod.ctrl rN = n := by
    rw [hprod.ctrlFrame rN (by decide)]
    exact hN
  have hprodOne : prod.ctrl rOne = 1 := by
    rw [hprod.ctrlFrame rOne (by decide)]
    exact hOne
  have hprodE : prod.ctrl rE = e := by
    rw [hprod.ctrlFrame rE (by decide)]
    exact hE
  obtain ⟨loadSteps, target, hloadSteps, hload, hloadPc, htarget, haddr,
      hloadVisit⟩ :=
    ramCheckCrossTargetSegment hn hw he Q hprod.endpointRunning hprodPc
      hprodIdx hprodCol hprodN hprodOne hprodE
      (hprod.inputPreserved.trans hinput) hprod.endpointBounded
  have htargetX : target.data dX = prod.data dX := by
    exact hload.dataFrame dX (by decide)
  have htargetE : target.ctrl rE = e := by
    rw [hload.ctrlFrame rE (by decide)]
    exact hprodE
  have htargetOne : target.ctrl rOne = 1 := by
    rw [hload.ctrlFrame rOne (by decide)]
    exact hprodOne
  have htargetCursor : target.ctrl rCursor = j.val := by
    rw [hload.ctrlFrame rCursor (by decide)]
    rw [hprod.ctrlFrame rCursor (by decide)]
    exact hCursor
  have hinc : target.ctrl rCursor + 1 < ctrlBound n w := by
    rw [htargetCursor]
    exact lt_of_le_of_lt (by omega : j.val + 1 ≤ n) (n_lt_ctrlBound n w)
  have hm1 : 1 ≤ w - e := by omega
  have hmw : w - e ≤ w := by omega
  have hcross : truncBV w (w - e)
      (s.data dTmp * s.data dX + s.data dSh1 * s.data dCell) =
      enc w ((evalLM (activeFormAt Q e he.le) params i).2 *
        (evalLM (activeFormAt Q e he.le) params j).1 +
        (evalLM (activeFormAt Q e he.le) params i).1 *
        (evalLM (activeFormAt Q e he.le) params j).2) := by
    exact truncBV_crossSum_eq_enc hm1 hmw _ _ _ _ _ _ _ _
      hfirstRight hsecondLeft hfirstLeft hsecondRight
  have hcross' : truncBV w (w - e)
      (s.data dTmp * s.data dX + s.data dSh1 * s.data dCell) =
      enc w ((evalLM (activeFormAt Q e he.le) params i).1 *
          (evalLM (activeFormAt Q e he.le) params j).2 +
        (evalLM (activeFormAt Q e he.le) params j).1 *
          (evalLM (activeFormAt Q e he.le) params i).2) := by
    rw [hcross]
    apply congrArg (enc w)
    ring
  have hsem :
      ((target.data dX <<< target.ctrl rE) >>> target.ctrl rE =
        target.data dCell) ↔
      (evalLM (activeFormAt Q e he.le) params i).1 *
          (evalLM (activeFormAt Q e he.le) params j).2 +
        (evalLM (activeFormAt Q e he.le) params j).1 *
          (evalLM (activeFormAt Q e he.le) params i).2 =
            activeFormAt Q e he.le s(i, j) := by
    rw [htargetE, htargetX, hprodValue]
    exact shiftedValue_eq_iff he
      (s.data dTmp * s.data dX + s.data dSh1 * s.data dCell)
      (target.data dCell) _ _ hcross' htarget
  have hcompare := ramCheckCompareSuffix hload.endpointRunning hloadPc
    (by omega : target.ctrl rE < w) htargetOne hinc hload.endpointBounded
  dsimp only at hcompare
  by_cases hgood :
      (evalLM (activeFormAt Q e he.le) params i).1 *
          (evalLM (activeFormAt Q e he.le) params j).2 +
        (evalLM (activeFormAt Q e he.le) params j).1 *
          (evalLM (activeFormAt Q e he.le) params i).2 =
            activeFormAt Q e he.le s(i, j)
  · have heq :
        (target.data dX <<< target.ctrl rE) >>> target.ctrl rE =
          target.data dCell := hsem.mpr hgood
    rcases hcompare with ⟨_, out, hout, houtPc, houtCursor, houtFlag, hvisit⟩ |
      ⟨hncheck, _, _, _, _, _, _⟩
    · let hbase := ramSegmentContract_trans hprod hload
      have hfinal := ramSegmentContract_trans hbase hout
      have hflag : target.data dZero = s.data dZero := by
        rw [hload.dataFrame dZero (by decide)]
        exact hprod.dataFrame dZero (by decide)
      have hresult : out.data dZero = s.data dZero := by rw [houtFlag, hflag]
      have hcontract : RamSegmentContract s out (6 + loadSteps + 6)
          [triAddr n i.val j.val] ramCheckCrossCellDataClobbers
          ramCheckCrossCellCtrlClobbers := by
        simpa [ramCheckCrossCellDataClobbers, ramCheckCrossCellCtrlClobbers,
          ramCheckCrossTargetCtrlClobbers, ramCheckCompareDataClobbers,
          ramCheckCompareCtrlClobbers] using hfinal
      have hvisits : runningPcVisitsAt solverInstrAt 896
          (6 + loadSteps + 6) s = 1 := by
        rw [show 6 + loadSteps + 6 = 6 + (loadSteps + 6) by omega,
          runningPcVisitsAt_add, hprod.execution, hprodVisit,
          runningPcVisitsAt_add, hload.execution, hloadVisit, hvisit]
      refine ⟨6 + loadSteps + 6, out, ?_, hcontract, houtPc, ?_, ?_⟩
      · omega
      · rw [houtCursor, htargetCursor]
      · exact ⟨by simpa [hgood] using hresult, hvisits⟩
    · exact False.elim (hncheck heq)
  · have hneq :
        (target.data dX <<< target.ctrl rE) >>> target.ctrl rE ≠
          target.data dCell := fun heq => hgood (hsem.mp heq)
    rcases hcompare with ⟨hcheck, _, _, _, _, _, _⟩ |
      ⟨_, out, hout, houtPc, houtCursor, houtFlag, hvisit⟩
    · exact False.elim (hgood (hsem.mp hcheck))
    · let hbase := ramSegmentContract_trans hprod hload
      have hfinal := ramSegmentContract_trans hbase hout
      have hcontract : RamSegmentContract s out (6 + loadSteps + 7)
          [triAddr n i.val j.val] ramCheckCrossCellDataClobbers
          ramCheckCrossCellCtrlClobbers := by
        simpa [ramCheckCrossCellDataClobbers, ramCheckCrossCellCtrlClobbers,
          ramCheckCrossTargetCtrlClobbers, ramCheckCompareDataClobbers,
          ramCheckCompareCtrlClobbers] using hfinal
      have hvisits : runningPcVisitsAt solverInstrAt 896
          (6 + loadSteps + 7) s = 1 := by
        rw [show 6 + loadSteps + 7 = 6 + (loadSteps + 7) by omega,
          runningPcVisitsAt_add, hprod.execution, hprodVisit,
          runningPcVisitsAt_add, hload.execution, hloadVisit, hvisit]
      refine ⟨6 + loadSteps + 7, out, ?_, hcontract, houtPc, ?_, ?_⟩
      · omega
      · rw [houtCursor, htargetCursor]
      · exact ⟨by simpa [hgood] using houtFlag, hvisits⟩

end Dyadic.RankOne
