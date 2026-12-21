module

public import Dyadic.RankOne.RamEvalGenExecution
public import Dyadic.RankOne.RamEvalGenSemantics
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-- Full generic-square evaluation contract at 918. The machine execution is
composed from the opaque B0--B5 segments; its five ordered loads, frame,
prefix-safety and Newton claims all refer to the same `runStepsAt` trace. -/
theorem ramEvalSquareGen_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) (piv sqp k : Fin n)
    (s0 : ℕ) (h2s : s0 + s0 ≤ w - e)
    (hgen : ¬ (w - e - (s0 + s0) = 1))
    (hr1 : 1 ≤ w - e - (s0 + s0))
    (hdiv : 2 ^ (s0 + s0) ∣
      ((squareTarget (activeFormAt Q e he.le) piv) s(sqp, sqp)).val)
    (aInv : Rw (w - e)) (rInv : Rw (w - e - (s0 + s0)))
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 918)
    (hDiff : s.ctrl rDiff = 2 * s0 + 2) (hW : s.ctrl rW = piv.val)
    (hM : s.ctrl rM = sqp.val) (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e) (hCur : s.ctrl rCursor = k.val)
    (hdAcc : s.data dAcc = enc w aInv) (hdOne : s.data dOne = enc w rInv)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 280 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1198 ∧
      y.st = RamStatus.running ∧
      truncBV w (w - e) (y.data dX) =
        enc w (evalLM (activeFormAt Q e he.le)
          (.diagonalSquare piv sqp aInv s0 h2s rInv) k).1 ∧
      truncBV w (w - e) (y.data dCell) =
        enc w (evalLM (activeFormAt Q e he.le)
          (.diagonalSquare piv sqp aInv s0 h2s rInv) k).2 ∧
      loadAddrsAt solverInstrAt steps s =
        [triAddr n piv.val piv.val, triAddr n sqp.val k.val,
         triAddr n piv.val sqp.val, triAddr n piv.val k.val,
         triAddr n piv.val k.val] ∧
      (∀ d : Fin 8, d ≠ dX → d ≠ dCell → d ≠ dOut → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rI → c ≠ rRowEnd → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  classical
  obtain ⟨steps, b4start, b4out, pre, y, hsteps, hcontract,
    hb4pc, hb4outpc, hprepc, hypc, hb4cell, hprex,
    hb4e, hb4m, hb4cursor, hb4center, hb4xcenter, hb4outcenter, hb4one,
    hprecell, hyout, hycell, hyx, hyDiff, hyW, hyOne,
    hpreI, hpreRow, hpreM, hpreE, hpreN,
    hpreOne, hpreW, hpreAcc⟩ :=
      ramEvalSquareGenExecRaw hn hw he Q piv sqp k s0 h2s hgen hr1 s
        hrun hpc hDiff hW hM hN hOne hE hCur hinput hbd

  have hm1 : 1 ≤ w - e := by omega
  have hmw : w - e ≤ w := by omega
  have hresw : w - e - (s0 + s0) ≤ w := by omega
  have hroot : truncBV w (w - e - (s0 + s0)) (b4start.data dOne) = enc w rInv := by
    rw [hb4one, hdOne]
    exact truncBV_enc_id hr1 hresw rInv

  let P := activeFormAt Q e he.le
  let correction : Rw (w - e) :=
    scaleLift (by omega : s0 ≤ w - e)
      (reprLift (by omega : w - e - (s0 + s0) ≤ w - e - s0)
        (rInv * half (doubledEntry
          (fun p => exactDivPowTwo h2s ((squareTarget P piv) p)) sqp k)))
  have hb4semantic := ramEvalSquareGenB4FullResultCell_spec hm1 hmw he.le
    h2s hr1 P piv sqp k hdiv rInv b4start hb4e hb4m hb4cursor
    hb4center hb4xcenter hb4outcenter hroot
  have hcorrection : truncBV w (w - e) (b4out.data dCell) = enc w correction := by
    rw [hb4cell]
    simpa [correction, P] using hb4semantic
  have hz : truncBV w (w - e) (pre.data dX) = enc w correction := by
    rw [hprex]
    rw [← hb4cell]
    exact hcorrection
  have hc : truncBV w (w - e) (pre.data dCell) =
      enc w (centerCoordinate P piv k) := by
    rw [hprecell]
    exact truncBV_centerResult hm1 hmw P piv k
  have ha : truncBV w (w - e) (s.data dAcc) = enc w aInv := by
    rw [hdAcc]
    exact truncBV_enc_id hm1 hmw aInv

  have hsum : truncBV w (w - e) (pre.data dCell + pre.data dX) =
      enc w (centerCoordinate P piv k + correction) := by
    rw [truncBV_add_congr hm1 hmw, hc, hz, truncBV_enc_add hm1 hmw]
  have hsub : truncBV w (w - e) (pre.data dCell - pre.data dX) =
      enc w (centerCoordinate P piv k - correction) := by
    rw [truncBV_sub_congr hm1 hmw, hc, hz, truncBV_enc_sub hm1 hmw]
  have hmul : truncBV w (w - e)
      ((pre.data dCell + pre.data dX) * s.data dAcc) =
      enc w ((centerCoordinate P piv k + correction) * aInv) := by
    rw [truncBV_mul_congr hm1 hmw, hsum, ha, truncBV_enc_mul hm1 hmw]

  have heval : evalLM P (.diagonalSquare piv sqp aInv s0 h2s rInv) k =
      (aInv * (centerCoordinate P piv k + correction),
        centerCoordinate P piv k - correction) := by
    simp [evalLM, P, correction, hgen]

  have hdataFrame : ∀ d : Fin 8, d ≠ dX → d ≠ dCell → d ≠ dOut →
      y.data d = s.data d := by
    intro d hdx hdc hdo
    have hnot : d ∉ ramEvalSquareGenDataClobbers := by
      simp [ramEvalSquareGenDataClobbers, ramEvalSquareGenPreB5DataClobbers,
        ramEvalExternalDataClobbers,
        ramEvalSquareGenB1DataClobbers, ramEvalSquareGenB2DataClobbers,
        ramEvalSquareGenB3DataClobbers, ramEvalSquareGenB4DataClobbers,
        ramEvalSquareGenB5DataClobbers, ramEvalSquareGenB4PrefixDataClobbers,
        ramEvalSquareGenB4ShiftDataClobbers, ramEvalSquareGenB4FinishDataClobbers,
        hdx, hdc, hdo]
    exact hcontract.dataFrame d hnot

  have hctrlFrame : ∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp →
      c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rI → c ≠ rRowEnd →
      y.ctrl c = s.ctrl c := by
    intro c hc hhi htmp htmp2 hmid haddr hi hrow
    by_cases hdiff : c = rDiff
    · subst c
      exact hyDiff
    · by_cases hwreg : c = rW
      · subst c
        exact hyW
      · by_cases hone : c = rOne
        · subst c
          exact hyOne
        · have hnot : c ∉ ramEvalSquareGenCtrlClobbers := by
            simp [ramEvalSquareGenCtrlClobbers,
              ramEvalSquareGenPreB5CtrlClobbers,
              ramEvalSquareGenB0CtrlClobbers, ramEvalExternalCtrlClobbers,
              ramEvalSquareGenB1CtrlClobbers, ramEvalSquareGenB2CtrlClobbers,
              ramEvalSquareGenB3CtrlClobbers, ramEvalSquareGenB4CtrlClobbers,
              ramEvalSquareGenB5CtrlClobbers, ramEvalSquareGenB4PrefixCtrlClobbers,
              ramEvalSquareGenB4ShiftCtrlClobbers, ramEvalSquareGenB4FinishCtrlClobbers,
              hdiff, hwreg, hone, hc, hhi, htmp, htmp2, hmid, haddr, hi, hrow]
          exact hcontract.ctrlFrame c hnot

  refine ⟨steps, y, by omega, hcontract.execution, hypc, hcontract.endpointRunning,
    ?_, ?_, hcontract.exactLoads, hdataFrame, hctrlFrame, hcontract.noStores,
    hcontract.inputPreserved, hcontract.outputPreserved, hcontract.endpointBounded,
    hcontract.prefixRunning, (fun q hq => (hcontract.prefixPcSafe q hq).2),
    (fun q hq => (hcontract.prefixPcSafe q hq).1), hcontract.newtonEntriesZero⟩
  · rw [hyx]
    rw [hmul]
    simp only [P] at heval ⊢
    rw [heval]
    congr 1
    ring
  · rw [hycell]
    rw [hsub]
    simp only [P] at heval ⊢
    rw [heval]

end Dyadic.RankOne
