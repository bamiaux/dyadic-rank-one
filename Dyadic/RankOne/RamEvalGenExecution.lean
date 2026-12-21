module

public import Dyadic.RankOne.RamEvalExternal
public import Dyadic.RankOne.RamEvalB1
public import Dyadic.RankOne.RamEvalB2
public import Dyadic.RankOne.RamEvalB3
public import Dyadic.RankOne.RamEvalB4
public import Dyadic.RankOne.RamEvalGenArithmetic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

def ramEvalSquareGenPreB5DataClobbers : Finset (Fin 8) :=
  ∅ ∪ ramEvalExternalDataClobbers ∪ ramEvalSquareGenB1DataClobbers ∪
    ramEvalExternalDataClobbers ∪ ramEvalSquareGenB2DataClobbers ∪
    ramEvalExternalDataClobbers ∪ ramEvalSquareGenB3DataClobbers ∪
    ramEvalExternalDataClobbers ∪ ramEvalSquareGenB4DataClobbers ∪
    ramEvalExternalDataClobbers

def ramEvalSquareGenPreB5CtrlClobbers : Finset (Fin 16) :=
  ramEvalSquareGenB0CtrlClobbers ∪ ramEvalExternalCtrlClobbers ∪
    ramEvalSquareGenB1CtrlClobbers ∪ ramEvalExternalCtrlClobbers ∪
    ramEvalSquareGenB2CtrlClobbers ∪ ramEvalExternalCtrlClobbers ∪
    ramEvalSquareGenB3CtrlClobbers ∪ ramEvalExternalCtrlClobbers ∪
    ramEvalSquareGenB4CtrlClobbers ∪ ramEvalExternalCtrlClobbers

def ramEvalSquareGenDataClobbers : Finset (Fin 8) :=
  ramEvalSquareGenPreB5DataClobbers ∪ ramEvalSquareGenB5DataClobbers

def ramEvalSquareGenCtrlClobbers : Finset (Fin 16) :=
  ramEvalSquareGenPreB5CtrlClobbers ∪ ramEvalSquareGenB5CtrlClobbers

/-- Compositional execution of B0 through the code-4 center call.  The
individual RAM segments stay opaque at the call site; this theorem exposes
the exact five loads and the state at the B5 cutpoint. -/
theorem ramEvalSquareGenPreB5 {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) (piv sqp k : Fin n)
    (s0 : ℕ) (hgen : ¬ (w - e - (s0 + s0) = 1))
    (hr1 : 1 ≤ w - e - (s0 + s0))
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 918)
    (hDiff : s.ctrl rDiff = 2 * s0 + 2)
    (hW : s.ctrl rW = piv.val) (hM : s.ctrl rM = sqp.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e) (hCur : s.ctrl rCursor = k.val)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (b4start b4out pre : RamState n w),
      steps ≤ 265 ∧
      RamSegmentContract s pre steps
        [triAddr n piv.val piv.val, triAddr n sqp.val k.val,
          triAddr n piv.val sqp.val, triAddr n piv.val k.val,
          triAddr n piv.val k.val]
        ramEvalSquareGenPreB5DataClobbers ramEvalSquareGenPreB5CtrlClobbers ∧
      b4start.pc = 1165 ∧ b4out.pc = 1207 ∧ pre.pc = 1191 ∧
      b4out.data dCell = ramEvalSquareGenB4FullResultCell b4start s0 e ∧
      b4out.data dX = ramEvalSquareGenB4FullResultCell b4start s0 e ∧
      pre.data dX = ramEvalSquareGenB4FullResultCell b4start s0 e ∧
      b4start.ctrl rE = e ∧ b4start.ctrl rM = sqp.val ∧
      b4start.ctrl rCursor = k.val ∧
      truncBV w (w - e) (b4start.data dCell) =
        enc w (centerCoordinate (activeFormAt Q e he.le) piv k) ∧
      truncBV w (w - e) (b4start.data dX) =
        enc w (centerCoordinate (activeFormAt Q e he.le) piv sqp) ∧
      truncBV w (w - e) (b4start.data dOut) =
        enc w ((activeFormAt Q e he.le) s(piv, piv) *
          (activeFormAt Q e he.le) s(sqp, k)) ∧
      b4start.data dOne = s.data dOne ∧
      pre.data dCell =
        (if piv = k then enc w (activeFormAt Q e he.le s(piv, k))
         else enc w (activeFormAt Q e he.le s(piv, k)) >>> 1) ∧
      pre.ctrl rDiff = 4 ∧ pre.ctrl rW = s0 + 1 ∧
      pre.ctrl rI = piv.val ∧ pre.ctrl rRowEnd = k.val ∧
      pre.ctrl rM = sqp.val ∧ pre.ctrl rN = n ∧ pre.ctrl rOne = 1 ∧
      pre.ctrl rE = e ∧ pre.input = s.input ∧ pre.output = s.output ∧
      pre.data dAcc = s.data dAcc := by
  have hwidth : 1 < w := by omega
  have hm1 : 1 ≤ w - e := by omega
  have hmw : w - e ≤ w := by omega
  obtain ⟨b0, hb0, hb0pc, hb0i, hb0row, hb0one⟩ :=
    ramEvalSquareGenB0 s s0 hrun hpc hDiff hOne hbd
  have hb0w : b0.ctrl rW = piv.val := by rw [hb0.ctrlFrame rW (by decide), hW]
  have hb0iVal : b0.ctrl rI = piv.val := by rw [hb0i, hW]
  have hb0rowVal : b0.ctrl rRowEnd = piv.val := by rw [hb0row, hW]
  have hb0m : b0.ctrl rM = sqp.val := by rw [hb0.ctrlFrame rM (by decide), hM]
  have hb0n : b0.ctrl rN = n := by rw [hb0.ctrlFrame rN (by decide), hN]
  have hb0e : b0.ctrl rE = e := by rw [hb0.ctrlFrame rE (by decide), hE]
  have hb0cur : b0.ctrl rCursor = k.val := by rw [hb0.ctrlFrame rCursor (by decide), hCur]
  have hb0input : b0.input = packedInput Q := hb0.inputPreserved.trans hinput
  obtain ⟨steps1, b1, hsteps1, hl1, hl1pc, hl1cell, hl1addr⟩ :=
    ramLoadActPpGen_segment hn hw he Q (a := piv) (b := piv) b0
      hb0.endpointRunning hb0pc hb0iVal hb0rowVal hb0n hb0one hb0e hb0input
      hb0.endpointBounded
  obtain ⟨b2, hb2, hb2pc, hb2x, hb2i, hb2row⟩ :=
    ramEvalSquareGenB1 b1 hl1.endpointRunning hl1pc hl1.endpointBounded
  have hb1m : b1.ctrl rM = sqp.val := by rw [hl1.ctrlFrame rM (by decide), hb0m]
  have hb1cur : b1.ctrl rCursor = k.val := by rw [hl1.ctrlFrame rCursor (by decide), hb0cur]
  have hb1n : b1.ctrl rN = n := by rw [hl1.ctrlFrame rN (by decide), hb0n]
  have hb1one : b1.ctrl rOne = 1 := by rw [hl1.ctrlFrame rOne (by decide), hb0one]
  have hb1e : b1.ctrl rE = e := by rw [hl1.ctrlFrame rE (by decide), hb0e]
  have hb2iVal : b2.ctrl rI = sqp.val := by rw [hb2i, hb1m]
  have hb2rowVal : b2.ctrl rRowEnd = k.val := by rw [hb2row, hb1cur]
  have hb1input : b1.input = packedInput Q := hl1.inputPreserved.trans hb0input
  have hb2n : b2.ctrl rN = n := by
    rw [hb2.ctrlFrame rN (by decide), hb1n]
  have hb2one : b2.ctrl rOne = 1 := by
    rw [hb2.ctrlFrame rOne (by decide), hb1one]
  have hb2e : b2.ctrl rE = e := by
    rw [hb2.ctrlFrame rE (by decide), hb1e]
  have hb2input : b2.input = packedInput Q := hb2.inputPreserved.trans hb1input
  obtain ⟨steps2, b3, hsteps2, hl2, hl2pc, hl2cell, hl2addr⟩ :=
    ramLoadActPab_segment hn hw he Q (a := sqp) (b := k) b2
      hb2.endpointRunning hb2pc hb2iVal hb2rowVal hb2n hb2one hb2e hb2input
      hb2.endpointBounded
  have hb2diff : b2.ctrl rDiff = 2 * s0 + 2 := by
    have h1 := hl1.ctrlFrame rDiff (by decide)
    have h2 := hb2.ctrlFrame rDiff (by decide)
    have h0 := hb0.ctrlFrame rDiff (by decide)
    rw [h2, h1, h0]
    exact hDiff
  have hb2one : b2.ctrl rOne = 1 := by
    have h1 := hl1.ctrlFrame rOne (by decide)
    rw [hb2.ctrlFrame rOne (by decide), h1]
    exact hb0one
  have hb2m : b2.ctrl rM = sqp.val := by rw [hb2.ctrlFrame rM (by decide), hb1m]
  have hshiftW : b3.ctrl rDiff >>> b3.ctrl rOne = s0 + 1 := by
    have hdiff3 : b3.ctrl rDiff = 2 * s0 + 2 := by
      rw [hl2.ctrlFrame rDiff (by decide), hb2.ctrlFrame rDiff (by decide),
        hl1.ctrlFrame rDiff (by decide), hb0.ctrlFrame rDiff (by decide)]
      exact hDiff
    have hone3 : b3.ctrl rOne = 1 := by
      rw [hl2.ctrlFrame rOne (by decide), hb2.ctrlFrame rOne (by decide),
        hl1.ctrlFrame rOne (by decide)]
      exact hb0one
    rw [hdiff3, hone3, Nat.shiftRight_eq_div_pow, pow_one]
    omega
  obtain ⟨b4, hB2, hB2pc, hB2cell, hB2out, hB2tmp, hB2w, hB2diff,
      hB2i, hB2row⟩ := ramEvalSquareGenB2 b3 hl2.endpointRunning hl2pc
        hl2.endpointBounded
  have hb3n : b3.ctrl rN = n := by rw [hl2.ctrlFrame rN (by decide), hb2.ctrlFrame rN (by decide), hb1n]
  have hb3one : b3.ctrl rOne = 1 := by rw [hl2.ctrlFrame rOne (by decide), hb2one]
  have hb3e : b3.ctrl rE = e := by rw [hl2.ctrlFrame rE (by decide), hb2.ctrlFrame rE (by decide), hb1e]
  have hb3m : b3.ctrl rM = sqp.val := by rw [hl2.ctrlFrame rM (by decide), hb2m]
  have hb3input : b3.input = packedInput Q := hl2.inputPreserved.trans hb2input
  have hb3w : b3.ctrl rW = piv.val := by
    rw [hl2.ctrlFrame rW (by decide), hb2.ctrlFrame rW (by decide),
      hl1.ctrlFrame rW (by decide), hb0w]
  have hB2rowVal : b4.ctrl rRowEnd = sqp.val := by rw [hB2row, hb3m]
  have hb4w : b4.ctrl rW = s0 + 1 := by rw [hB2w, hshiftW]
  have hb4n : b4.ctrl rN = n := by rw [hB2.ctrlFrame rN (by decide), hb3n]
  have hb4one : b4.ctrl rOne = 1 := by rw [hB2.ctrlFrame rOne (by decide), hb3one]
  have hb4e : b4.ctrl rE = e := by rw [hB2.ctrlFrame rE (by decide), hb3e]
  have hb4m : b4.ctrl rM = sqp.val := by rw [hB2.ctrlFrame rM (by decide), hb3m]
  have hb4input : b4.input = packedInput Q := hB2.inputPreserved.trans hb3input
  have hB2iVal : b4.ctrl rI = piv.val := by rw [hB2i, hb3w]
  obtain ⟨stepsC2, b5, hc2steps, hc2, hc2route, hc2cell⟩ :=
    ramCenterSeg_segment hn hw he Q (a := piv) (b := sqp) 2 sqp.val (s0 + 1)
      b4 hB2.endpointRunning hB2pc (Or.inr (Or.inl rfl)) hB2diff hB2iVal hB2rowVal
      hb4n hb4one hb4e hb4m hb4w (by norm_num) (fun _ => hwidth)
      (by norm_num) hb4input hB2.endpointBounded
  have hc2pc : b5.pc = 1156 := by simpa using hc2route
  have hb5w : b5.ctrl rW = s0 + 1 := by rw [hc2.ctrlFrame rW (by decide), hb4w]
  have hb5one : b5.ctrl rOne = 1 := by rw [hc2.ctrlFrame rOne (by decide), hb4one]
  have hb5m : b5.ctrl rM = sqp.val := by rw [hc2.ctrlFrame rM (by decide), hb4m]
  have hb5n : b5.ctrl rN = n := by rw [hc2.ctrlFrame rN (by decide), hb4n]
  have hb5e : b5.ctrl rE = e := by rw [hc2.ctrlFrame rE (by decide), hb4e]
  have hb5i : b5.ctrl rI = piv.val := by rw [hc2.ctrlFrame rI (by decide), hB2iVal]
  have hb5input : b5.input = packedInput Q := hc2.inputPreserved.trans hb4input
  have hb5cursorVal : b5.ctrl rCursor = k.val := by
    calc
      b5.ctrl rCursor = b4.ctrl rCursor := hc2.ctrlFrame rCursor (by decide)
      _ = b3.ctrl rCursor := hB2.ctrlFrame rCursor (by decide)
      _ = b2.ctrl rCursor := hl2.ctrlFrame rCursor (by decide)
      _ = b1.ctrl rCursor := hb2.ctrlFrame rCursor (by decide)
      _ = b0.ctrl rCursor := hl1.ctrlFrame rCursor (by decide)
      _ = k.val := hb0cur
  obtain ⟨b6, hb6, hb6pc, hb6x, hb6diff, hb6w, hb6i, hb6row⟩ :=
    ramEvalSquareGenB3 b5 s0 hc2.endpointRunning hc2pc hb5w hb5one
      (by omega) hc2.endpointBounded
  have hb6m : b6.ctrl rM = sqp.val := by rw [hb6.ctrlFrame rM (by decide), hb5m]
  have hb6n : b6.ctrl rN = n := by rw [hb6.ctrlFrame rN (by decide), hb5n]
  have hb6one : b6.ctrl rOne = 1 := by rw [hb6.ctrlFrame rOne (by decide), hb5one]
  have hb6e : b6.ctrl rE = e := by rw [hb6.ctrlFrame rE (by decide), hb5e]
  have hb6iVal : b6.ctrl rI = piv.val := by rw [hb6i, hb5i]
  have hb6input : b6.input = packedInput Q := hb6.inputPreserved.trans hb5input
  have hb6rowVal : b6.ctrl rRowEnd = k.val := by rw [hb6row, hb5cursorVal]
  obtain ⟨stepsC3, b7, hc3steps, hc3, hc3route, hc3cell⟩ :=
    ramCenterSeg_segment hn hw he Q (a := piv) (b := k) 3 sqp.val (s0 + 1)
      b6 hb6.endpointRunning hb6pc (Or.inr (Or.inr (Or.inl rfl))) hb6diff
      hb6iVal hb6rowVal hb6n hb6one hb6e hb6m hb6w (by norm_num)
      (fun _ => hwidth) (by norm_num) hb6input hb6.endpointBounded
  have hc3pc : b7.pc = 1165 := by simpa using hc3route
  have hb7w : b7.ctrl rW = s0 + 1 := by rw [hc3.ctrlFrame rW (by decide), hb6w]
  have hb7one : b7.ctrl rOne = 1 := by rw [hc3.ctrlFrame rOne (by decide), hb6one]
  have hb7e : b7.ctrl rE = e := by rw [hc3.ctrlFrame rE (by decide), hb6e]
  have hb7n : b7.ctrl rN = n := by rw [hc3.ctrlFrame rN (by decide), hb6n]
  have hb7m : b7.ctrl rM = sqp.val := by rw [hc3.ctrlFrame rM (by decide), hb6m]
  have hb7iVal : b7.ctrl rI = piv.val := by rw [hc3.ctrlFrame rI (by decide), hb6iVal]
  have hb7input : b7.input = packedInput Q := hc3.inputPreserved.trans hb6input
  have hb7cursor : b7.ctrl rCursor = k.val := by
    calc
      b7.ctrl rCursor = b6.ctrl rCursor := hc3.ctrlFrame rCursor (by decide)
      _ = b5.ctrl rCursor := hb6.ctrlFrame rCursor (by decide)
      _ = k.val := hb5cursorVal
  obtain ⟨b8, hb8, hb8pc, hb8cell, hb8x, hb8w, hb8diff,
      hb8i, hb8row⟩ := ramEvalSquareGenB4 (s0 := s0) b7 hc3.endpointRunning hc3pc
        hb7w hb7one hb7e hgen hr1 hc3.endpointBounded
  have hb8n : b8.ctrl rN = n := by rw [hb8.ctrlFrame rN (by decide), hb7n]
  have hb8m : b8.ctrl rM = sqp.val := by rw [hb8.ctrlFrame rM (by decide), hb7m]
  have hb8one : b8.ctrl rOne = 1 := by rw [hb8.ctrlFrame rOne (by decide), hb7one]
  have hb8e : b8.ctrl rE = e := by rw [hb8.ctrlFrame rE (by decide), hb7e]
  have hb8iVal : b8.ctrl rI = piv.val := by rw [hb8i, hb7iVal]
  have hb8input : b8.input = packedInput Q := hb8.inputPreserved.trans hb7input
  have hb8rowVal : b8.ctrl rRowEnd = k.val := by rw [hb8row, hb7cursor]
  obtain ⟨stepsC4, pre, hc4steps, hc4, hc4route, hc4cell⟩ :=
    ramCenterSeg_segment hn hw he Q (a := piv) (b := k) 4 sqp.val (s0 + 1)
      b8 hb8.endpointRunning hb8pc (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      hb8diff hb8iVal hb8rowVal hb8n hb8one hb8e hb8m hb8w (by norm_num)
      (fun _ => hwidth) (by norm_num) hb8input hb8.endpointBounded
  have hc4pc : pre.pc = 1191 := by simpa using hc4route
  have hfinalDiff : pre.ctrl rDiff = 4 := by rw [hc4.ctrlFrame rDiff (by decide), hb8diff]
  have hfinalW : pre.ctrl rW = s0 + 1 := by rw [hc4.ctrlFrame rW (by decide), hb8w]
  have hfinalI : pre.ctrl rI = piv.val := (hc4.ctrlFrame rI (by decide)).trans hb8iVal
  have hfinalRow : pre.ctrl rRowEnd = k.val := (hc4.ctrlFrame rRowEnd (by decide)).trans hb8rowVal
  have hfinalM : pre.ctrl rM = sqp.val := by rw [hc4.ctrlFrame rM (by decide), hb8m]
  have hfinalN : pre.ctrl rN = n := by rw [hc4.ctrlFrame rN (by decide), hb8n]
  have hfinalOne : pre.ctrl rOne = 1 := by rw [hc4.ctrlFrame rOne (by decide), hb8one]
  have hfinalE : pre.ctrl rE = e := by rw [hc4.ctrlFrame rE (by decide), hb8e]
  have hfinalCell : pre.data dCell =
      (if piv = k then enc w (activeFormAt Q e he.le s(piv, k))
       else enc w (activeFormAt Q e he.le s(piv, k)) >>> 1) := by
    simpa using hc4cell
  have hfinalX : pre.data dX = ramEvalSquareGenB4FullResultCell b7 s0 e := by
    rw [hc4.dataFrame dX (by decide), hb8x]
  have hb7cell : truncBV w (w - e) (b7.data dCell) =
      enc w (centerCoordinate (activeFormAt Q e he.le) piv k) := by
    rw [show b7.data dCell =
        (if piv = k then enc w ((activeFormAt Q e he.le) s(piv, k))
         else enc w ((activeFormAt Q e he.le) s(piv, k)) >>> 1) by simpa using hc3cell]
    exact truncBV_centerResult hm1 hmw (activeFormAt Q e he.le) piv k
  have hb7x : truncBV w (w - e) (b7.data dX) =
      enc w (centerCoordinate (activeFormAt Q e he.le) piv sqp) := by
    have hframe : b7.data dX = b6.data dX :=
      hc3.dataFrame dX (by decide)
    have hraw : b5.data dCell =
        (if piv = sqp then enc w ((activeFormAt Q e he.le) s(piv, sqp))
         else enc w ((activeFormAt Q e he.le) s(piv, sqp)) >>> 1) := by
      simpa using hc2cell
    rw [hframe, hb6x, hraw]
    simpa using truncBV_centerResult hm1 hmw (activeFormAt Q e he.le) piv sqp
  have hb3x : b3.data dX = b2.data dX :=
    hl2.dataFrame dX (by decide)
  have hb3xValue : b3.data dX = enc w ((activeFormAt Q e he.le) s(piv, piv)) := by
    calc
      b3.data dX = b2.data dX := hb3x
      _ = b1.data dCell := hb2x
      _ = enc w ((activeFormAt Q e he.le) s(piv, piv)) := hl1cell
  have hprod : truncBV w (w - e) (b3.data dCell * b3.data dX) =
      enc w ((activeFormAt Q e he.le) s(sqp, k) *
        (activeFormAt Q e he.le) s(piv, piv)) := by
    rw [truncBV_mul_congr hm1 hmw, hl2cell, hb3xValue,
      truncBV_enc_id hm1 hmw, truncBV_enc_id hm1 hmw,
      truncBV_enc_mul hm1 hmw]
  have hb7outFrame : b7.data dOut = b4.data dOut := by
    calc
      b7.data dOut = b6.data dOut :=
        hc3.dataFrame dOut (by decide)
      _ = b5.data dOut :=
        hb6.dataFrame dOut (by decide)
      _ = b4.data dOut :=
        hc2.dataFrame dOut (by decide)
  have hb7out : truncBV w (w - e) (b7.data dOut) =
      enc w ((activeFormAt Q e he.le) s(piv, piv) *
        (activeFormAt Q e he.le) s(sqp, k)) := by
    rw [hb7outFrame, hB2out, hprod]
    congr 1
    ring
  have htrans01 := ramSegmentContract_trans hb0 hl1
  have htrans012 := ramSegmentContract_trans htrans01 hb2
  have htrans0123 := ramSegmentContract_trans htrans012 hl2
  have htrans01234 := ramSegmentContract_trans htrans0123 hB2
  have htrans012345 := ramSegmentContract_trans htrans01234 hc2
  have htrans0123456 := ramSegmentContract_trans htrans012345 hb6
  have htrans01234567 := ramSegmentContract_trans htrans0123456 hc3
  have htrans012345678 := ramSegmentContract_trans htrans01234567 hb8
  have hb7one : b7.data dOne = s.data dOne := htrans01234567.dataFrame dOne (by decide)
  have htrans0123456789 := ramSegmentContract_trans htrans012345678 hc4
  let steps := 10 + steps1 + 3 + steps2 + 8 + stepsC2 + 9 + stepsC3 + 25 + stepsC4
  have hstepsBound : steps ≤ 265 := by dsimp [steps]; omega
  have hseg : RamSegmentContract s pre steps
      [triAddr n piv.val piv.val, triAddr n sqp.val k.val,
        triAddr n piv.val sqp.val, triAddr n piv.val k.val,
        triAddr n piv.val k.val]
      ramEvalSquareGenPreB5DataClobbers ramEvalSquareGenPreB5CtrlClobbers := by
    simpa [steps, ramEvalSquareGenPreB5DataClobbers,
      ramEvalSquareGenPreB5CtrlClobbers] using htrans0123456789
  refine ⟨steps, b7, b8, pre, hstepsBound, hseg, hc3pc, hb8pc, hc4pc,
    hb8cell, hb8x, hfinalX, hb7e, hb7m, hb7cursor, hb7cell, hb7x, hb7out,
    hb7one, hfinalCell, hfinalDiff, hfinalW,
    hfinalI, hfinalRow, hfinalM, hfinalN, hfinalOne, hfinalE,
    hseg.inputPreserved, hseg.outputPreserved, hseg.dataFrame dAcc (by decide)⟩

/-- Full generic-square execution through B5, assembled from opaque segment
contracts.  The five packed reads, all-prefix safety, and frame conditions
are inherited by sequential composition rather than reproved by unfolding
the instruction-by-instruction state chain. -/
theorem ramEvalSquareGenExecRaw {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) (piv sqp k : Fin n)
    (s0 : ℕ) (h2s : s0 + s0 ≤ w - e)
    (hgen : ¬ (w - e - (s0 + s0) = 1))
    (hr1 : 1 ≤ w - e - (s0 + s0))
    (s : RamState n w) (hrun : s.st = RamStatus.running) (hpc : s.pc = 918)
    (hDiff : s.ctrl rDiff = 2 * s0 + 2) (hW : s.ctrl rW = piv.val)
    (hM : s.ctrl rM = sqp.val) (hN : s.ctrl rN = n)
    (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hCur : s.ctrl rCursor = k.val) (hinput : s.input = packedInput Q)
    (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (b4start b4out pre y : RamState n w),
      steps ≤ 272 ∧
      RamSegmentContract s y steps
        [triAddr n piv.val piv.val, triAddr n sqp.val k.val,
          triAddr n piv.val sqp.val, triAddr n piv.val k.val,
          triAddr n piv.val k.val]
        ramEvalSquareGenDataClobbers ramEvalSquareGenCtrlClobbers ∧
      b4start.pc = 1165 ∧ b4out.pc = 1207 ∧ pre.pc = 1191 ∧ y.pc = 1198 ∧
      b4out.data dCell = ramEvalSquareGenB4FullResultCell b4start s0 e ∧
      pre.data dX = ramEvalSquareGenB4FullResultCell b4start s0 e ∧
      b4start.ctrl rE = e ∧ b4start.ctrl rM = sqp.val ∧
      b4start.ctrl rCursor = k.val ∧
      truncBV w (w - e) (b4start.data dCell) =
        enc w (centerCoordinate (activeFormAt Q e he.le) piv k) ∧
      truncBV w (w - e) (b4start.data dX) =
        enc w (centerCoordinate (activeFormAt Q e he.le) piv sqp) ∧
      truncBV w (w - e) (b4start.data dOut) =
        enc w ((activeFormAt Q e he.le) s(piv, piv) *
          (activeFormAt Q e he.le) s(sqp, k)) ∧
      b4start.data dOne = s.data dOne ∧
      pre.data dCell =
        (if piv = k then enc w (activeFormAt Q e he.le s(piv, k))
         else enc w (activeFormAt Q e he.le s(piv, k)) >>> 1) ∧
      y.data dOut = pre.data dCell + pre.data dX ∧
      y.data dCell = pre.data dCell - pre.data dX ∧
      y.data dX = (pre.data dCell + pre.data dX) * s.data dAcc ∧
      y.ctrl rDiff = s.ctrl rDiff ∧ y.ctrl rW = s.ctrl rW ∧
      y.ctrl rOne = s.ctrl rOne ∧
      pre.ctrl rI = piv.val ∧ pre.ctrl rRowEnd = k.val ∧
      pre.ctrl rM = sqp.val ∧ pre.ctrl rE = e ∧
      pre.ctrl rN = n ∧ pre.ctrl rOne = 1 ∧ pre.ctrl rW = s0 + 1 ∧
      pre.data dAcc = s.data dAcc := by
  obtain ⟨steps, b4start, b4out, pre, hbound, hpre, hb4start, hb4out,
    hprepc, hb4cell, hb4x, hprex, hb4e, hb4m, hb4cur, hb4center,
    hb4xcenter, hb4outcenter, hb4one, hprecell, hdiff, hwpre, hipre, hrowpre,
    hmpre, hnpre, honepre, hepre, hinputpre, houtputpre, haccpre⟩ :=
      ramEvalSquareGenPreB5 hn hw he Q piv sqp k s0 hgen hr1 s hrun hpc
        hDiff hW hM hN hOne hE hCur hinput hbd
  have hs0 : s0 ≤ w := by
    calc
      s0 ≤ s0 + s0 := Nat.le_add_left _ _
      _ ≤ w - e := h2s
      _ ≤ w := Nat.sub_le _ _
  obtain ⟨y, hb5, hb5pc, hb5out, hb5cell, hb5x, hb5diff, hb5w, hb5one⟩ :=
    ramEvalSquareGenB5 pre hn hs0 hpre.endpointRunning hprepc hwpre
      hpre.endpointBounded
  let total := steps + 7
  have htotal := ramSegmentContract_trans hpre hb5
  have htotalBound : total ≤ 272 := by dsimp [total]; omega
  have htotalContract : RamSegmentContract s y total
      [triAddr n piv.val piv.val, triAddr n sqp.val k.val,
        triAddr n piv.val sqp.val, triAddr n piv.val k.val,
        triAddr n piv.val k.val]
      ramEvalSquareGenDataClobbers ramEvalSquareGenCtrlClobbers := by
    simpa [total, ramEvalSquareGenDataClobbers, ramEvalSquareGenCtrlClobbers]
      using htotal
  have hb5acc : pre.data dAcc = s.data dAcc := hpre.dataFrame dAcc (by decide)
  have hyDiff : y.ctrl rDiff = s.ctrl rDiff := by rw [hb5diff, hDiff]
  have hyW : y.ctrl rW = s.ctrl rW := by rw [hb5w, hipre, hW]
  have hyOne : y.ctrl rOne = s.ctrl rOne := by rw [hb5one, hOne]
  refine ⟨total, b4start, b4out, pre, y, htotalBound, htotalContract,
    hb4start, hb4out, hprepc, hb5pc, hb4cell, hprex,
    hb4e, hb4m, hb4cur, hb4center, hb4xcenter, hb4outcenter, hb4one,
    hprecell, hb5out, hb5cell,
    ?_, ?_, ?_, ?_, hipre, hrowpre, hmpre, hepre, hnpre, honepre, hwpre, hb5acc⟩
  · rw [hb5x, hb5acc]
  · exact hyDiff
  · exact hyW
  · exact hyOne
end Dyadic.RankOne
