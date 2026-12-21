module

public import Dyadic.RankOne.RamEvalB4Prefix
public import Dyadic.RankOne.RamEvalB4Branch
public import Dyadic.RankOne.RamEvalB4Shift
public import Dyadic.RankOne.RamEvalB4Finish
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

def ramEvalSquareGenB4DataClobbers : Finset (Fin 8) :=
  (((ramEvalSquareGenB4PrefixDataClobbers ∪ {dCell}) ∪
    ramEvalSquareGenB4ShiftDataClobbers) ∪ ramEvalSquareGenB4FinishDataClobbers)
def ramEvalSquareGenB4CtrlClobbers : Finset (Fin 16) :=
  (((ramEvalSquareGenB4PrefixCtrlClobbers ∪ {rCond}) ∪
    ramEvalSquareGenB4ShiftCtrlClobbers) ∪ ramEvalSquareGenB4FinishCtrlClobbers)

def ramEvalSquareGenB4PrefixCell {n w : ℕ} (s : RamState n w) : BitVec w :=
  (((s.data dCell * s.data dX) + (s.data dCell * s.data dX)) <<< s.ctrl rE) >>>
    s.ctrl rE - s.data dOut

def ramEvalSquareGenB4BranchCell {n w : ℕ} (s : RamState n w) : BitVec w :=
  if s.ctrl rM = s.ctrl rCursor then
    s.data dCell - s.data dOut
  else s.data dCell

def ramEvalSquareGenB4ShiftCell {n w : ℕ} (s : RamState n w) (s0 e : ℕ) : BitVec w :=
  ((((ramEvalSquareGenB4BranchCell s >>> (s0 + s0)) <<< (s0 + s0 + e)) >>>
    (s0 + s0 + e)) >>> 1)

def ramEvalSquareGenB4ResultCell {n w : ℕ} (s : RamState n w) (s0 e : ℕ) : BitVec w :=
  let t := s0 + s0 + e
  let v := ramEvalSquareGenB4ShiftCell s s0 e * s.data dOne
  ((v <<< t) >>> t) <<< s0

def ramEvalSquareGenB4FullResultCell {n w : ℕ} (s : RamState n w)
    (s0 e : ℕ) : BitVec w :=
  let base := ramEvalSquareGenB4PrefixCell s
  let selected := if s.ctrl rM = s.ctrl rCursor then base - s.data dOut else base
  let shifted := (((selected >>> (s0 + s0)) <<< (s0 + s0 + e)) >>>
    (s0 + s0 + e)) >>> 1
  let t := s0 + s0 + e
  let v := shifted * s.data dOne
  ((v <<< t) >>> t) <<< s0

/-- Compare, then execute the common three-instruction branch body.  Both
branches have the same instruction count and are exposed behind one opaque
segment contract. -/
theorem ramEvalSquareGenB4Select {n w : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1172)
    (hbd : CtrlBounded s) :
    ∃ b : RamState n w,
      RamSegmentContract s b 3 [] {dCell} {rCond} ∧
      b.pc = 1176 ∧
      b.data dCell = ramEvalSquareGenB4BranchCell s := by
  obtain ⟨mid, hcmp, hmidpc, hcond⟩ := ramEvalSquareGenB4Cmp s hrun hpc hbd
  have hM : mid.ctrl rM = s.ctrl rM := by
    exact hcmp.ctrlFrame rM (by decide)
  have hCursor : mid.ctrl rCursor = s.ctrl rCursor := by
    exact hcmp.ctrlFrame rCursor (by decide)
  have hCell : mid.data dCell = s.data dCell :=
    hcmp.dataFrame dCell (by simp)
  have hOut : mid.data dOut = s.data dOut :=
    hcmp.dataFrame dOut (by simp)
  by_cases heq : s.ctrl rM = s.ctrl rCursor
  · have hcondEq : mid.ctrl rCond = 1 := by
      rw [hcond]
      simp [heq]
    obtain ⟨b, hbr, hbpc, hbdata⟩ :=
      ramEvalSquareGenB4EqBranch mid hcmp.endpointRunning hmidpc hcondEq
        hcmp.endpointBounded
    have hdata : b.data dCell = s.data dCell - s.data dOut := by
      rw [hCell, hOut] at hbdata
      exact hbdata
    have htrans := ramSegmentContract_trans hcmp hbr
    refine ⟨b, ?_, hbpc, ?_⟩
    · simpa [ramEvalSquareGenB4CmpCtrlClobbers,
        ramEvalSquareGenB4SubDataClobbers] using htrans
    · simpa [ramEvalSquareGenB4BranchCell, heq] using hdata
  · have hcondNe : mid.ctrl rCond = 0 := by
      rw [hcond]
      simp [heq]
    obtain ⟨b, hbr, hbpc, hbdata⟩ :=
      ramEvalSquareGenB4NeBranch mid hcmp.endpointRunning hmidpc hcondNe
        hcmp.endpointBounded
    have hdata : b.data dCell = s.data dCell := by
      rw [hCell] at hbdata
      exact hbdata
    have htrans := ramSegmentContract_trans hcmp hbr
    have hwide : RamSegmentContract s b 3 [] {dCell} {rCond} := by
      simpa [ramEvalSquareGenB4CmpCtrlClobbers] using
        ramSegmentContract_weaken htrans (by simp)
          (by simp [ramEvalSquareGenB4CmpCtrlClobbers])
    refine ⟨b, hwide, hbpc, ?_⟩
    simpa [ramEvalSquareGenB4BranchCell, heq] using hdata

/-- B4 from its shared prefix at 1165 through the second center call at 1207.
The Eq/Ne divergence is composed through the independently compiled selector. -/
theorem ramEvalSquareGenB4 {n w e s0 : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1165)
    (hW : s.ctrl rW = s0 + 1)
    (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hgen : ¬ (w - e - (s0 + s0) = 1))
    (hr1 : 1 ≤ w - e - (s0 + s0)) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 25 [] ramEvalSquareGenB4DataClobbers
        ramEvalSquareGenB4CtrlClobbers ∧
      y.pc = 1207 ∧
      y.data dCell = ramEvalSquareGenB4FullResultCell s s0 e ∧
      y.data dX = ramEvalSquareGenB4FullResultCell s s0 e ∧
      y.ctrl rW = s0 + 1 ∧
      y.ctrl rDiff = 4 ∧ y.ctrl rI = s.ctrl rI ∧
      y.ctrl rRowEnd = s.ctrl rCursor := by
  have hsub : s.ctrl rOne ≤ s.ctrl rW := by rw [hW, hOne]; omega
  obtain ⟨p, hp, hppc, hpCell, hpDiff, _⟩ :=
    ramEvalSquareGenB4Prefix s hrun hpc hsub (by rw [hE]; omega) hbd
  have hDiff : p.ctrl rDiff = s0 := by
    rw [hpDiff, hW, hOne]
    omega
  have hE' : p.ctrl rE = e := by
    have := hp.ctrlFrame rE (by decide)
    rw [this, hE]
  have hOne' : p.ctrl rOne = 1 := by
    have := hp.ctrlFrame rOne (by decide)
    rw [this, hOne]
  have hres : 1 ≤ w - e - (s0 + s0) := hr1
  have hresTwo : 2 ≤ w - e - (s0 + s0) := by omega
  have hOneLt : 1 < w := by omega
  obtain ⟨b, hb, hbpc, hbCell⟩ := ramEvalSquareGenB4Select p
    hp.endpointRunning hppc hp.endpointBounded
  have hbdiff : b.ctrl rDiff = s0 := (hb.ctrlFrame rDiff (by decide)).trans hDiff
  have hbe : b.ctrl rE = e := (hb.ctrlFrame rE (by decide)).trans hE'
  have hbone : b.ctrl rOne = 1 := (hb.ctrlFrame rOne (by decide)).trans hOne'
  obtain ⟨c, hc, hcpc, hcCell, hcTmp⟩ := ramEvalSquareGenB4Shift b
    hb.endpointRunning hbpc hbdiff hbe hbone hOneLt hres hb.endpointBounded
  have hcDiff : c.ctrl rDiff = s0 := (hc.ctrlFrame rDiff (by decide)).trans hbdiff
  have hcOne : c.ctrl rOne = 1 := (hc.ctrlFrame rOne (by decide)).trans hbone
  have hcTmp' : c.ctrl rTmp2 = 2 * s0 + e := by rw [hcTmp]; omega
  obtain ⟨y, hy, hypc, hyCell, hyX, hyW, hyDiff, hyI, hyRow⟩ :=
    ramEvalSquareGenB4Finish c hc.endpointRunning hcpc hcDiff hcTmp' hcOne hres
      hc.endpointBounded
  have hcellEq : y.data dCell = ramEvalSquareGenB4ResultCell p s0 e := by
    rw [hyCell, hcCell]
    simp only [ramEvalSquareGenB4ResultCell, ramEvalSquareGenB4ShiftCell]
    rw [hbCell]
    rw [hc.dataFrame dOne (by decide), hb.dataFrame dOne (by decide), hcTmp]
  have hbranchFormula : ramEvalSquareGenB4BranchCell p =
      (if s.ctrl rM = s.ctrl rCursor then
        ramEvalSquareGenB4PrefixCell s - s.data dOut else
        ramEvalSquareGenB4PrefixCell s) := by
    have hpM : p.ctrl rM = s.ctrl rM := hp.ctrlFrame rM (by decide)
    have hpCursor : p.ctrl rCursor = s.ctrl rCursor := hp.ctrlFrame rCursor (by decide)
    have hpOut : p.data dOut = s.data dOut := hp.dataFrame dOut (by decide)
    simp [ramEvalSquareGenB4BranchCell, ramEvalSquareGenB4PrefixCell,
      hpCell, hpOut, hpM, hpCursor]
  have hfull : ramEvalSquareGenB4ResultCell p s0 e =
      ramEvalSquareGenB4FullResultCell s s0 e := by
    have hOneData : p.data dOne = s.data dOne := by
      exact hp.dataFrame dOne (by decide)
    simp [ramEvalSquareGenB4ResultCell, ramEvalSquareGenB4ShiftCell,
      ramEvalSquareGenB4FullResultCell, hbranchFormula, hOneData]
  have hcellFull : y.data dCell = ramEvalSquareGenB4FullResultCell s s0 e := by
    rw [hcellEq, hfull]
  have hxeq := (hyX.trans hyCell.symm).trans hcellFull
  have hpre := ramSegmentContract_trans (ramSegmentContract_trans hp hb) hc
  have hIValue := hyI.trans (hpre.ctrlFrame rI (by decide))
  have hrowValue := hyRow.trans (hpre.ctrlFrame rCursor (by decide))
  have htrans3 := ramSegmentContract_trans hpre hy
  have hcontract : RamSegmentContract s y 25 []
      ramEvalSquareGenB4DataClobbers ramEvalSquareGenB4CtrlClobbers := by
    simpa [ramEvalSquareGenB4DataClobbers,
      ramEvalSquareGenB4CtrlClobbers,
      ramEvalSquareGenB4PrefixDataClobbers,
      ramEvalSquareGenB4PrefixCtrlClobbers,
      ramEvalSquareGenB4ShiftDataClobbers,
      ramEvalSquareGenB4ShiftCtrlClobbers,
      ramEvalSquareGenB4FinishDataClobbers,
      ramEvalSquareGenB4FinishCtrlClobbers] using htrans3
  refine ⟨y, hcontract, hypc, hcellFull, hxeq, hyW, hyDiff, hIValue, hrowValue⟩

end Dyadic.RankOne
