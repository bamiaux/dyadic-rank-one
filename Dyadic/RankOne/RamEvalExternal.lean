module

public import Dyadic.RankOne.RamEvalB5
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

def ramEvalExternalDataClobbers : Finset (Fin 8) := {dCell}
def ramEvalExternalCtrlClobbers : Finset (Fin 16) :=
  {rCond, rHi, rTmp, rTmp2, rMid, rAddr}

/-- Adapt the richer packed-load contract to the common opaque segment
interface used by the compositional evaluator proof. -/
theorem ramEvalLoadSegmentContract {n w : ℕ} {s y : RamState n w}
    {steps endPc addr : ℕ} (_hsteps : steps ≤ 15)
    (hfin : runStepsAt solverInstrAt steps s = y)
    (hpc : y.pc = endPc) (hendPc : endPc < 2048)
    (hrun : y.st = RamStatus.running)
    (hload : loadAddrsAt solverInstrAt steps s = [addr])
    (hstores : storeAddrsAt solverInstrAt steps s = [])
    (hinput : y.input = s.input) (houtput : y.output = s.output)
    (hdata : ∀ d, d ≠ dCell → y.data d = s.data d)
    (hctrl : ∀ c, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
      c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c)
    (hbd : CtrlBounded y)
    (hpreRun : ∀ q, q < steps → (runStepsAt solverInstrAt q s).st = RamStatus.running)
    (hpre71 : ∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71)
    (hpre2048 : ∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048)
    (hnewton : newtonEntriesAt solverInstrAt steps s = 0) :
    RamSegmentContract s y steps [addr]
      ramEvalExternalDataClobbers ramEvalExternalCtrlClobbers := by
  have hdf : ∀ d, d ∉ ramEvalExternalDataClobbers → y.data d = s.data d := by
    intro d hd
    apply hdata d
    intro heq
    subst d
    exact hd (by simp [ramEvalExternalDataClobbers])
  have hcf : ∀ c, c ∉ ramEvalExternalCtrlClobbers → y.ctrl c = s.ctrl c := by
    intro c hc
    have hcCond : c ≠ rCond := by intro h; subst c; exact hc (by simp [ramEvalExternalCtrlClobbers])
    have hcHi : c ≠ rHi := by intro h; subst c; exact hc (by simp [ramEvalExternalCtrlClobbers])
    have hcTmp : c ≠ rTmp := by intro h; subst c; exact hc (by simp [ramEvalExternalCtrlClobbers])
    have hcTmp2 : c ≠ rTmp2 := by intro h; subst c; exact hc (by simp [ramEvalExternalCtrlClobbers])
    have hcMid : c ≠ rMid := by intro h; subst c; exact hc (by simp [ramEvalExternalCtrlClobbers])
    have hcAddr : c ≠ rAddr := by intro h; subst c; exact hc (by simp [ramEvalExternalCtrlClobbers])
    exact hctrl c hcCond hcHi hcTmp hcTmp2 hcMid hcAddr
  refine ⟨hfin, hrun, hbd, ?_, hinput, houtput, hload, hstores, hdf, hcf,
    hpreRun, ?_, hnewton⟩
  · rw [hpc]
    exact hendPc
  · intro q hq
    exact ⟨hpre2048 q hq, hpre71 q hq⟩

/-- Adapt the generic center-call result to the segment interface. -/
theorem ramEvalCenterSegmentContract {n w : ℕ} {s y : RamState n w}
    {steps addr : ℕ}
    (hfin : runStepsAt solverInstrAt steps s = y)
    (hroute : (y.pc = 932) ∨ (y.pc = 1156) ∨ (y.pc = 1165) ∨
      (y.pc = 1191) ∨ (y.pc = 1087) ∨ (y.pc = 1101))
    (hrun : y.st = RamStatus.running)
    (hload : loadAddrsAt solverInstrAt steps s = [addr])
    (hstores : storeAddrsAt solverInstrAt steps s = [])
    (hinput : y.input = s.input) (houtput : y.output = s.output)
    (hdata : ∀ d, d ≠ dCell → y.data d = s.data d)
    (hctrl : ∀ c, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
      c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c)
    (hbd : CtrlBounded y)
    (hpreRun : ∀ q, q < steps → (runStepsAt solverInstrAt q s).st = RamStatus.running)
    (hpre71 : ∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71)
    (hpre2048 : ∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048)
    (hnewton : newtonEntriesAt solverInstrAt steps s = 0) :
    RamSegmentContract s y steps [addr]
      ramEvalExternalDataClobbers ramEvalExternalCtrlClobbers := by
  have hdf : ∀ d, d ∉ ramEvalExternalDataClobbers → y.data d = s.data d := by
    intro d hd
    apply hdata d
    intro heq
    subst d
    exact hd (by simp [ramEvalExternalDataClobbers])
  have hcf : ∀ c, c ∉ ramEvalExternalCtrlClobbers → y.ctrl c = s.ctrl c := by
    intro c hc
    have hcCond : c ≠ rCond := by intro h; subst c; exact hc (by simp [ramEvalExternalCtrlClobbers])
    have hcHi : c ≠ rHi := by intro h; subst c; exact hc (by simp [ramEvalExternalCtrlClobbers])
    have hcTmp : c ≠ rTmp := by intro h; subst c; exact hc (by simp [ramEvalExternalCtrlClobbers])
    have hcTmp2 : c ≠ rTmp2 := by intro h; subst c; exact hc (by simp [ramEvalExternalCtrlClobbers])
    have hcMid : c ≠ rMid := by intro h; subst c; exact hc (by simp [ramEvalExternalCtrlClobbers])
    have hcAddr : c ≠ rAddr := by intro h; subst c; exact hc (by simp [ramEvalExternalCtrlClobbers])
    exact hctrl c hcCond hcHi hcTmp hcTmp2 hcMid hcAddr
  have hpc : y.pc < 2048 := by
    rcases hroute with h | h | h | h | h | h <;> omega
  refine ⟨hfin, hrun, hbd, hpc, hinput, houtput, hload, hstores, hdf, hcf,
    hpreRun, ?_, hnewton⟩
  · intro q hq
    exact ⟨hpre2048 q hq, hpre71 q hq⟩

/-- Existing generated load theorem packaged as a reusable opaque segment. -/
theorem ramLoadActPpGen_segment {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w) (hrun : s.st = RamStatus.running) (hpc : s.pc = 1111)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ steps y, steps ≤ 15 ∧
      RamSegmentContract s y steps [triAddr n a.val b.val]
        ramEvalExternalDataClobbers ramEvalExternalCtrlClobbers ∧
      y.pc = 1128 ∧ y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val := by
  obtain ⟨steps, y, hsteps, hfin, hpc, hrunY, hdataCell, haddr,
    hloads, hdata, hctrl, hstores, hinputY, houtput, hbdY,
    hpreRun, hpre71, hpre2048, hnewton⟩ :=
      ramLoadActPpGen_correct hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have hload : loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] := hloads
  have hseg := ramEvalLoadSegmentContract hsteps hfin hpc (by omega) hrunY hload hstores
    hinputY houtput hdata hctrl hbdY hpreRun hpre71 hpre2048 hnewton
  exact ⟨steps, y, hsteps, hseg, hpc, hdataCell, haddr⟩

/-- Existing generated packed-load theorem packaged as a reusable segment. -/
theorem ramLoadActPab_segment {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w) (hrun : s.st = RamStatus.running) (hpc : s.pc = 1131)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ steps y, steps ≤ 15 ∧
      RamSegmentContract s y steps [triAddr n a.val b.val]
        ramEvalExternalDataClobbers ramEvalExternalCtrlClobbers ∧
      y.pc = 1148 ∧ y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val := by
  obtain ⟨steps, y, hsteps, hfin, hpc, hrunY, hdataCell, haddr,
    hloads, hdata, hctrl, hstores, hinputY, houtput, hbdY,
    hpreRun, hpre71, hpre2048, hnewton⟩ :=
      ramLoadActPab_correct hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have hload : loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] := hloads
  have hseg := ramEvalLoadSegmentContract hsteps hfin hpc (by omega) hrunY hload hstores
    hinputY houtput hdata hctrl hbdY hpreRun hpre71 hpre2048 hnewton
  exact ⟨steps, y, hsteps, hseg, hpc, hdataCell, haddr⟩

/-- Existing center theorem packaged as an opaque segment without exposing
its intermediate machine states. -/
theorem ramCenterSeg_segment {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (code mm ww : ℕ) (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1207)
    (hcoderange : code = 1 ∨ code = 2 ∨ code = 3 ∨ code = 4 ∨ code = 5 ∨ code = 6)
    (hcode : s.ctrl rDiff = code) (ha : s.ctrl rI = a.val)
    (hb : s.ctrl rRowEnd = b.val) (hN : s.ctrl rN = n)
    (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hM : s.ctrl rM = mm) (hW : s.ctrl rW = ww)
    (hzero : code = 1 → 1 < mm → 1 < w)
    (hgen : code = 2 ∨ code = 3 ∨ code = 4 → 1 < w)
    (hres : (code = 5 ∨ code = 6) → ww ≠ 1 → 1 < w)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ steps y, steps ≤ 60 ∧
      RamSegmentContract s y steps [triAddr n a.val b.val]
        ramEvalExternalDataClobbers ramEvalExternalCtrlClobbers ∧
      ((code = 1 ∧ y.pc = 932) ∨ (code = 2 ∧ y.pc = 1156) ∨
       (code = 3 ∧ y.pc = 1165) ∨ (code = 4 ∧ y.pc = 1191) ∨
       (code = 5 ∧ y.pc = 1087) ∨ (code = 6 ∧ y.pc = 1101)) ∧
      y.data dCell =
        (if a = b then enc w (activeFormAt Q e he.le s(a, b))
         else if code = 1 then (if 1 < mm then enc w (activeFormAt Q e he.le s(a, b)) >>> 1 else 0)
         else if code = 5 ∨ code = 6 then (if ww = 1 then 0 else enc w (activeFormAt Q e he.le s(a, b)) >>> 1)
         else enc w (activeFormAt Q e he.le s(a, b)) >>> 1) := by
  obtain ⟨steps, y, hsteps, hfin, hroute, hrunY, hcell, hloads,
    hdata, hctrl, hstores, hinputY, houtput, hbdY, hpreRun, hpre71,
    hpre2048, hnewton⟩ :=
      ramCenterSeg_correct hn hw he Q code mm ww s hrun hpc hcoderange hcode
        ha hb hN hOne hE hM hW hzero hgen hres hinput hbd
  have hload : loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] := hloads
  have hseg := ramEvalCenterSegmentContract hfin (by
    rcases hroute with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))) )
    hrunY hload hstores hinputY houtput hdata hctrl hbdY hpreRun hpre71 hpre2048 hnewton
  exact ⟨steps, y, hsteps, hseg, hroute, hcell⟩

end Dyadic.RankOne
