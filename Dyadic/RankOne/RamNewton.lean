module

public import Dyadic.RankOne.RamWidth
public import Dyadic.RankOne.CoupledNewton
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

open CoupledNewton in
/-- Count loop of the Newton block: from label 73, halving `rCursor` until
`≤ 1`, counting rounds in `rHi`. Total `4 + 7 * clog₂ cur` steps. -/
theorem ramNewtonCountLoop {n w : ℕ} :
    ∀ (r cur done : ℕ) (s : RamState n w), s.pc = 73 → s.st = RamStatus.running →
      s.ctrl rCursor = cur → s.ctrl rHi = done → s.ctrl rOne = 1 →
      Nat.clog 2 cur = r → cur ≤ w → done + r ≤ w → CtrlBounded s →
      ∃ (steps : ℕ) (y : RamState n w),
        steps = 4 + 7 * r ∧ runStepsAt ramInstrAt2 steps s = y ∧
        y.pc = 81 ∧ y.st = RamStatus.running ∧ y.ctrl rHi = done + r ∧
        y.ctrl rCursor ≤ 1 ∧ y.ctrl rOne = 1 ∧
        (∀ d, y.data d = s.data d) ∧
        (∀ c, c ≠ rCursor → c ≠ rHi → c ≠ rTmp2 → c ≠ rCond →
          y.ctrl c = s.ctrl c) ∧
        CtrlBounded y ∧ loadAddrsAt ramInstrAt2 steps s = [] ∧
        storeAddrsAt ramInstrAt2 steps s = [] ∧ y.output = s.output ∧
        (∀ t, t < steps → (runStepsAt ramInstrAt2 t s).st = RamStatus.running) ∧
        (∀ q, q < steps → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  intro r
  induction r with
  | zero =>
      intro cur done s hpc hrun hcur hdone hOne hclog hcurw _ hbd
      have hcur1 : cur ≤ 1 := by
        have h := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp
          (show Nat.clog 2 cur ≤ 0 from by omega)
        simpa using h
      have h1lt : 1 < ctrlBound n w := one_lt_ctrlBound n w
      set x1 : RamState n w := { s with pc := 74, ctrl := Function.update s.ctrl rTmp2 1 } with hsx1
      have hrun1 : x1.st = RamStatus.running := hrun
      have e1 : stepAt ramInstrAt2 s = x1 := by
        rw [hsx1, stepAt_constC hrun (by rw [hpc]; rfl) h1lt, hpc]
      have hv1Tmp2 : x1.ctrl rTmp2 = 1 := by
        rw [hsx1]
        simp only [Function.update_self]
      have hv1Cur : x1.ctrl rCursor = cur := by
        rw [hsx1]
        simp [Function.update_of_ne (show rCursor ≠ rTmp2 by decide), hcur]
      set x2 : RamState n w := { x1 with pc := 75, ctrl := Function.update x1.ctrl rCond (if x1.ctrl rTmp2 < x1.ctrl rCursor then 1 else 0) } with hsx2
      have hrun2 : x2.st = RamStatus.running := hrun
      have hc2 : x2.ctrl rCond = 0 := by
        rw [hsx2]
        simp only [Function.update_self]
        rw [ite_eq_right (show ¬ x1.ctrl rTmp2 < x1.ctrl rCursor by
          rw [hv1Tmp2, hv1Cur]; omega)]
      have e2 : stepAt ramInstrAt2 x1 = x2 := by
        rw [hsx2, stepAt_cmpLTC hrun1 (by rw [hsx1]; rfl)]
      set x3 : RamState n w := { x2 with pc := 76 } with hsx3
      have hrun3 : x3.st = RamStatus.running := hrun
      have e3 : stepAt ramInstrAt2 x2 = x3 := by
        rw [hsx3, stepAt_jumpIfC hrun2 (by rw [hsx2]; rfl),
          ite_eq_right (show ¬ x2.ctrl rCond ≠ 0 by rw [hc2]; decide)]
      set x4 : RamState n w := { x3 with pc := 81 } with hsx4
      have e4 : stepAt ramInstrAt2 x3 = x4 := by
        rw [hsx4, stepAt_jump hrun3 (by rw [hsx3]; rfl)]
      have hb1 : CtrlBounded x1 := by
        rw [← e1]
        exact stepAt_ctrlBounded hbd hrun
      have hb2 : CtrlBounded x2 := by
        rw [← e2]
        exact stepAt_ctrlBounded hb1 hrun1
      have hb3 : CtrlBounded x3 := by
        rw [← e3]
        exact stepAt_ctrlBounded hb2 hrun2
      have hb4 : CtrlBounded x4 := by
        rw [← e4]
        exact stepAt_ctrlBounded hb3 hrun3
      have hfin : runStepsAt ramInstrAt2 4 s = x4 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_succ, e4, runStepsAt_zero]
      have r1 : runStepsAt ramInstrAt2 1 s = x1 := e1
      have r2 : runStepsAt ramInstrAt2 2 s = x2 := by
        rw [runStepsAt_succ, e1]
        exact e2
      have r3 : runStepsAt ramInstrAt2 3 s = x3 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
        exact e3
      have hloads : loadAddrsAt ramInstrAt2 4 s = [] := by
        apply loadAddrsAt_eq_nil
        intro t ht d ca
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .loadD d ca
          rw [hpc]
          intro hh; cases hh
        · rw [r1]
          intro hh; cases hh
        · rw [r2]
          intro hh; cases hh
        · rw [r3]
          intro hh; cases hh
      have hstores : storeAddrsAt ramInstrAt2 4 s = [] := by
        apply storeAddrsAt_eq_nil
        intro t ht ca ds
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .storeD ca ds
          rw [hpc]
          intro hh; cases hh
        · rw [r1]
          intro hh; cases hh
        · rw [r2]
          intro hh; cases hh
        · rw [r3]
          intro hh; cases hh
      have hmin : ∀ t, t < 4 →
          (runStepsAt ramInstrAt2 t s).st = RamStatus.running := by
        intro t ht
        interval_cases t
        · exact hrun
        · rw [r1]
          exact hrun
        · rw [r2]
          exact hrun
        · rw [r3]
          exact hrun
      have hpc71 : ∀ q, q < 4 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
        intro q hq
        interval_cases q
        · show s.pc ≠ 71
          rw [hpc]; decide
        · rw [r1]; simp only [hsx1]; decide
        · rw [r2]; simp only [hsx2]; decide
        · rw [r3]; simp only [hsx3]; decide
      refine ⟨4, x4, rfl, hfin, rfl, hrun, ?_, ?_, ?_, fun d => rfl, ?_, hb4,
        hloads, hstores, ?_, hmin, hpc71⟩
      · rw [hsx4, hsx3, hsx2, hsx1]
        simp [Function.update_of_ne (show rHi ≠ rCond by decide),
          Function.update_of_ne (show rHi ≠ rTmp2 by decide), hdone]
      · rw [hsx4, hsx3, hsx2, hsx1]
        simp [Function.update_of_ne (show rCursor ≠ rCond by decide),
          Function.update_of_ne (show rCursor ≠ rTmp2 by decide), hcur]
        omega
      · rw [hsx4, hsx3, hsx2, hsx1]
        simp [Function.update_of_ne (show rOne ≠ rCond by decide),
          Function.update_of_ne (show rOne ≠ rTmp2 by decide), hOne]
      · intro c hc1 hc2 hc3 hc4
        simp only [hsx4, hsx3, hsx2, hsx1, Function.update_of_ne hc4,
          Function.update_of_ne hc3]
      · rw [← hfin]
        exact runStepsAt_output_of_storeAddrsAt_eq_nil 4 s hstores
  | succ r ih =>
      intro cur done s hpc hrun hcur hdone hOne hclog hcurw hdonew hbd
      have hcur2 : 2 ≤ cur := by
        by_contra hlt
        have : cur ≤ 1 := by omega
        rw [Nat.clog_of_right_le_one this] at hclog
        omega
      have h1lt : 1 < ctrlBound n w := one_lt_ctrlBound n w
      have hwb : w + 1 < ctrlBound n w :=
        lt_ctrlBound_of_le_sq (by
          have h := le_sq_add_two n w
          omega)
      set x1 : RamState n w := { s with pc := 74, ctrl := Function.update s.ctrl rTmp2 1 } with hsx1
      have hrun1 : x1.st = RamStatus.running := hrun
      have e1 : stepAt ramInstrAt2 s = x1 := by
        rw [hsx1, stepAt_constC hrun (by rw [hpc]; rfl) h1lt, hpc]
      have hv1Tmp2 : x1.ctrl rTmp2 = 1 := by
        rw [hsx1]
        simp only [Function.update_self]
      have hv1Cur : x1.ctrl rCursor = cur := by
        rw [hsx1]
        simp [Function.update_of_ne (show rCursor ≠ rTmp2 by decide), hcur]
      set x2 : RamState n w := { x1 with pc := 75, ctrl := Function.update x1.ctrl rCond (if x1.ctrl rTmp2 < x1.ctrl rCursor then 1 else 0) } with hsx2
      have hrun2 : x2.st = RamStatus.running := hrun
      have hc2 : x2.ctrl rCond = 1 := by
        rw [hsx2]
        simp only [Function.update_self]
        rw [ite_eq_left (show x1.ctrl rTmp2 < x1.ctrl rCursor by
          rw [hv1Tmp2, hv1Cur]; omega)]
      have e2 : stepAt ramInstrAt2 x1 = x2 := by
        rw [hsx2, stepAt_cmpLTC hrun1 (by rw [hsx1]; rfl)]
      set x3 : RamState n w := { x2 with pc := 77 } with hsx3
      have hrun3 : x3.st = RamStatus.running := hrun
      have e3 : stepAt ramInstrAt2 x2 = x3 := by
        rw [hsx3, stepAt_jumpIfC hrun2 (by rw [hsx2]; rfl),
          ite_eq_left (show x2.ctrl rCond ≠ 0 by rw [hc2]; decide)]
      have hv3Cur : x3.ctrl rCursor = cur := by
        rw [hsx3, hsx2, hsx1]
        simp [Function.update_of_ne (show rCursor ≠ rCond by decide),
          Function.update_of_ne (show rCursor ≠ rTmp2 by decide), hcur]
      have hv3One : x3.ctrl rOne = 1 := by
        rw [hsx3, hsx2, hsx1]
        simp [Function.update_of_ne (show rOne ≠ rCond by decide),
          Function.update_of_ne (show rOne ≠ rTmp2 by decide), hOne]
      set x4 : RamState n w := { x3 with pc := 78, ctrl := Function.update x3.ctrl rCursor (x3.ctrl rCursor + x3.ctrl rOne) } with hsx4
      have hrun4 : x4.st = RamStatus.running := hrun
      have e4 : stepAt ramInstrAt2 x3 = x4 := by
        rw [hsx4, stepAt_addC hrun3 (by rw [hsx3]; rfl) (by
          rw [hv3Cur, hv3One]
          omega)]
      have hv4Cur : x4.ctrl rCursor = cur + 1 := by
        rw [hsx4]
        simp only [Function.update_self]
        rw [hv3Cur, hv3One]
      set x5 : RamState n w := { x4 with pc := 79, ctrl := Function.update x4.ctrl rCursor (x4.ctrl rCursor >>> x4.ctrl rOne) } with hsx5
      have hrun5 : x5.st = RamStatus.running := hrun
      have e5 : stepAt ramInstrAt2 x4 = x5 := by
        rw [hsx5, stepAt_shrC hrun4 (by rw [hsx4]; rfl)]
      have hv4One : x4.ctrl rOne = 1 := by
        rw [hsx4]
        simp [Function.update_of_ne (show rOne ≠ rCursor by decide), hv3One]
      have hv5Cur : x5.ctrl rCursor = (cur + 1) / 2 := by
        rw [hsx5]
        simp only [Function.update_self]
        rw [hv4Cur, hv4One]
        simp [Nat.shiftRight_eq_div_pow]
      have hv5One : x5.ctrl rOne = 1 := by
        rw [hsx5, hsx4, hsx3, hsx2, hsx1]
        simp [Function.update_of_ne (show rOne ≠ rCursor by decide),
          Function.update_of_ne (show rOne ≠ rCond by decide),
          Function.update_of_ne (show rOne ≠ rTmp2 by decide), hOne]
      set x6 : RamState n w := { x5 with pc := 80, ctrl := Function.update x5.ctrl rHi (x5.ctrl rHi + x5.ctrl rOne) } with hsx6
      have hrun6 : x6.st = RamStatus.running := hrun
      have e6 : stepAt ramInstrAt2 x5 = x6 := by
        rw [hsx6, stepAt_addC hrun5 (by rw [hsx5]; rfl) (by
          have hv5Hi : x5.ctrl rHi = done := by
            rw [hsx5, hsx4, hsx3, hsx2, hsx1]
            simp [Function.update_of_ne (show rHi ≠ rCursor by decide),
              Function.update_of_ne (show rHi ≠ rCond by decide),
              Function.update_of_ne (show rHi ≠ rTmp2 by decide), hdone]
          rw [hv5Hi, hv5One]
          omega)]
      have hv6Hi : x6.ctrl rHi = done + 1 := by
        rw [hsx6]
        simp only [Function.update_self]
        have hv5Hi : x5.ctrl rHi = done := by
          rw [hsx5, hsx4, hsx3, hsx2, hsx1]
          simp [Function.update_of_ne (show rHi ≠ rCursor by decide),
            Function.update_of_ne (show rHi ≠ rCond by decide),
            Function.update_of_ne (show rHi ≠ rTmp2 by decide), hdone]
        rw [hv5Hi, hv5One]
      set x7 : RamState n w := { x6 with pc := 73 } with hsx7
      have e7 : stepAt ramInstrAt2 x6 = x7 := by
        rw [hsx7, stepAt_jump hrun6 (by rw [hsx6]; rfl)]
      have hb1 : CtrlBounded x1 := by
        rw [← e1]
        exact stepAt_ctrlBounded hbd hrun
      have hb2 : CtrlBounded x2 := by
        rw [← e2]
        exact stepAt_ctrlBounded hb1 hrun1
      have hb3 : CtrlBounded x3 := by
        rw [← e3]
        exact stepAt_ctrlBounded hb2 hrun2
      have hb4 : CtrlBounded x4 := by
        rw [← e4]
        exact stepAt_ctrlBounded hb3 hrun3
      have hb5 : CtrlBounded x5 := by
        rw [← e5]
        exact stepAt_ctrlBounded hb4 hrun4
      have hb6 : CtrlBounded x6 := by
        rw [← e6]
        exact stepAt_ctrlBounded hb5 hrun5
      have hb7 : CtrlBounded x7 := by
        rw [← e7]
        exact stepAt_ctrlBounded hb6 hrun6
      have hfin7 : runStepsAt ramInstrAt2 7 s = x7 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
          runStepsAt_succ, e7, runStepsAt_zero]
      have q1 : runStepsAt ramInstrAt2 1 s = x1 := e1
      have q2 : runStepsAt ramInstrAt2 2 s = x2 := by
        rw [runStepsAt_succ, e1]
        exact e2
      have q3 : runStepsAt ramInstrAt2 3 s = x3 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
        exact e3
      have q4 : runStepsAt ramInstrAt2 4 s = x4 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
        exact e4
      have q5 : runStepsAt ramInstrAt2 5 s = x5 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_succ, e4]
        exact e5
      have q6 : runStepsAt ramInstrAt2 6 s = x6 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_succ, e4, runStepsAt_succ, e5]
        exact e6
      have hloads7 : loadAddrsAt ramInstrAt2 7 s = [] := by
        apply loadAddrsAt_eq_nil
        intro t ht d ca
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .loadD d ca
          rw [hpc]
          intro hh; cases hh
        · rw [q1]
          intro hh; cases hh
        · rw [q2]
          intro hh; cases hh
        · rw [q3]
          intro hh; cases hh
        · rw [q4]
          intro hh; cases hh
        · rw [q5]
          intro hh; cases hh
        · rw [q6]
          intro hh; cases hh
      have hstores7 : storeAddrsAt ramInstrAt2 7 s = [] := by
        apply storeAddrsAt_eq_nil
        intro t ht ca ds
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .storeD ca ds
          rw [hpc]
          intro hh; cases hh
        · rw [q1]
          intro hh; cases hh
        · rw [q2]
          intro hh; cases hh
        · rw [q3]
          intro hh; cases hh
        · rw [q4]
          intro hh; cases hh
        · rw [q5]
          intro hh; cases hh
        · rw [q6]
          intro hh; cases hh
      have hclog' : Nat.clog 2 ((cur + 1) / 2) = r := by
        have h := Nat.clog_of_two_le (b := 2) (n := cur) (by norm_num) hcur2
        have harg : (cur + 2 - 1) / 2 = (cur + 1) / 2 := by omega
        rw [hclog, harg] at h
        omega
      obtain ⟨steps2, y, hsteps2, hy1, hypc, hyst, hyHi, hyCur, hyOne, hydata,
        hyframe, hybd, hyloads, hystores, hyout, hymin, hIpc71⟩ :=
        ih ((cur + 1) / 2) (done + 1) x7 rfl hrun hv5Cur hv6Hi hv5One hclog'
          (by omega) (by omega) hb7
      have hstores : storeAddrsAt ramInstrAt2 (7 + steps2) s = [] := by
        rw [storeAddrsAt_add, hfin7, hstores7, hystores]
        rfl
      have hmin : ∀ t, t < 7 + steps2 →
          (runStepsAt ramInstrAt2 t s).st = RamStatus.running := by
        intro t ht
        by_cases ht7 : t < 7
        · interval_cases t
          · exact hrun
          · rw [q1]
            exact hrun
          · rw [q2]
            exact hrun
          · rw [q3]
            exact hrun
          · rw [q4]
            exact hrun
          · rw [q5]
            exact hrun
          · rw [q6]
            exact hrun
        · rw [show t = 7 + (t - 7) by omega, runStepsAt_add, hfin7]
          exact hymin (t - 7) (by omega)
      have hpc71 : ∀ q, q < 7 + steps2 →
            (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
        intro q hq
        by_cases hq7 : q < 7
        · interval_cases q
          · show s.pc ≠ 71
            rw [hpc]; decide
          · rw [q1]; simp only [hsx1]; decide
          · rw [q2]; simp only [hsx2]; decide
          · rw [q3]; simp only [hsx3]; decide
          · rw [q4]; simp only [hsx4]; decide
          · rw [q5]; simp only [hsx5]; decide
          · rw [q6]; simp only [hsx6]; decide
        · rw [show q = 7 + (q - 7) by omega, runStepsAt_add, hfin7]
          exact hIpc71 (q - 7) (by omega)
      refine ⟨7 + steps2, y, by rw [hsteps2]; ring, ?_, hypc, hyst, ?_,
        hyCur, hyOne, fun d => (hydata d).trans rfl, ?_, hybd, ?_, hstores,
        ?_, hmin, hpc71⟩
      · rw [runStepsAt_add, hfin7]
        exact hy1
      · rw [hyHi]
        omega
      · intro c hc1 hc2 hc3 hc4
        rw [hyframe c hc1 hc2 hc3 hc4]
        simp only [hsx7, hsx6, hsx5, hsx4, hsx3, hsx2, hsx1,
          Function.update_of_ne hc2, Function.update_of_ne hc1,
          Function.update_of_ne hc4, Function.update_of_ne hc3]
      · rw [loadAddrsAt_add, hfin7, hloads7, hyloads]
        rfl
      · exact hyout.trans rfl

/-- Newton round segment 1 (labels 89–103, 15 steps): residual
`A*t*t + B*t + C` in `dOut` by truncated arithmetic. -/
theorem ramNewtonRoundSeg1 {n w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w)
    (A B C t : ZMod (2 ^ k)) (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 89)
    (hA : s.data dAcc = enc w A) (hB : s.data dCell = enc w B)
    (hC : s.data dX = enc w C) (ht : s.data dSh1 = enc w t)
    (hmid : s.ctrl rMid = w - k) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 15 s = y ∧ y.pc = 104 ∧
      y.st = RamStatus.running ∧
      y.data dOut = enc w (A * t * t + B * t + C) ∧
      y.data dAcc = s.data dAcc ∧ y.data dCell = s.data dCell ∧
      y.data dX = s.data dX ∧ y.data dSh1 = s.data dSh1 ∧
      y.data dOne = s.data dOne ∧ y.data dZero = s.data dZero ∧
      (∀ c, y.ctrl c = s.ctrl c) ∧
      (∀ d, d ≠ dOut → d ≠ dTmp → y.data d = s.data d) ∧
      CtrlBounded y ∧ loadAddrsAt ramInstrAt2 15 s = [] ∧
      storeAddrsAt ramInstrAt2 15 s = [] ∧ y.output = s.output ∧
      (∀ q, q < 15 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 15 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  have hsh : ∀ x : RamState n w, x.ctrl rMid = w - k → x.ctrl rMid < w := by
    intro x hx
    rw [hx]
    omega

  set x1 : RamState n w := { s with pc := 90, data := Function.update s.data dOut (s.data dAcc * s.data dSh1) } with hsx1
  have hrun1 : x1.st = RamStatus.running := hrun
  have e1 : stepAt ramInstrAt2 s = x1 := by
    rw [hsx1, stepAt_mulD hrun (by rw [hpc]; rfl), hpc]
  have hv1 : x1.data dOut = enc w A * enc w t := by
    rw [hsx1]
    simp only [Function.update_self]
    rw [hA, ht]
  set x2 : RamState n w := { x1 with pc := 91, data := Function.update x1.data dOut (x1.data dOut <<< x1.ctrl rMid) } with hsx2
  have hrun2 : x2.st = RamStatus.running := hrun
  have e2 : stepAt ramInstrAt2 x1 = x2 := by
    rw [hsx2, stepAt_shlD hrun1 (by rw [hsx1]; rfl) (hsh x1 hmid)]
  have hv2 : x2.data dOut = (enc w A * enc w t) <<< (w - k) := by
    rw [hsx2]
    simp only [Function.update_self]
    rw [hv1, hmid]
  set x3 : RamState n w := { x2 with pc := 92, data := Function.update x2.data dOut (x2.data dOut >>> x2.ctrl rMid) } with hsx3
  have hrun3 : x3.st = RamStatus.running := hrun
  have e3 : stepAt ramInstrAt2 x2 = x3 := by
    rw [hsx3, stepAt_shrD hrun2 (by rw [hsx2]; rfl) (hsh x2 hmid)]
  have hv3 : x3.data dOut = enc w (A * t) := by
    rw [hsx3]
    simp only [Function.update_self]
    rw [hv2, hmid]
    exact truncBV_enc_mul hk hkw A t
  have hv3T : x3.data dSh1 = enc w t := ht
  set x4 : RamState n w := { x3 with pc := 93, data := Function.update x3.data dOut (x3.data dOut * x3.data dSh1) } with hsx4
  have hrun4 : x4.st = RamStatus.running := hrun
  have e4 : stepAt ramInstrAt2 x3 = x4 := by
    rw [hsx4, stepAt_mulD hrun3 (by rw [hsx3]; rfl)]
  have hv4 : x4.data dOut = enc w (A * t) * enc w t := by
    rw [hsx4]
    simp only [Function.update_self]
    rw [hv3, hv3T]
  set x5 : RamState n w := { x4 with pc := 94, data := Function.update x4.data dOut (x4.data dOut <<< x4.ctrl rMid) } with hsx5
  have hrun5 : x5.st = RamStatus.running := hrun
  have e5 : stepAt ramInstrAt2 x4 = x5 := by
    rw [hsx5, stepAt_shlD hrun4 (by rw [hsx4]; rfl) (hsh x4 hmid)]
  have hv5 : x5.data dOut = (enc w (A * t) * enc w t) <<< (w - k) := by
    rw [hsx5]
    simp only [Function.update_self]
    rw [hv4, hmid]
  set x6 : RamState n w := { x5 with pc := 95, data := Function.update x5.data dOut (x5.data dOut >>> x5.ctrl rMid) } with hsx6
  have hrun6 : x6.st = RamStatus.running := hrun
  have e6 : stepAt ramInstrAt2 x5 = x6 := by
    rw [hsx6, stepAt_shrD hrun5 (by rw [hsx5]; rfl) (hsh x5 hmid)]
  have hv6 : x6.data dOut = enc w (A * t * t) := by
    rw [hsx6]
    simp only [Function.update_self]
    rw [hv5, hmid]
    exact truncBV_enc_mul hk hkw (A * t) t
  have hv6T : x6.data dSh1 = enc w t := ht
  have hv6B : x6.data dCell = enc w B := hB
  set x7 : RamState n w := { x6 with pc := 96, data := Function.update x6.data dTmp (x6.data dCell * x6.data dSh1) } with hsx7
  have hrun7 : x7.st = RamStatus.running := hrun
  have e7 : stepAt ramInstrAt2 x6 = x7 := by
    rw [hsx7, stepAt_mulD hrun6 (by rw [hsx6]; rfl)]
  have hv7 : x7.data dTmp = enc w B * enc w t := by
    rw [hsx7]
    simp only [Function.update_self]
    rw [hv6B, hv6T]
  set x8 : RamState n w := { x7 with pc := 97, data := Function.update x7.data dTmp (x7.data dTmp <<< x7.ctrl rMid) } with hsx8
  have hrun8 : x8.st = RamStatus.running := hrun
  have e8 : stepAt ramInstrAt2 x7 = x8 := by
    rw [hsx8, stepAt_shlD hrun7 (by rw [hsx7]; rfl) (hsh x7 hmid)]
  have hv8 : x8.data dTmp = (enc w B * enc w t) <<< (w - k) := by
    rw [hsx8]
    simp only [Function.update_self]
    rw [hv7, hmid]
  set x9 : RamState n w := { x8 with pc := 98, data := Function.update x8.data dTmp (x8.data dTmp >>> x8.ctrl rMid) } with hsx9
  have hrun9 : x9.st = RamStatus.running := hrun
  have e9 : stepAt ramInstrAt2 x8 = x9 := by
    rw [hsx9, stepAt_shrD hrun8 (by rw [hsx8]; rfl) (hsh x8 hmid)]
  have hv9 : x9.data dTmp = enc w (B * t) := by
    rw [hsx9]
    simp only [Function.update_self]
    rw [hv8, hmid]
    exact truncBV_enc_mul hk hkw B t
  have hv9D : x9.data dOut = enc w (A * t * t) := hv6
  set x10 : RamState n w := { x9 with pc := 99, data := Function.update x9.data dOut (x9.data dOut + x9.data dTmp) } with hsx10
  have hrun10 : x10.st = RamStatus.running := hrun
  have e10 : stepAt ramInstrAt2 x9 = x10 := by
    rw [hsx10, stepAt_addD hrun9 (by rw [hsx9]; rfl)]
  have hv10 : x10.data dOut = enc w (A * t * t) + enc w (B * t) := by
    rw [hsx10]
    simp only [Function.update_self]
    rw [hv9D, hv9]
  set x11 : RamState n w := { x10 with pc := 100, data := Function.update x10.data dOut (x10.data dOut <<< x10.ctrl rMid) } with hsx11
  have hrun11 : x11.st = RamStatus.running := hrun
  have e11 : stepAt ramInstrAt2 x10 = x11 := by
    rw [hsx11, stepAt_shlD hrun10 (by rw [hsx10]; rfl) (hsh x10 hmid)]
  have hv11 : x11.data dOut = (enc w (A * t * t) + enc w (B * t)) <<< (w - k) := by
    rw [hsx11]
    simp only [Function.update_self]
    rw [hv10, hmid]
  set x12 : RamState n w := { x11 with pc := 101, data := Function.update x11.data dOut (x11.data dOut >>> x11.ctrl rMid) } with hsx12
  have hrun12 : x12.st = RamStatus.running := hrun
  have e12 : stepAt ramInstrAt2 x11 = x12 := by
    rw [hsx12, stepAt_shrD hrun11 (by rw [hsx11]; rfl) (hsh x11 hmid)]
  have hv12 : x12.data dOut = enc w (A * t * t + B * t) := by
    rw [hsx12]
    simp only [Function.update_self]
    rw [hv11, hmid]
    exact truncBV_enc_add hk hkw (A * t * t) (B * t)
  have hv12C : x12.data dX = enc w C := hC
  set x13 : RamState n w := { x12 with pc := 102, data := Function.update x12.data dOut (x12.data dOut + x12.data dX) } with hsx13
  have hrun13 : x13.st = RamStatus.running := hrun
  have e13 : stepAt ramInstrAt2 x12 = x13 := by
    rw [hsx13, stepAt_addD hrun12 (by rw [hsx12]; rfl)]
  have hv13 : x13.data dOut = enc w (A * t * t + B * t) + enc w C := by
    rw [hsx13]
    simp only [Function.update_self]
    rw [hv12, hv12C]
  set x14 : RamState n w := { x13 with pc := 103, data := Function.update x13.data dOut (x13.data dOut <<< x13.ctrl rMid) } with hsx14
  have hrun14 : x14.st = RamStatus.running := hrun
  have e14 : stepAt ramInstrAt2 x13 = x14 := by
    rw [hsx14, stepAt_shlD hrun13 (by rw [hsx13]; rfl) (hsh x13 hmid)]
  have hv14 : x14.data dOut = (enc w (A * t * t + B * t) + enc w C) <<< (w - k) := by
    rw [hsx14]
    simp only [Function.update_self]
    rw [hv13, hmid]
  set x15 : RamState n w := { x14 with pc := 104, data := Function.update x14.data dOut (x14.data dOut >>> x14.ctrl rMid) } with hsx15
  have hrun15 : x15.st = RamStatus.running := hrun
  have e15 : stepAt ramInstrAt2 x14 = x15 := by
    rw [hsx15, stepAt_shrD hrun14 (by rw [hsx14]; rfl) (hsh x14 hmid)]
  have hv15 : x15.data dOut = enc w (A * t * t + B * t + C) := by
    rw [hsx15]
    simp only [Function.update_self]
    rw [hv14, hmid]
    exact truncBV_enc_add hk hkw (A * t * t + B * t) C

  have hb1 : CtrlBounded x1 := by
    rw [← e1]
    exact stepAt_ctrlBounded hbd hrun
  have hb2 : CtrlBounded x2 := by
    rw [← e2]
    exact stepAt_ctrlBounded hb1 hrun
  have hb3 : CtrlBounded x3 := by
    rw [← e3]
    exact stepAt_ctrlBounded hb2 hrun
  have hb4 : CtrlBounded x4 := by
    rw [← e4]
    exact stepAt_ctrlBounded hb3 hrun
  have hb5 : CtrlBounded x5 := by
    rw [← e5]
    exact stepAt_ctrlBounded hb4 hrun
  have hb6 : CtrlBounded x6 := by
    rw [← e6]
    exact stepAt_ctrlBounded hb5 hrun
  have hb7 : CtrlBounded x7 := by
    rw [← e7]
    exact stepAt_ctrlBounded hb6 hrun
  have hb8 : CtrlBounded x8 := by
    rw [← e8]
    exact stepAt_ctrlBounded hb7 hrun
  have hb9 : CtrlBounded x9 := by
    rw [← e9]
    exact stepAt_ctrlBounded hb8 hrun
  have hb10 : CtrlBounded x10 := by
    rw [← e10]
    exact stepAt_ctrlBounded hb9 hrun
  have hb11 : CtrlBounded x11 := by
    rw [← e11]
    exact stepAt_ctrlBounded hb10 hrun
  have hb12 : CtrlBounded x12 := by
    rw [← e12]
    exact stepAt_ctrlBounded hb11 hrun
  have hb13 : CtrlBounded x13 := by
    rw [← e13]
    exact stepAt_ctrlBounded hb12 hrun
  have hb14 : CtrlBounded x14 := by
    rw [← e14]
    exact stepAt_ctrlBounded hb13 hrun
  have hb15 : CtrlBounded x15 := by
    rw [← e15]
    exact stepAt_ctrlBounded hb14 hrun
  have hfin : runStepsAt ramInstrAt2 15 s = x15 := by
    rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3, runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6, runStepsAt_succ, e7, runStepsAt_succ, e8, runStepsAt_succ, e9, runStepsAt_succ, e10, runStepsAt_succ, e11, runStepsAt_succ, e12, runStepsAt_succ, e13, runStepsAt_succ, e14, runStepsAt_succ, e15, runStepsAt_zero]
  have q1 : runStepsAt ramInstrAt2 1 s = x1 := e1
  have q2 : runStepsAt ramInstrAt2 2 s = x2 := by
    rw [runStepsAt_succ, e1]
    exact e2
  have q3 : runStepsAt ramInstrAt2 3 s = x3 := by
    rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
    exact e3
  have q4 : runStepsAt ramInstrAt2 4 s = x4 := by
    rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
    exact e4
  have q5 : runStepsAt ramInstrAt2 5 s = x5 := by
    rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3, runStepsAt_succ, e4]
    exact e5
  have q6 : runStepsAt ramInstrAt2 6 s = x6 := by
    rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3, runStepsAt_succ, e4, runStepsAt_succ, e5]
    exact e6
  have q7 : runStepsAt ramInstrAt2 7 s = x7 := by
    rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3, runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6]
    exact e7
  have q8 : runStepsAt ramInstrAt2 8 s = x8 := by
    rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3, runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6, runStepsAt_succ, e7]
    exact e8
  have q9 : runStepsAt ramInstrAt2 9 s = x9 := by
    rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3, runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6, runStepsAt_succ, e7, runStepsAt_succ, e8]
    exact e9
  have q10 : runStepsAt ramInstrAt2 10 s = x10 := by
    rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3, runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6, runStepsAt_succ, e7, runStepsAt_succ, e8, runStepsAt_succ, e9]
    exact e10
  have q11 : runStepsAt ramInstrAt2 11 s = x11 := by
    rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3, runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6, runStepsAt_succ, e7, runStepsAt_succ, e8, runStepsAt_succ, e9, runStepsAt_succ, e10]
    exact e11
  have q12 : runStepsAt ramInstrAt2 12 s = x12 := by
    rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3, runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6, runStepsAt_succ, e7, runStepsAt_succ, e8, runStepsAt_succ, e9, runStepsAt_succ, e10, runStepsAt_succ, e11]
    exact e12
  have q13 : runStepsAt ramInstrAt2 13 s = x13 := by
    rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3, runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6, runStepsAt_succ, e7, runStepsAt_succ, e8, runStepsAt_succ, e9, runStepsAt_succ, e10, runStepsAt_succ, e11, runStepsAt_succ, e12]
    exact e13
  have q14 : runStepsAt ramInstrAt2 14 s = x14 := by
    rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3, runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6, runStepsAt_succ, e7, runStepsAt_succ, e8, runStepsAt_succ, e9, runStepsAt_succ, e10, runStepsAt_succ, e11, runStepsAt_succ, e12, runStepsAt_succ, e13]
    exact e14
  have hloads : loadAddrsAt ramInstrAt2 15 s = [] := by
    apply loadAddrsAt_eq_nil
    intro t ht d ca
    interval_cases t
    · show ramInstrAt2 s.pc ≠ .loadD d ca
      rw [hpc]
      intro hh; cases hh
    · rw [q1]
      intro hh; cases hh
    · rw [q2]
      intro hh; cases hh
    · rw [q3]
      intro hh; cases hh
    · rw [q4]
      intro hh; cases hh
    · rw [q5]
      intro hh; cases hh
    · rw [q6]
      intro hh; cases hh
    · rw [q7]
      intro hh; cases hh
    · rw [q8]
      intro hh; cases hh
    · rw [q9]
      intro hh; cases hh
    · rw [q10]
      intro hh; cases hh
    · rw [q11]
      intro hh; cases hh
    · rw [q12]
      intro hh; cases hh
    · rw [q13]
      intro hh; cases hh
    · rw [q14]
      intro hh; cases hh
  have hstores : storeAddrsAt ramInstrAt2 15 s = [] := by
    apply storeAddrsAt_eq_nil
    intro t ht ca ds
    interval_cases t
    · show ramInstrAt2 s.pc ≠ .storeD ca ds
      rw [hpc]
      intro hh; cases hh
    · rw [q1]
      intro hh; cases hh
    · rw [q2]
      intro hh; cases hh
    · rw [q3]
      intro hh; cases hh
    · rw [q4]
      intro hh; cases hh
    · rw [q5]
      intro hh; cases hh
    · rw [q6]
      intro hh; cases hh
    · rw [q7]
      intro hh; cases hh
    · rw [q8]
      intro hh; cases hh
    · rw [q9]
      intro hh; cases hh
    · rw [q10]
      intro hh; cases hh
    · rw [q11]
      intro hh; cases hh
    · rw [q12]
      intro hh; cases hh
    · rw [q13]
      intro hh; cases hh
    · rw [q14]
      intro hh; cases hh
  have hmin : ∀ q, q < 15 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
    intro q hq
    interval_cases q
    · exact hrun
    · rw [q1]
      exact hrun
    · rw [q2]
      exact hrun
    · rw [q3]
      exact hrun
    · rw [q4]
      exact hrun
    · rw [q5]
      exact hrun
    · rw [q6]
      exact hrun
    · rw [q7]
      exact hrun
    · rw [q8]
      exact hrun
    · rw [q9]
      exact hrun
    · rw [q10]
      exact hrun
    · rw [q11]
      exact hrun
    · rw [q12]
      exact hrun
    · rw [q13]
      exact hrun
    · rw [q14]
      exact hrun

  have hpc71 : ∀ q, q < 15 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
    intro q hq
    interval_cases q
    · show s.pc ≠ 71
      rw [hpc]; decide
    · rw [q1]; simp only [hsx1]; decide
    · rw [q2]; simp only [hsx2]; decide
    · rw [q3]; simp only [hsx3]; decide
    · rw [q4]; simp only [hsx4]; decide
    · rw [q5]; simp only [hsx5]; decide
    · rw [q6]; simp only [hsx6]; decide
    · rw [q7]; simp only [hsx7]; decide
    · rw [q8]; simp only [hsx8]; decide
    · rw [q9]; simp only [hsx9]; decide
    · rw [q10]; simp only [hsx10]; decide
    · rw [q11]; simp only [hsx11]; decide
    · rw [q12]; simp only [hsx12]; decide
    · rw [q13]; simp only [hsx13]; decide
    · rw [q14]; simp only [hsx14]; decide
  refine ⟨x15, hfin, rfl, hrun, hv15, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
    hb15, hloads, hstores, ?_, hmin, hpc71⟩
  · intro c
    simp only [hsx15, hsx14, hsx13, hsx12, hsx11, hsx10, hsx9, hsx8, hsx7, hsx6, hsx5, hsx4, hsx3, hsx2, hsx1]
  · intro d hd1 hd2
    simp only [hsx15, hsx14, hsx13, hsx12, hsx11, hsx10, hsx9, hsx8, hsx7, hsx6, hsx5, hsx4, hsx3, hsx2, hsx1, Function.update_of_ne hd1, Function.update_of_ne hd2]
  · rw [← hfin]
    exact runStepsAt_output_of_storeAddrsAt_eq_nil 15 s hstores

/-- Newton round segment 2 (labels 104–121, 18 steps): new root `t'` in
`dSh1` and `u * derivative` in `dOut`. -/
theorem ramNewtonRoundSeg2 {n w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w)
    (A B C t u : ZMod (2 ^ k)) (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 104)
    (hA : s.data dAcc = enc w A) (hB : s.data dCell = enc w B)
    (ht : s.data dSh1 = enc w t)
    (hu : s.data dOne = enc w u)
    (hres : s.data dOut = enc w (A * t * t + B * t + C))
    (hmid : s.ctrl rMid = w - k) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 18 s = y ∧ y.pc = 122 ∧
      y.st = RamStatus.running ∧
      y.data dSh1 = enc w (t - u * (A * t * t + B * t + C)) ∧
      y.data dOut = enc w (u * (A * (t - u * (A * t * t + B * t + C)) +
        A * (t - u * (A * t * t + B * t + C)) + B)) ∧
      y.data dAcc = s.data dAcc ∧ y.data dCell = s.data dCell ∧
      y.data dX = s.data dX ∧ y.data dOne = s.data dOne ∧
      (∀ c, y.ctrl c = s.ctrl c) ∧
      (∀ d, d ≠ dTmp → d ≠ dSh1 → d ≠ dOut → y.data d = s.data d) ∧
      CtrlBounded y ∧ loadAddrsAt ramInstrAt2 18 s = [] ∧
      storeAddrsAt ramInstrAt2 18 s = [] ∧ y.output = s.output ∧
      (∀ q, q < 18 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 18 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  have hsh : ∀ x : RamState n w, x.ctrl rMid = w - k → x.ctrl rMid < w := by
    intro x hx
    rw [hx]
    omega

  set a1 : RamState n w := { s with pc := 105, data := Function.update s.data dTmp (s.data dOne * s.data dOut) } with has1
  have hrun1 : a1.st = RamStatus.running := hrun
  have ae1 : stepAt ramInstrAt2 s = a1 := by
    rw [has1, stepAt_mulD hrun (by rw [hpc]; rfl), hpc]
  have ahv1 : a1.data dTmp = enc w u * enc w (A * t * t + B * t + C) := by
    rw [has1]
    simp only [Function.update_self]
    rw [hu, hres]
  set a2 : RamState n w := { a1 with pc := 106, data := Function.update a1.data dTmp (a1.data dTmp <<< a1.ctrl rMid) } with has2
  have hrun2 : a2.st = RamStatus.running := hrun
  have ae2 : stepAt ramInstrAt2 a1 = a2 := by
    rw [has2, stepAt_shlD hrun1 (by rw [has1]; rfl) (hsh a1 hmid)]
  have ahv2 : a2.data dTmp = (enc w u * enc w (A * t * t + B * t + C)) <<< (w - k) := by
    rw [has2]
    simp only [Function.update_self]
    rw [ahv1, hmid]
  set a3 : RamState n w := { a2 with pc := 107, data := Function.update a2.data dTmp (a2.data dTmp >>> a2.ctrl rMid) } with has3
  have hrun3 : a3.st = RamStatus.running := hrun
  have ae3 : stepAt ramInstrAt2 a2 = a3 := by
    rw [has3, stepAt_shrD hrun2 (by rw [has2]; rfl) (hsh a2 hmid)]
  have ahv3 : a3.data dTmp = enc w (u * (A * t * t + B * t + C)) := by
    rw [has3]
    simp only [Function.update_self]
    rw [ahv2, hmid]
    exact truncBV_enc_mul hk hkw u (A * t * t + B * t + C)
  have ahv3T : a3.data dSh1 = enc w t := ht
  set a4 : RamState n w := { a3 with pc := 108, data := Function.update a3.data dSh1 (a3.data dSh1 - a3.data dTmp) } with has4
  have hrun4 : a4.st = RamStatus.running := hrun
  have ae4 : stepAt ramInstrAt2 a3 = a4 := by
    rw [has4, stepAt_subD hrun3 (by rw [has3]; rfl)]
  have ahv4 : a4.data dSh1 = enc w t - enc w (u * (A * t * t + B * t + C)) := by
    rw [has4]
    simp only [Function.update_self]
    rw [ahv3T, ahv3]
  set a5 : RamState n w := { a4 with pc := 109, data := Function.update a4.data dSh1 (a4.data dSh1 <<< a4.ctrl rMid) } with has5
  have hrun5 : a5.st = RamStatus.running := hrun
  have ae5 : stepAt ramInstrAt2 a4 = a5 := by
    rw [has5, stepAt_shlD hrun4 (by rw [has4]; rfl) (hsh a4 hmid)]
  have ahv5 : a5.data dSh1 = (enc w t - enc w (u * (A * t * t + B * t + C))) <<< (w - k) := by
    rw [has5]
    simp only [Function.update_self]
    rw [ahv4, hmid]
  set a6 : RamState n w := { a5 with pc := 110, data := Function.update a5.data dSh1 (a5.data dSh1 >>> a5.ctrl rMid) } with has6
  have hrun6 : a6.st = RamStatus.running := hrun
  have ae6 : stepAt ramInstrAt2 a5 = a6 := by
    rw [has6, stepAt_shrD hrun5 (by rw [has5]; rfl) (hsh a5 hmid)]
  have ahv6 : a6.data dSh1 = enc w (t - u * (A * t * t + B * t + C)) := by
    rw [has6]
    simp only [Function.update_self]
    rw [ahv5, hmid]
    exact truncBV_enc_sub hk hkw t (u * (A * t * t + B * t + C))
  have ahv6A : a6.data dAcc = enc w A := hA
  set a7 : RamState n w := { a6 with pc := 111, data := Function.update a6.data dTmp (a6.data dAcc * a6.data dSh1) } with has7
  have hrun7 : a7.st = RamStatus.running := hrun
  have ae7 : stepAt ramInstrAt2 a6 = a7 := by
    rw [has7, stepAt_mulD hrun6 (by rw [has6]; rfl)]
  have ahv7 : a7.data dTmp = enc w A * enc w (t - u * (A * t * t + B * t + C)) := by
    rw [has7]
    simp only [Function.update_self]
    rw [ahv6A, ahv6]
  set a8 : RamState n w := { a7 with pc := 112, data := Function.update a7.data dTmp (a7.data dTmp <<< a7.ctrl rMid) } with has8
  have hrun8 : a8.st = RamStatus.running := hrun
  have ae8 : stepAt ramInstrAt2 a7 = a8 := by
    rw [has8, stepAt_shlD hrun7 (by rw [has7]; rfl) (hsh a7 hmid)]
  have ahv8 : a8.data dTmp = (enc w A * enc w (t - u * (A * t * t + B * t + C))) <<< (w - k) := by
    rw [has8]
    simp only [Function.update_self]
    rw [ahv7, hmid]
  set a9 : RamState n w := { a8 with pc := 113, data := Function.update a8.data dTmp (a8.data dTmp >>> a8.ctrl rMid) } with has9
  have hrun9 : a9.st = RamStatus.running := hrun
  have ae9 : stepAt ramInstrAt2 a8 = a9 := by
    rw [has9, stepAt_shrD hrun8 (by rw [has8]; rfl) (hsh a8 hmid)]
  have ahv9 : a9.data dTmp = enc w (A * (t - u * (A * t * t + B * t + C))) := by
    rw [has9]
    simp only [Function.update_self]
    rw [ahv8, hmid]
    exact truncBV_enc_mul hk hkw A (t - u * (A * t * t + B * t + C))
  set a10 : RamState n w := { a9 with pc := 114, data := Function.update a9.data dTmp (a9.data dTmp + a9.data dTmp) } with has10
  have hrun10 : a10.st = RamStatus.running := hrun
  have ae10 : stepAt ramInstrAt2 a9 = a10 := by
    rw [has10, stepAt_addD hrun9 (by rw [has9]; rfl)]
  have ahv10 : a10.data dTmp = enc w (A * (t - u * (A * t * t + B * t + C))) + enc w (A * (t - u * (A * t * t + B * t + C))) := by
    rw [has10]
    simp only [Function.update_self]
    rw [ahv9]
  set a11 : RamState n w := { a10 with pc := 115, data := Function.update a10.data dTmp (a10.data dTmp <<< a10.ctrl rMid) } with has11
  have hrun11 : a11.st = RamStatus.running := hrun
  have ae11 : stepAt ramInstrAt2 a10 = a11 := by
    rw [has11, stepAt_shlD hrun10 (by rw [has10]; rfl) (hsh a10 hmid)]
  have ahv11 : a11.data dTmp = (enc w (A * (t - u * (A * t * t + B * t + C))) + enc w (A * (t - u * (A * t * t + B * t + C)))) <<< (w - k) := by
    rw [has11]
    simp only [Function.update_self]
    rw [ahv10, hmid]
  set a12 : RamState n w := { a11 with pc := 116, data := Function.update a11.data dTmp (a11.data dTmp >>> a11.ctrl rMid) } with has12
  have hrun12 : a12.st = RamStatus.running := hrun
  have ae12 : stepAt ramInstrAt2 a11 = a12 := by
    rw [has12, stepAt_shrD hrun11 (by rw [has11]; rfl) (hsh a11 hmid)]
  have ahv12 : a12.data dTmp = enc w (A * (t - u * (A * t * t + B * t + C)) + A * (t - u * (A * t * t + B * t + C))) := by
    rw [has12]
    simp only [Function.update_self]
    rw [ahv11, hmid]
    exact truncBV_enc_add hk hkw _ _
  have ahv12B : a12.data dCell = enc w B := hB
  set a13 : RamState n w := { a12 with pc := 117, data := Function.update a12.data dTmp (a12.data dTmp + a12.data dCell) } with has13
  have hrun13 : a13.st = RamStatus.running := hrun
  have ae13 : stepAt ramInstrAt2 a12 = a13 := by
    rw [has13, stepAt_addD hrun12 (by rw [has12]; rfl)]
  have ahv13 : a13.data dTmp = enc w (A * (t - u * (A * t * t + B * t + C)) + A * (t - u * (A * t * t + B * t + C))) + enc w B := by
    rw [has13]
    simp only [Function.update_self]
    rw [ahv12, ahv12B]
  set a14 : RamState n w := { a13 with pc := 118, data := Function.update a13.data dTmp (a13.data dTmp <<< a13.ctrl rMid) } with has14
  have hrun14 : a14.st = RamStatus.running := hrun
  have ae14 : stepAt ramInstrAt2 a13 = a14 := by
    rw [has14, stepAt_shlD hrun13 (by rw [has13]; rfl) (hsh a13 hmid)]
  have ahv14 : a14.data dTmp = (enc w (A * (t - u * (A * t * t + B * t + C)) + A * (t - u * (A * t * t + B * t + C))) + enc w B) <<< (w - k) := by
    rw [has14]
    simp only [Function.update_self]
    rw [ahv13, hmid]
  set a15 : RamState n w := { a14 with pc := 119, data := Function.update a14.data dTmp (a14.data dTmp >>> a14.ctrl rMid) } with has15
  have hrun15 : a15.st = RamStatus.running := hrun
  have ae15 : stepAt ramInstrAt2 a14 = a15 := by
    rw [has15, stepAt_shrD hrun14 (by rw [has14]; rfl) (hsh a14 hmid)]
  have ahv15 : a15.data dTmp = enc w (A * (t - u * (A * t * t + B * t + C)) + A * (t - u * (A * t * t + B * t + C)) + B) := by
    rw [has15]
    simp only [Function.update_self]
    rw [ahv14, hmid]
    exact truncBV_enc_add hk hkw _ _
  have ahv15U : a15.data dOne = enc w u := hu
  set a16 : RamState n w := { a15 with pc := 120, data := Function.update a15.data dOut (a15.data dOne * a15.data dTmp) } with has16
  have hrun16 : a16.st = RamStatus.running := hrun
  have ae16 : stepAt ramInstrAt2 a15 = a16 := by
    rw [has16, stepAt_mulD hrun15 (by rw [has15]; rfl)]
  have ahv16 : a16.data dOut = enc w u * enc w (A * (t - u * (A * t * t + B * t + C)) + A * (t - u * (A * t * t + B * t + C)) + B) := by
    rw [has16]
    simp only [Function.update_self]
    rw [ahv15U, ahv15]
  set a17 : RamState n w := { a16 with pc := 121, data := Function.update a16.data dOut (a16.data dOut <<< a16.ctrl rMid) } with has17
  have hrun17 : a17.st = RamStatus.running := hrun
  have ae17 : stepAt ramInstrAt2 a16 = a17 := by
    rw [has17, stepAt_shlD hrun16 (by rw [has16]; rfl) (hsh a16 hmid)]
  have ahv17 : a17.data dOut = (enc w u * enc w (A * (t - u * (A * t * t + B * t + C)) + A * (t - u * (A * t * t + B * t + C)) + B)) <<< (w - k) := by
    rw [has17]
    simp only [Function.update_self]
    rw [ahv16, hmid]
  set a18 : RamState n w := { a17 with pc := 122, data := Function.update a17.data dOut (a17.data dOut >>> a17.ctrl rMid) } with has18
  have hrun18 : a18.st = RamStatus.running := hrun
  have ae18 : stepAt ramInstrAt2 a17 = a18 := by
    rw [has18, stepAt_shrD hrun17 (by rw [has17]; rfl) (hsh a17 hmid)]
  have ahv18 : a18.data dOut = enc w (u * (A * (t - u * (A * t * t + B * t + C)) + A * (t - u * (A * t * t + B * t + C)) + B)) := by
    rw [has18]
    simp only [Function.update_self]
    rw [ahv17, hmid]
    exact truncBV_enc_mul hk hkw _ _

  have hb1 : CtrlBounded a1 := by
    rw [← ae1]
    exact stepAt_ctrlBounded hbd hrun
  have hb2 : CtrlBounded a2 := by
    rw [← ae2]
    exact stepAt_ctrlBounded hb1 hrun
  have hb3 : CtrlBounded a3 := by
    rw [← ae3]
    exact stepAt_ctrlBounded hb2 hrun
  have hb4 : CtrlBounded a4 := by
    rw [← ae4]
    exact stepAt_ctrlBounded hb3 hrun
  have hb5 : CtrlBounded a5 := by
    rw [← ae5]
    exact stepAt_ctrlBounded hb4 hrun
  have hb6 : CtrlBounded a6 := by
    rw [← ae6]
    exact stepAt_ctrlBounded hb5 hrun
  have hb7 : CtrlBounded a7 := by
    rw [← ae7]
    exact stepAt_ctrlBounded hb6 hrun
  have hb8 : CtrlBounded a8 := by
    rw [← ae8]
    exact stepAt_ctrlBounded hb7 hrun
  have hb9 : CtrlBounded a9 := by
    rw [← ae9]
    exact stepAt_ctrlBounded hb8 hrun
  have hb10 : CtrlBounded a10 := by
    rw [← ae10]
    exact stepAt_ctrlBounded hb9 hrun
  have hb11 : CtrlBounded a11 := by
    rw [← ae11]
    exact stepAt_ctrlBounded hb10 hrun
  have hb12 : CtrlBounded a12 := by
    rw [← ae12]
    exact stepAt_ctrlBounded hb11 hrun
  have hb13 : CtrlBounded a13 := by
    rw [← ae13]
    exact stepAt_ctrlBounded hb12 hrun
  have hb14 : CtrlBounded a14 := by
    rw [← ae14]
    exact stepAt_ctrlBounded hb13 hrun
  have hb15 : CtrlBounded a15 := by
    rw [← ae15]
    exact stepAt_ctrlBounded hb14 hrun
  have hb16 : CtrlBounded a16 := by
    rw [← ae16]
    exact stepAt_ctrlBounded hb15 hrun
  have hb17 : CtrlBounded a17 := by
    rw [← ae17]
    exact stepAt_ctrlBounded hb16 hrun
  have hb18 : CtrlBounded a18 := by
    rw [← ae18]
    exact stepAt_ctrlBounded hb17 hrun
  have hfin : runStepsAt ramInstrAt2 18 s = a18 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3, runStepsAt_succ, ae4, runStepsAt_succ, ae5, runStepsAt_succ, ae6, runStepsAt_succ, ae7, runStepsAt_succ, ae8, runStepsAt_succ, ae9, runStepsAt_succ, ae10, runStepsAt_succ, ae11, runStepsAt_succ, ae12, runStepsAt_succ, ae13, runStepsAt_succ, ae14, runStepsAt_succ, ae15, runStepsAt_succ, ae16, runStepsAt_succ, ae17, runStepsAt_succ, ae18, runStepsAt_zero]
  have q1 : runStepsAt ramInstrAt2 1 s = a1 := ae1
  have q2 : runStepsAt ramInstrAt2 2 s = a2 := by
    rw [runStepsAt_succ, ae1]
    exact ae2
  have q3 : runStepsAt ramInstrAt2 3 s = a3 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2]
    exact ae3
  have q4 : runStepsAt ramInstrAt2 4 s = a4 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3]
    exact ae4
  have q5 : runStepsAt ramInstrAt2 5 s = a5 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3, runStepsAt_succ, ae4]
    exact ae5
  have q6 : runStepsAt ramInstrAt2 6 s = a6 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3, runStepsAt_succ, ae4, runStepsAt_succ, ae5]
    exact ae6
  have q7 : runStepsAt ramInstrAt2 7 s = a7 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3, runStepsAt_succ, ae4, runStepsAt_succ, ae5, runStepsAt_succ, ae6]
    exact ae7
  have q8 : runStepsAt ramInstrAt2 8 s = a8 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3, runStepsAt_succ, ae4, runStepsAt_succ, ae5, runStepsAt_succ, ae6, runStepsAt_succ, ae7]
    exact ae8
  have q9 : runStepsAt ramInstrAt2 9 s = a9 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3, runStepsAt_succ, ae4, runStepsAt_succ, ae5, runStepsAt_succ, ae6, runStepsAt_succ, ae7, runStepsAt_succ, ae8]
    exact ae9
  have q10 : runStepsAt ramInstrAt2 10 s = a10 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3, runStepsAt_succ, ae4, runStepsAt_succ, ae5, runStepsAt_succ, ae6, runStepsAt_succ, ae7, runStepsAt_succ, ae8, runStepsAt_succ, ae9]
    exact ae10
  have q11 : runStepsAt ramInstrAt2 11 s = a11 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3, runStepsAt_succ, ae4, runStepsAt_succ, ae5, runStepsAt_succ, ae6, runStepsAt_succ, ae7, runStepsAt_succ, ae8, runStepsAt_succ, ae9, runStepsAt_succ, ae10]
    exact ae11
  have q12 : runStepsAt ramInstrAt2 12 s = a12 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3, runStepsAt_succ, ae4, runStepsAt_succ, ae5, runStepsAt_succ, ae6, runStepsAt_succ, ae7, runStepsAt_succ, ae8, runStepsAt_succ, ae9, runStepsAt_succ, ae10, runStepsAt_succ, ae11]
    exact ae12
  have q13 : runStepsAt ramInstrAt2 13 s = a13 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3, runStepsAt_succ, ae4, runStepsAt_succ, ae5, runStepsAt_succ, ae6, runStepsAt_succ, ae7, runStepsAt_succ, ae8, runStepsAt_succ, ae9, runStepsAt_succ, ae10, runStepsAt_succ, ae11, runStepsAt_succ, ae12]
    exact ae13
  have q14 : runStepsAt ramInstrAt2 14 s = a14 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3, runStepsAt_succ, ae4, runStepsAt_succ, ae5, runStepsAt_succ, ae6, runStepsAt_succ, ae7, runStepsAt_succ, ae8, runStepsAt_succ, ae9, runStepsAt_succ, ae10, runStepsAt_succ, ae11, runStepsAt_succ, ae12, runStepsAt_succ, ae13]
    exact ae14
  have q15 : runStepsAt ramInstrAt2 15 s = a15 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3, runStepsAt_succ, ae4, runStepsAt_succ, ae5, runStepsAt_succ, ae6, runStepsAt_succ, ae7, runStepsAt_succ, ae8, runStepsAt_succ, ae9, runStepsAt_succ, ae10, runStepsAt_succ, ae11, runStepsAt_succ, ae12, runStepsAt_succ, ae13, runStepsAt_succ, ae14]
    exact ae15
  have q16 : runStepsAt ramInstrAt2 16 s = a16 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3, runStepsAt_succ, ae4, runStepsAt_succ, ae5, runStepsAt_succ, ae6, runStepsAt_succ, ae7, runStepsAt_succ, ae8, runStepsAt_succ, ae9, runStepsAt_succ, ae10, runStepsAt_succ, ae11, runStepsAt_succ, ae12, runStepsAt_succ, ae13, runStepsAt_succ, ae14, runStepsAt_succ, ae15]
    exact ae16
  have q17 : runStepsAt ramInstrAt2 17 s = a17 := by
    rw [runStepsAt_succ, ae1, runStepsAt_succ, ae2, runStepsAt_succ, ae3, runStepsAt_succ, ae4, runStepsAt_succ, ae5, runStepsAt_succ, ae6, runStepsAt_succ, ae7, runStepsAt_succ, ae8, runStepsAt_succ, ae9, runStepsAt_succ, ae10, runStepsAt_succ, ae11, runStepsAt_succ, ae12, runStepsAt_succ, ae13, runStepsAt_succ, ae14, runStepsAt_succ, ae15, runStepsAt_succ, ae16]
    exact ae17
  have hloads : loadAddrsAt ramInstrAt2 18 s = [] := by
    apply loadAddrsAt_eq_nil
    intro t ht d ca
    interval_cases t
    · show ramInstrAt2 s.pc ≠ .loadD d ca
      rw [hpc]
      intro hh; cases hh
    · rw [q1]
      intro hh; cases hh
    · rw [q2]
      intro hh; cases hh
    · rw [q3]
      intro hh; cases hh
    · rw [q4]
      intro hh; cases hh
    · rw [q5]
      intro hh; cases hh
    · rw [q6]
      intro hh; cases hh
    · rw [q7]
      intro hh; cases hh
    · rw [q8]
      intro hh; cases hh
    · rw [q9]
      intro hh; cases hh
    · rw [q10]
      intro hh; cases hh
    · rw [q11]
      intro hh; cases hh
    · rw [q12]
      intro hh; cases hh
    · rw [q13]
      intro hh; cases hh
    · rw [q14]
      intro hh; cases hh
    · rw [q15]
      intro hh; cases hh
    · rw [q16]
      intro hh; cases hh
    · rw [q17]
      intro hh; cases hh
  have hstores : storeAddrsAt ramInstrAt2 18 s = [] := by
    apply storeAddrsAt_eq_nil
    intro t ht ca ds
    interval_cases t
    · show ramInstrAt2 s.pc ≠ .storeD ca ds
      rw [hpc]
      intro hh; cases hh
    · rw [q1]
      intro hh; cases hh
    · rw [q2]
      intro hh; cases hh
    · rw [q3]
      intro hh; cases hh
    · rw [q4]
      intro hh; cases hh
    · rw [q5]
      intro hh; cases hh
    · rw [q6]
      intro hh; cases hh
    · rw [q7]
      intro hh; cases hh
    · rw [q8]
      intro hh; cases hh
    · rw [q9]
      intro hh; cases hh
    · rw [q10]
      intro hh; cases hh
    · rw [q11]
      intro hh; cases hh
    · rw [q12]
      intro hh; cases hh
    · rw [q13]
      intro hh; cases hh
    · rw [q14]
      intro hh; cases hh
    · rw [q15]
      intro hh; cases hh
    · rw [q16]
      intro hh; cases hh
    · rw [q17]
      intro hh; cases hh
  have hmin : ∀ q, q < 18 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
    intro q hq
    interval_cases q
    · exact hrun
    · rw [q1]
      exact hrun
    · rw [q2]
      exact hrun
    · rw [q3]
      exact hrun
    · rw [q4]
      exact hrun
    · rw [q5]
      exact hrun
    · rw [q6]
      exact hrun
    · rw [q7]
      exact hrun
    · rw [q8]
      exact hrun
    · rw [q9]
      exact hrun
    · rw [q10]
      exact hrun
    · rw [q11]
      exact hrun
    · rw [q12]
      exact hrun
    · rw [q13]
      exact hrun
    · rw [q14]
      exact hrun
    · rw [q15]
      exact hrun
    · rw [q16]
      exact hrun
    · rw [q17]
      exact hrun

  have hpc71 : ∀ q, q < 18 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
    intro q hq
    interval_cases q
    · show s.pc ≠ 71
      rw [hpc]; decide
    · rw [q1]; simp only [has1]; decide
    · rw [q2]; simp only [has2]; decide
    · rw [q3]; simp only [has3]; decide
    · rw [q4]; simp only [has4]; decide
    · rw [q5]; simp only [has5]; decide
    · rw [q6]; simp only [has6]; decide
    · rw [q7]; simp only [has7]; decide
    · rw [q8]; simp only [has8]; decide
    · rw [q9]; simp only [has9]; decide
    · rw [q10]; simp only [has10]; decide
    · rw [q11]; simp only [has11]; decide
    · rw [q12]; simp only [has12]; decide
    · rw [q13]; simp only [has13]; decide
    · rw [q14]; simp only [has14]; decide
    · rw [q15]; simp only [has15]; decide
    · rw [q16]; simp only [has16]; decide
    · rw [q17]; simp only [has17]; decide
  refine ⟨a18, hfin, rfl, hrun, ahv6, ahv18, rfl, rfl, rfl, rfl, ?_, ?_,
    hb18, hloads, hstores, ?_, hmin, hpc71⟩
  · intro c
    simp only [has18, has17, has16, has15, has14, has13, has12, has11, has10, has9, has8, has7, has6, has5, has4, has3, has2, has1]
  · intro d hd1 hd2 hd3
    simp only [has18, has17, has16, has15, has14, has13, has12, has11, has10, has9, has8, has7, has6, has5, has4, has3, has2, has1, Function.update_of_ne hd1, Function.update_of_ne hd2,
      Function.update_of_ne hd3]
  · rw [← hfin]
    exact runStepsAt_output_of_storeAddrsAt_eq_nil 18 s hstores

/-- Newton round segment 3 (labels 122–130, 9 steps): inverse update
`u' = u * (2 - u * derivative)` in `dOne` and round-counter decrement. -/
theorem ramNewtonRoundSeg3 {n w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w)
    (u r : ZMod (2 ^ k)) (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 122)
    (hu : s.data dOne = enc w u) (hres : s.data dOut = enc w r)
    (hmid : s.ctrl rMid = w - k) (hOne : s.ctrl rOne = 1)
    (hm : 1 ≤ s.ctrl rLo) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 9 s = y ∧ y.pc = 85 ∧
      y.st = RamStatus.running ∧ y.data dOne = enc w (u * (2 - r)) ∧
      y.data dSh1 = s.data dSh1 ∧ y.data dAcc = s.data dAcc ∧
      y.data dCell = s.data dCell ∧ y.data dX = s.data dX ∧
      y.data dZero = s.data dZero ∧ y.data dOut = s.data dOut ∧
      y.ctrl rLo = s.ctrl rLo - 1 ∧ y.ctrl rMid = w - k ∧
      y.ctrl rOne = 1 ∧ (∀ c, c ≠ rLo → y.ctrl c = s.ctrl c) ∧
      (∀ d, d ≠ dOne → d ≠ dTmp → y.data d = s.data d) ∧
      CtrlBounded y ∧ loadAddrsAt ramInstrAt2 9 s = [] ∧
      storeAddrsAt ramInstrAt2 9 s = [] ∧ y.output = s.output ∧
      (∀ q, q < 9 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  have hsh : ∀ x : RamState n w, x.ctrl rMid = w - k → x.ctrl rMid < w := by
    intro x hx
    rw [hx]
    omega

  set b1 : RamState n w := { s with pc := 123, data := Function.update s.data dTmp (BitVec.ofNat w 2) } with hsxb1
  have hrun1 : b1.st = RamStatus.running := hrun
  have be1 : stepAt ramInstrAt2 s = b1 := by
    rw [hsxb1, stepAt_constD hrun (by rw [hpc]; rfl), hpc]
  have bhv1 : b1.data dTmp = BitVec.ofNat w 2 := by
    rw [hsxb1]
    simp only [Function.update_self]
  have bhv1D : b1.data dOut = enc w (r) := hres
  set b2 : RamState n w := { b1 with pc := 124, data := Function.update b1.data dTmp (b1.data dTmp - b1.data dOut) } with hsxb2
  have hrun2 : b2.st = RamStatus.running := hrun
  have be2 : stepAt ramInstrAt2 b1 = b2 := by
    rw [hsxb2, stepAt_subD hrun1 (by rw [hsxb1]; rfl)]
  have bhv2 : b2.data dTmp = BitVec.ofNat w 2 - enc w (r) := by
    rw [hsxb2]
    simp only [Function.update_self]
    rw [bhv1, bhv1D]
  set b3 : RamState n w := { b2 with pc := 125, data := Function.update b2.data dTmp (b2.data dTmp <<< b2.ctrl rMid) } with hsxb3
  have hrun3 : b3.st = RamStatus.running := hrun
  have be3 : stepAt ramInstrAt2 b2 = b3 := by
    rw [hsxb3, stepAt_shlD hrun2 (by rw [hsxb2]; rfl) (hsh b2 hmid)]
  have bhv3 : b3.data dTmp = (BitVec.ofNat w 2 - enc w (r)) <<< (w - k) := by
    rw [hsxb3]
    simp only [Function.update_self]
    rw [bhv2, hmid]
  set b4 : RamState n w := { b3 with pc := 126, data := Function.update b3.data dTmp (b3.data dTmp >>> b3.ctrl rMid) } with hsxb4
  have hrun4 : b4.st = RamStatus.running := hrun
  have be4 : stepAt ramInstrAt2 b3 = b4 := by
    rw [hsxb4, stepAt_shrD hrun3 (by rw [hsxb3]; rfl) (hsh b3 hmid)]
  have bhv4 : b4.data dTmp = enc w (2 - r) := by
    rw [hsxb4]
    simp only [Function.update_self]
    rw [bhv3, hmid]
    exact truncBV_two_sub_enc hk hkw _
  have bhv4U : b4.data dOne = enc w u := hu
  set b5 : RamState n w := { b4 with pc := 127, data := Function.update b4.data dOne (b4.data dOne * b4.data dTmp) } with hsxb5
  have hrun5 : b5.st = RamStatus.running := hrun
  have be5 : stepAt ramInstrAt2 b4 = b5 := by
    rw [hsxb5, stepAt_mulD hrun4 (by rw [hsxb4]; rfl)]
  have bhv5 : b5.data dOne = enc w u * enc w (2 - r) := by
    rw [hsxb5]
    simp only [Function.update_self]
    rw [bhv4U, bhv4]
  set b6 : RamState n w := { b5 with pc := 128, data := Function.update b5.data dOne (b5.data dOne <<< b5.ctrl rMid) } with hsxb6
  have hrun6 : b6.st = RamStatus.running := hrun
  have be6 : stepAt ramInstrAt2 b5 = b6 := by
    rw [hsxb6, stepAt_shlD hrun5 (by rw [hsxb5]; rfl) (hsh b5 hmid)]
  have bhv6 : b6.data dOne = (enc w u * enc w (2 - r)) <<< (w - k) := by
    rw [hsxb6]
    simp only [Function.update_self]
    rw [bhv5, hmid]
  set b7 : RamState n w := { b6 with pc := 129, data := Function.update b6.data dOne (b6.data dOne >>> b6.ctrl rMid) } with hsxb7
  have hrun7 : b7.st = RamStatus.running := hrun
  have be7 : stepAt ramInstrAt2 b6 = b7 := by
    rw [hsxb7, stepAt_shrD hrun6 (by rw [hsxb6]; rfl) (hsh b6 hmid)]
  have bhv7 : b7.data dOne = enc w (u * (2 - r)) := by
    rw [hsxb7]
    simp only [Function.update_self]
    rw [bhv6, hmid]
    exact truncBV_enc_mul hk hkw _ _
  set b8 : RamState n w := { b7 with pc := 130, ctrl := Function.update b7.ctrl rLo (b7.ctrl rLo - b7.ctrl rOne) } with hsxb8
  have hrun8 : b8.st = RamStatus.running := hrun
  have be8 : stepAt ramInstrAt2 b7 = b8 := by
    rw [hsxb8, stepAt_subC hrun7 (by rw [hsxb7]; rfl) (by
      show b7.ctrl rOne ≤ b7.ctrl rLo
      rw [show b7.ctrl rOne = 1 from hOne, show b7.ctrl rLo = s.ctrl rLo from rfl]
      exact hm)]
  have bhv8 : b8.ctrl rLo = s.ctrl rLo - 1 := by
    rw [hsxb8]
    simp only [Function.update_self]
    rw [show b7.ctrl rOne = 1 from hOne, show b7.ctrl rLo = s.ctrl rLo from rfl]
  set b9 : RamState n w := { b8 with pc := 85 } with hsxb9
  have hrun9 : b9.st = RamStatus.running := hrun
  have be9 : stepAt ramInstrAt2 b8 = b9 := by
    rw [hsxb9, stepAt_jump hrun8 (by rw [hsxb8]; rfl)]

  have hb1 : CtrlBounded b1 := by
    rw [← be1]
    exact stepAt_ctrlBounded hbd hrun
  have hb2 : CtrlBounded b2 := by
    rw [← be2]
    exact stepAt_ctrlBounded hb1 hrun
  have hb3 : CtrlBounded b3 := by
    rw [← be3]
    exact stepAt_ctrlBounded hb2 hrun
  have hb4 : CtrlBounded b4 := by
    rw [← be4]
    exact stepAt_ctrlBounded hb3 hrun
  have hb5 : CtrlBounded b5 := by
    rw [← be5]
    exact stepAt_ctrlBounded hb4 hrun
  have hb6 : CtrlBounded b6 := by
    rw [← be6]
    exact stepAt_ctrlBounded hb5 hrun
  have hb7 : CtrlBounded b7 := by
    rw [← be7]
    exact stepAt_ctrlBounded hb6 hrun
  have hb8 : CtrlBounded b8 := by
    rw [← be8]
    exact stepAt_ctrlBounded hb7 hrun
  have hb9 : CtrlBounded b9 := by
    rw [← be9]
    exact stepAt_ctrlBounded hb8 hrun
  have hfin : runStepsAt ramInstrAt2 9 s = b9 := by
    rw [runStepsAt_succ, be1, runStepsAt_succ, be2, runStepsAt_succ, be3, runStepsAt_succ, be4, runStepsAt_succ, be5, runStepsAt_succ, be6, runStepsAt_succ, be7, runStepsAt_succ, be8, runStepsAt_succ, be9, runStepsAt_zero]
  have q1 : runStepsAt ramInstrAt2 1 s = b1 := be1
  have q2 : runStepsAt ramInstrAt2 2 s = b2 := by
    rw [runStepsAt_succ, be1]
    exact be2
  have q3 : runStepsAt ramInstrAt2 3 s = b3 := by
    rw [runStepsAt_succ, be1, runStepsAt_succ, be2]
    exact be3
  have q4 : runStepsAt ramInstrAt2 4 s = b4 := by
    rw [runStepsAt_succ, be1, runStepsAt_succ, be2, runStepsAt_succ, be3]
    exact be4
  have q5 : runStepsAt ramInstrAt2 5 s = b5 := by
    rw [runStepsAt_succ, be1, runStepsAt_succ, be2, runStepsAt_succ, be3, runStepsAt_succ, be4]
    exact be5
  have q6 : runStepsAt ramInstrAt2 6 s = b6 := by
    rw [runStepsAt_succ, be1, runStepsAt_succ, be2, runStepsAt_succ, be3, runStepsAt_succ, be4, runStepsAt_succ, be5]
    exact be6
  have q7 : runStepsAt ramInstrAt2 7 s = b7 := by
    rw [runStepsAt_succ, be1, runStepsAt_succ, be2, runStepsAt_succ, be3, runStepsAt_succ, be4, runStepsAt_succ, be5, runStepsAt_succ, be6]
    exact be7
  have q8 : runStepsAt ramInstrAt2 8 s = b8 := by
    rw [runStepsAt_succ, be1, runStepsAt_succ, be2, runStepsAt_succ, be3, runStepsAt_succ, be4, runStepsAt_succ, be5, runStepsAt_succ, be6, runStepsAt_succ, be7]
    exact be8
  have hloads : loadAddrsAt ramInstrAt2 9 s = [] := by
    apply loadAddrsAt_eq_nil
    intro t ht d ca
    interval_cases t
    · show ramInstrAt2 s.pc ≠ .loadD d ca
      rw [hpc]
      intro hh; cases hh
    · rw [q1]
      intro hh; cases hh
    · rw [q2]
      intro hh; cases hh
    · rw [q3]
      intro hh; cases hh
    · rw [q4]
      intro hh; cases hh
    · rw [q5]
      intro hh; cases hh
    · rw [q6]
      intro hh; cases hh
    · rw [q7]
      intro hh; cases hh
    · rw [q8]
      intro hh; cases hh
  have hstores : storeAddrsAt ramInstrAt2 9 s = [] := by
    apply storeAddrsAt_eq_nil
    intro t ht ca ds
    interval_cases t
    · show ramInstrAt2 s.pc ≠ .storeD ca ds
      rw [hpc]
      intro hh; cases hh
    · rw [q1]
      intro hh; cases hh
    · rw [q2]
      intro hh; cases hh
    · rw [q3]
      intro hh; cases hh
    · rw [q4]
      intro hh; cases hh
    · rw [q5]
      intro hh; cases hh
    · rw [q6]
      intro hh; cases hh
    · rw [q7]
      intro hh; cases hh
    · rw [q8]
      intro hh; cases hh
  have hmin : ∀ q, q < 9 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
    intro q hq
    interval_cases q
    · exact hrun
    · rw [q1]
      exact hrun
    · rw [q2]
      exact hrun
    · rw [q3]
      exact hrun
    · rw [q4]
      exact hrun
    · rw [q5]
      exact hrun
    · rw [q6]
      exact hrun
    · rw [q7]
      exact hrun
    · rw [q8]
      exact hrun

  have hpc71 : ∀ q, q < 9 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
    intro q hq
    interval_cases q
    · show s.pc ≠ 71
      rw [hpc]; decide
    · rw [q1]; simp only [hsxb1]; decide
    · rw [q2]; simp only [hsxb2]; decide
    · rw [q3]; simp only [hsxb3]; decide
    · rw [q4]; simp only [hsxb4]; decide
    · rw [q5]; simp only [hsxb5]; decide
    · rw [q6]; simp only [hsxb6]; decide
    · rw [q7]; simp only [hsxb7]; decide
    · rw [q8]; simp only [hsxb8]; decide
  refine ⟨b9, hfin, rfl, hrun, bhv7, rfl, rfl, rfl, rfl, rfl, rfl, bhv8, hmid,
    hOne, ?_, ?_, hb9, hloads, hstores, ?_, hmin, hpc71⟩
  · intro c hc
    simp only [hsxb9, hsxb8, hsxb7, hsxb6, hsxb5, hsxb4, hsxb3, hsxb2, hsxb1, Function.update_of_ne hc]
  · intro d hd1 hd2
    simp only [hsxb9, hsxb8, hsxb7, hsxb6, hsxb5, hsxb4, hsxb3, hsxb2, hsxb1, Function.update_of_ne hd1, Function.update_of_ne hd2]
  · rw [← hfin]
    exact runStepsAt_output_of_storeAddrsAt_eq_nil 9 s hstores

/-- One coupled Newton round (42 steps), composed from the three segment
lemmas. The derivative uses the new root `t'`, matching
`CoupledNewton.step` exactly. -/
theorem ramNewtonRound {n w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w)
    (A B C t u : ZMod (2 ^ k)) (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 89)
    (hA : s.data dAcc = enc w A) (hB : s.data dCell = enc w B)
    (hC : s.data dX = enc w C)
    (ht : s.data dSh1 = enc w t) (hu : s.data dOne = enc w u)
    (hmid : s.ctrl rMid = w - k) (hOne : s.ctrl rOne = 1)
    (hm : 1 ≤ s.ctrl rLo) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 42 s = y ∧ y.pc = 85 ∧
      y.st = RamStatus.running ∧
      y.data dSh1 = enc w (CoupledNewton.step A B C t u).1 ∧
      y.data dOne = enc w (CoupledNewton.step A B C t u).2 ∧
      y.data dAcc = s.data dAcc ∧ y.data dCell = s.data dCell ∧
      y.data dX = s.data dX ∧ y.data dZero = s.data dZero ∧
      y.ctrl rLo = s.ctrl rLo - 1 ∧ y.ctrl rMid = w - k ∧
      y.ctrl rOne = 1 ∧
      (∀ c, c ≠ rLo → y.ctrl c = s.ctrl c) ∧
      (∀ d, d ≠ dSh1 → d ≠ dOne → d ≠ dOut → d ≠ dTmp →
        y.data d = s.data d) ∧
      CtrlBounded y ∧ loadAddrsAt ramInstrAt2 42 s = [] ∧
      storeAddrsAt ramInstrAt2 42 s = [] ∧ y.output = s.output ∧
      (∀ q, q < 42 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 42 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  obtain ⟨y1, h1fin, h1pc, h1st, h1out, h1A, h1B, h1C, h1T, h1U, h1Z, h1ctrl,
    h1frame, h1bd, h1loads, h1stores, h1outp, h1min, h1pc71⟩ :=
    ramNewtonRoundSeg1 hk hkw A B C t s hrun hpc hA hB hC ht hmid hbd
  obtain ⟨y2, h2fin, h2pc, h2st, h2T, h2O, h2A, h2B, h2C, h2U, h2ctrl,
    h2frame, h2bd, h2loads, h2stores, h2outp, h2min, h2pc71⟩ :=
    ramNewtonRoundSeg2 hk hkw A B C t u y1 h1st h1pc (h1A.trans hA)
      (h1B.trans hB) (h1T.trans ht) (h1U.trans hu) h1out
      ((h1ctrl rMid).trans hmid) h1bd
  have hm2 : 1 ≤ y2.ctrl rLo := by
    rw [h2ctrl rLo, h1ctrl rLo]
    exact hm
  obtain ⟨y3, h3fin, h3pc, h3st, h3U, h3T, h3A, h3B, h3C, h3Z, h3O, h3Lo,
    h3Mid, h3One, h3ctrl, h3frame, h3bd, h3loads, h3stores, h3outp, h3min,
    h3pc71⟩ :=
    ramNewtonRoundSeg3 hk hkw u
      (u * (A * (t - u * (A * t * t + B * t + C)) +
        A * (t - u * (A * t * t + B * t + C)) + B))
      y2 h2st h2pc (h2U.trans (h1U.trans hu)) h2O
      (((h2ctrl rMid).trans (h1ctrl rMid)).trans hmid)
      (((h2ctrl rOne).trans (h1ctrl rOne)).trans hOne) hm2 h2bd
  have hstep1 : (CoupledNewton.step A B C t u).1 =
      t - u * (A * t * t + B * t + C) := by
    show t - u * CoupledNewton.polynomial A B C t = _
    unfold CoupledNewton.polynomial
    rw [pow_two]
    ring
  have hstep2 : (CoupledNewton.step A B C t u).2 =
      u * (2 - u * (A * (t - u * (A * t * t + B * t + C)) +
        A * (t - u * (A * t * t + B * t + C)) + B)) := by
    show u * (2 - u * CoupledNewton.derivative A B
      (t - u * CoupledNewton.polynomial A B C t)) = _
    unfold CoupledNewton.derivative CoupledNewton.polynomial
    rw [pow_two]
    ring
  have hpc71 : ∀ q, q < 42 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
    intro q hq
    by_cases hq1 : q < 15
    · exact h1pc71 q hq1
    · by_cases hq2 : q < 33
      · rw [show q = 15 + (q - 15) by omega, runStepsAt_add, h1fin]
        exact h2pc71 (q - 15) (by omega)
      · rw [show q = 33 + (q - 33) by omega, show (33 : ℕ) = 15 + 18 from rfl,
          runStepsAt_add, runStepsAt_add, h1fin, h2fin]
        exact h3pc71 (q - 33) (by omega)
  refine ⟨y3, ?_, h3pc, h3st, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h3Mid, h3One, ?_,
    ?_, h3bd, ?_, ?_, ?_, ?_, hpc71⟩
  · rw [show (42 : ℕ) = 15 + 18 + 9 from rfl, runStepsAt_add, runStepsAt_add,
      h1fin, h2fin]
    exact h3fin
  · rw [hstep1]
    exact h3T.trans h2T
  · rw [hstep2]
    exact h3U
  · exact h3A.trans (h2A.trans h1A)
  · exact h3B.trans (h2B.trans h1B)
  · exact h3C.trans (h2C.trans h1C)
  · exact h3Z.trans ((h2frame dZero (by decide) (by decide) (by decide)).trans
      (h1frame dZero (by decide) (by decide)))
  · rw [h3Lo, h2ctrl rLo, h1ctrl rLo]
  · intro c hc
    exact (h3ctrl c hc).trans ((h2ctrl c).trans (h1ctrl c))
  · intro d hd1 hd2 hd3 hd4
    exact (h3frame d hd2 hd4).trans
      ((h2frame d hd4 hd1 hd3).trans (h1frame d hd3 hd4))
  · rw [show (42 : ℕ) = 15 + 18 + 9 from rfl, loadAddrsAt_add, loadAddrsAt_add,
      runStepsAt_add, h1fin, h2fin, h1loads, h2loads, h3loads]
    rfl
  · rw [show (42 : ℕ) = 15 + 18 + 9 from rfl, storeAddrsAt_add, storeAddrsAt_add,
      runStepsAt_add, h1fin, h2fin, h1stores, h2stores, h3stores]
    rfl
  · exact h3outp.trans (h2outp.trans h1outp)
  · intro q hq
    by_cases hq1 : q < 15
    · exact h1min q hq1
    · by_cases hq2 : q < 33
      · rw [show q = 15 + (q - 15) by omega, runStepsAt_add, h1fin]
        exact h2min (q - 15) (by omega)
      · rw [show q = 33 + (q - 33) by omega, show (33 : ℕ) = 15 + 18 from rfl,
          runStepsAt_add, runStepsAt_add, h1fin, h2fin]
        exact h3min (q - 33) (by omega)
/-- Newton loop (labels 85–130): `m` remaining rounds from `t, u` to
`CoupledNewton.rounds A B C m (t, u)`, exiting at `pcNewtonExit`. -/
theorem ramNewtonLoop {n w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w)
    (A B C : ZMod (2 ^ k)) :
    ∀ (m : ℕ) (s : RamState n w) (t u : ZMod (2 ^ k)),
      s.pc = 85 → s.st = RamStatus.running → s.ctrl rLo = m →
      s.data dSh1 = enc w t → s.data dOne = enc w u →
      s.data dAcc = enc w A → s.data dCell = enc w B →
      s.data dX = enc w C → s.ctrl rMid = w - k → s.ctrl rOne = 1 →
      CtrlBounded s →
      ∃ y : RamState n w, runStepsAt ramInstrAt2 (45 * m + 4) s = y ∧
        y.pc = pcNewtonExit ∧ y.st = RamStatus.running ∧
        y.data dSh1 = enc w (CoupledNewton.rounds A B C m (t, u)).1 ∧
        y.data dOne = enc w (CoupledNewton.rounds A B C m (t, u)).2 ∧
        y.data dAcc = s.data dAcc ∧ y.data dCell = s.data dCell ∧
        y.data dX = s.data dX ∧ y.data dZero = s.data dZero ∧
        y.ctrl rMid = w - k ∧ y.ctrl rOne = 1 ∧
        (∀ c, c ≠ rLo → c ≠ rTmp2 → c ≠ rCond → y.ctrl c = s.ctrl c) ∧
        (∀ d, d ≠ dSh1 → d ≠ dOne → d ≠ dOut → d ≠ dTmp →
          y.data d = s.data d) ∧
        CtrlBounded y ∧ loadAddrsAt ramInstrAt2 (45 * m + 4) s = [] ∧
        storeAddrsAt ramInstrAt2 (45 * m + 4) s = [] ∧
        y.output = s.output ∧
        (∀ q, q < 45 * m + 4 →
          (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
        (∀ q, q < 45 * m + 4 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  intro m
  induction m with
  | zero =>
      intro s t u hpc hrun hLo ht hu hA hB hC hmid hOne hbd
      have h0lt : 0 < ctrlBound n w := ctrlBound_pos n w
      set x1 : RamState n w := { s with pc := 86, ctrl := Function.update s.ctrl rTmp2 0 } with hsx1
      have hrun1 : x1.st = RamStatus.running := hrun
      have e1 : stepAt ramInstrAt2 s = x1 := by
        rw [hsx1, stepAt_constC hrun (by rw [hpc]; rfl) h0lt, hpc]
      have hv1Tmp2 : x1.ctrl rTmp2 = 0 := by
        rw [hsx1]
        simp only [Function.update_self]
      have hv1Lo : x1.ctrl rLo = 0 := by
        rw [hsx1]
        simp [Function.update_of_ne (show rLo ≠ rTmp2 by decide), hLo]
      set x2 : RamState n w := { x1 with pc := 87, ctrl := Function.update x1.ctrl rCond (if x1.ctrl rTmp2 < x1.ctrl rLo then 1 else 0) } with hsx2
      have hrun2 : x2.st = RamStatus.running := hrun
      have hc2 : x2.ctrl rCond = 0 := by
        rw [hsx2]
        simp only [Function.update_self]
        rw [ite_eq_right (show ¬ x1.ctrl rTmp2 < x1.ctrl rLo by
          rw [hv1Tmp2, hv1Lo]; decide)]
      have e2 : stepAt ramInstrAt2 x1 = x2 := by
        rw [hsx2, stepAt_cmpLTC hrun1 (by rw [hsx1]; rfl)]
      set x3 : RamState n w := { x2 with pc := 88 } with hsx3
      have hrun3 : x3.st = RamStatus.running := hrun
      have e3 : stepAt ramInstrAt2 x2 = x3 := by
        rw [hsx3, stepAt_jumpIfC hrun2 (by rw [hsx2]; rfl),
          ite_eq_right (show ¬ x2.ctrl rCond ≠ 0 by rw [hc2]; decide)]
      set x4 : RamState n w := { x3 with pc := pcNewtonExit } with hsx4
      have e4 : stepAt ramInstrAt2 x3 = x4 := by
        rw [hsx4, stepAt_jump hrun3 (by rw [hsx3]; rfl)]
      have hb1 : CtrlBounded x1 := by
        rw [← e1]
        exact stepAt_ctrlBounded hbd hrun
      have hb2 : CtrlBounded x2 := by
        rw [← e2]
        exact stepAt_ctrlBounded hb1 hrun1
      have hb3 : CtrlBounded x3 := by
        rw [← e3]
        exact stepAt_ctrlBounded hb2 hrun2
      have hb4 : CtrlBounded x4 := by
        rw [← e4]
        exact stepAt_ctrlBounded hb3 hrun3
      have hfin : runStepsAt ramInstrAt2 4 s = x4 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_succ, e4, runStepsAt_zero]
      have r1 : runStepsAt ramInstrAt2 1 s = x1 := e1
      have r2 : runStepsAt ramInstrAt2 2 s = x2 := by
        rw [runStepsAt_succ, e1]
        exact e2
      have r3 : runStepsAt ramInstrAt2 3 s = x3 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
        exact e3
      have hloads : loadAddrsAt ramInstrAt2 4 s = [] := by
        apply loadAddrsAt_eq_nil
        intro t ht d ca
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .loadD d ca
          rw [hpc]
          intro hh; cases hh
        · rw [r1]
          intro hh; cases hh
        · rw [r2]
          intro hh; cases hh
        · rw [r3]
          intro hh; cases hh
      have hstores : storeAddrsAt ramInstrAt2 4 s = [] := by
        apply storeAddrsAt_eq_nil
        intro t ht ca ds
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .storeD ca ds
          rw [hpc]
          intro hh; cases hh
        · rw [r1]
          intro hh; cases hh
        · rw [r2]
          intro hh; cases hh
        · rw [r3]
          intro hh; cases hh
      have hmin : ∀ q, q < 4 →
          (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
        intro q hq
        interval_cases q
        · exact hrun
        · rw [r1]
          exact hrun
        · rw [r2]
          exact hrun
        · rw [r3]
          exact hrun
      have hpc71 : ∀ q, q < 4 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
        intro q hq
        interval_cases q
        · show s.pc ≠ 71
          rw [hpc]; decide
        · rw [r1]; simp only [hsx1]; decide
        · rw [r2]; simp only [hsx2]; decide
        · rw [r3]; simp only [hsx3]; decide
      refine ⟨x4, hfin, rfl, hrun, ht, hu, rfl, rfl, rfl, rfl, hmid, hOne,
        ?_, fun d _ _ _ _ => rfl, hb4, hloads, hstores, ?_, hmin, hpc71⟩
      · intro c hc1 hc2 hc3
        simp only [hsx4, hsx3, hsx2, hsx1, Function.update_of_ne hc3,
          Function.update_of_ne hc2]
      · rw [← hfin]
        exact runStepsAt_output_of_storeAddrsAt_eq_nil 4 s hstores
  | succ m ih =>
      intro s t u hpc hrun hLo ht hu hA hB hC hmid hOne hbd
      have h0lt : 0 < ctrlBound n w := ctrlBound_pos n w
      set x1 : RamState n w := { s with pc := 86, ctrl := Function.update s.ctrl rTmp2 0 } with hsx1
      have hrun1 : x1.st = RamStatus.running := hrun
      have e1 : stepAt ramInstrAt2 s = x1 := by
        rw [hsx1, stepAt_constC hrun (by rw [hpc]; rfl) h0lt, hpc]
      have hv1Tmp2 : x1.ctrl rTmp2 = 0 := by
        rw [hsx1]
        simp only [Function.update_self]
      have hv1Lo : x1.ctrl rLo = m + 1 := by
        rw [hsx1]
        simp [Function.update_of_ne (show rLo ≠ rTmp2 by decide), hLo]
      set x2 : RamState n w := { x1 with pc := 87, ctrl := Function.update x1.ctrl rCond (if x1.ctrl rTmp2 < x1.ctrl rLo then 1 else 0) } with hsx2
      have hrun2 : x2.st = RamStatus.running := hrun
      have hc2 : x2.ctrl rCond = 1 := by
        rw [hsx2]
        simp only [Function.update_self]
        rw [ite_eq_left (show x1.ctrl rTmp2 < x1.ctrl rLo by
          rw [hv1Tmp2, hv1Lo]; omega)]
      have e2 : stepAt ramInstrAt2 x1 = x2 := by
        rw [hsx2, stepAt_cmpLTC hrun1 (by rw [hsx1]; rfl)]
      set x3 : RamState n w := { x2 with pc := 89 } with hsx3
      have hrun3 : x3.st = RamStatus.running := hrun
      have e3 : stepAt ramInstrAt2 x2 = x3 := by
        rw [hsx3, stepAt_jumpIfC hrun2 (by rw [hsx2]; rfl),
          ite_eq_left (show x2.ctrl rCond ≠ 0 by rw [hc2]; decide)]
      have hv3Lo : x3.ctrl rLo = m + 1 := by
        rw [hsx3, hsx2, hsx1]
        simp [Function.update_of_ne (show rLo ≠ rCond by decide),
          Function.update_of_ne (show rLo ≠ rTmp2 by decide), hLo]
      have hb1 : CtrlBounded x1 := by
        rw [← e1]
        exact stepAt_ctrlBounded hbd hrun
      have hb2 : CtrlBounded x2 := by
        rw [← e2]
        exact stepAt_ctrlBounded hb1 hrun1
      have hb3 : CtrlBounded x3 := by
        rw [← e3]
        exact stepAt_ctrlBounded hb2 hrun2
      have hfin3 : runStepsAt ramInstrAt2 3 s = x3 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_zero]
      have q1 : runStepsAt ramInstrAt2 1 s = x1 := e1
      have q2 : runStepsAt ramInstrAt2 2 s = x2 := by
        rw [runStepsAt_succ, e1]
        exact e2
      have hloads3 : loadAddrsAt ramInstrAt2 3 s = [] := by
        apply loadAddrsAt_eq_nil
        intro t ht d ca
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .loadD d ca
          rw [hpc]
          intro hh; cases hh
        · rw [q1]
          intro hh; cases hh
        · rw [q2]
          intro hh; cases hh
      have hstores3 : storeAddrsAt ramInstrAt2 3 s = [] := by
        apply storeAddrsAt_eq_nil
        intro t ht ca ds
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .storeD ca ds
          rw [hpc]
          intro hh; cases hh
        · rw [q1]
          intro hh; cases hh
        · rw [q2]
          intro hh; cases hh
      obtain ⟨y1, hRfin, hRpc, hRst, hRT, hRU, hRA, hRB, hRC, hRZ, hRLo,
        hRMid, hROne, hRctrl, hRframe, hRbd, hRloads, hRstores, hRout,
        hRmin, hRpc71⟩ :=
        ramNewtonRound hk hkw A B C t u x3 hrun3 rfl hA hB hC ht hu hmid hOne
          (by rw [hv3Lo]; omega) hb3
      have hLo1 : y1.ctrl rLo = m := by
        rw [hRLo, hv3Lo]
        omega
      obtain ⟨y, hIfin, hIpc, hIst, hIT, hIU, hIA, hIB, hIC, hIZ, hIMid,
        hIOne, hIctrl, hIframe, hIbd, hIloads, hIstores, hIout, hImin,
        hIpc71⟩ :=
        ih y1 (CoupledNewton.step A B C t u).1
          (CoupledNewton.step A B C t u).2 hRpc hRst hLo1 hRT hRU
          (hRA.trans hA) (hRB.trans hB) (hRC.trans hC)
          ((hRctrl rMid (by decide)).trans hmid)
          ((hRctrl rOne (by decide)).trans hOne) hRbd
      have hfinTot : runStepsAt ramInstrAt2 (45 * (m + 1) + 4) s = y := by
        rw [show 45 * (m + 1) + 4 = 3 + 42 + (45 * m + 4) by ring,
          runStepsAt_add ramInstrAt2 (3 + 42) (45 * m + 4) s,
          runStepsAt_add ramInstrAt2 3 42 s, hfin3, hRfin]
        exact hIfin
      have hstores : storeAddrsAt ramInstrAt2 (45 * (m + 1) + 4) s = [] := by
        rw [show 45 * (m + 1) + 4 = 3 + 42 + (45 * m + 4) by ring,
          storeAddrsAt_add ramInstrAt2 (3 + 42) (45 * m + 4) s,
          storeAddrsAt_add ramInstrAt2 3 42 s,
          runStepsAt_add ramInstrAt2 3 42 s, hfin3, hRfin, hstores3,
          hRstores, hIstores]
        rfl
      have hmin : ∀ q, q < 45 * (m + 1) + 4 →
          (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
        intro q hq
        by_cases hq3 : q < 3
        · interval_cases q
          · exact hrun
          · rw [q1]
            exact hrun
          · rw [q2]
            exact hrun
        · by_cases hq45 : q < 45
          · rw [show q = 3 + (q - 3) by omega, runStepsAt_add, hfin3]
            exact hRmin (q - 3) (by omega)
          · rw [show q = 45 + (q - 45) by omega, show (45 : ℕ) = 3 + 42 from rfl, runStepsAt_add, runStepsAt_add,
              hfin3, hRfin]
            exact hImin (q - 45) (by omega)
      have hpc71 : ∀ q, q < 45 * (m + 1) + 4 →
            (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
        intro q hq
        by_cases hq3 : q < 3
        · interval_cases q
          · show s.pc ≠ 71
            rw [hpc]; decide
          · rw [q1]; simp only [hsx1]; decide
          · rw [q2]; simp only [hsx2]; decide
        · by_cases hq45 : q < 45
          · rw [show q = 3 + (q - 3) by omega, runStepsAt_add, hfin3]
            exact hRpc71 (q - 3) (by omega)
          · rw [show q = 45 + (q - 45) by omega, show (45 : ℕ) = 3 + 42 from rfl,
              runStepsAt_add, runStepsAt_add, hfin3, hRfin]
            exact hIpc71 (q - 45) (by omega)
      refine ⟨y, hfinTot, hIpc, hIst, hIT, hIU, ?_, ?_, ?_, ?_, hIMid,
        hIOne, ?_, ?_, hIbd, ?_, hstores, ?_, hmin, hpc71⟩
      · exact hIA.trans (hRA.trans rfl)
      · exact hIB.trans (hRB.trans rfl)
      · exact hIC.trans (hRC.trans rfl)
      · exact hIZ.trans (hRZ.trans rfl)
      · intro c hc1 hc2 hc3
        rw [hIctrl c hc1 hc2 hc3, hRctrl c hc1]
        simp only [hsx3, hsx2, hsx1, Function.update_of_ne hc3,
          Function.update_of_ne hc2]
      · intro d hd1 hd2 hd3 hd4
        rw [hIframe d hd1 hd2 hd3 hd4, hRframe d hd1 hd2 hd3 hd4]
      · rw [show 45 * (m + 1) + 4 = 3 + 42 + (45 * m + 4) by ring,
          loadAddrsAt_add ramInstrAt2 (3 + 42) (45 * m + 4) s,
          loadAddrsAt_add ramInstrAt2 3 42 s,
          runStepsAt_add ramInstrAt2 3 42 s, hfin3, hRfin, hloads3, hRloads,
          hIloads]
        rfl
      · exact hIout.trans (hRout.trans rfl)
/-- Coupled Newton on the machine: from the Newton entry
(label 71) with logical width `k` in `rM`, `rMid = w - k`, and `A, B, C`
encoded in `dAcc, dCell, dX`, the program counts `clog₂ k` rounds, initializes
`t = initialBit C`, `u = 1`, and iterates the coupled round. The result
agrees with `CoupledNewton.rounds` and with `CoupledNewton.execute` at
width `k` on the same trace, in `14 + 52 * clog₂ k` steps. -/
theorem ramNewton_correct {n w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w)
    (A B C : ZMod (2 ^ k)) (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = pcNewton)
    (hkM : s.ctrl rM = k) (hOne : s.ctrl rOne = 1)
    (hmid : s.ctrl rMid = w - k)
    (hA : s.data dAcc = enc w A) (hB : s.data dCell = enc w B)
    (hC : s.data dX = enc w C) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps = 14 + 52 * Nat.clog 2 k ∧
      runStepsAt ramInstrAt2 steps s = y ∧ y.pc = pcNewtonExit ∧
      y.st = RamStatus.running ∧
      y.data dSh1 = enc w (CoupledNewton.rounds A B C (Nat.clog 2 k)
        (CoupledNewton.initialBit C, 1)).1 ∧
      y.data dOne = enc w (CoupledNewton.rounds A B C (Nat.clog 2 k)
        (CoupledNewton.initialBit C, 1)).2 ∧
      y.data dSh1 = enc w (CoupledNewton.execute k A B C).output.1 ∧
      y.data dOne = enc w (CoupledNewton.execute k A B C).output.2 ∧
      y.data dAcc = s.data dAcc ∧ y.data dCell = s.data dCell ∧
      y.data dX = s.data dX ∧ y.ctrl rM = s.ctrl rM ∧
      y.ctrl rN = s.ctrl rN ∧ y.ctrl rW = s.ctrl rW ∧
      y.ctrl rE = s.ctrl rE ∧ y.ctrl rI = s.ctrl rI ∧
      y.ctrl rRowEnd = s.ctrl rRowEnd ∧ y.ctrl rDiff = s.ctrl rDiff ∧
      y.data dZero = s.data dZero ∧
      y.ctrl rOne = 1 ∧ y.ctrl rMid = w - k ∧
      CtrlBounded y ∧ y.pc < progLen2 ∧
      loadAddrsAt ramInstrAt2 steps s = [] ∧
      storeAddrsAt ramInstrAt2 steps s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧
      (∀ q, q < steps →
        (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < steps → q ≠ 0 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  have h1lt : 1 < ctrlBound n w := one_lt_ctrlBound n w
  have h71 : pcNewton = 71 := rfl
  -- Entry segment: two steps to label 73 with `rCursor = k`, `rHi = 0`.
  set e1 : RamState n w := { s with pc := 72, ctrl := Function.update s.ctrl rCursor (s.ctrl rM) } with he1
  have hrunE1 : e1.st = RamStatus.running := hrun
  have ee1 : stepAt ramInstrAt2 s = e1 := by
    rw [he1, stepAt_movC hrun (by rw [h71] at hpc; rw [hpc]; rfl), hpc, h71]
  have hvE1Cur : e1.ctrl rCursor = k := by
    rw [he1]
    simp only [Function.update_self]
    exact hkM
  have hvE1One : e1.ctrl rOne = 1 := by
    rw [he1]
    simp [Function.update_of_ne (show rOne ≠ rCursor by decide), hOne]
  set e2 : RamState n w := { e1 with pc := 73, ctrl := Function.update e1.ctrl rHi 0 } with he2
  have ee2 : stepAt ramInstrAt2 e1 = e2 := by
    rw [he2, stepAt_constC hrunE1 (by rw [he1]; rfl) (ctrlBound_pos n w)]
  have hbE1 : CtrlBounded e1 := by
    rw [← ee1]
    exact stepAt_ctrlBounded hbd hrun
  have hbE2 : CtrlBounded e2 := by
    rw [← ee2]
    exact stepAt_ctrlBounded hbE1 hrunE1
  have hfinE : runStepsAt ramInstrAt2 2 s = e2 := by
    rw [runStepsAt_succ, ee1, runStepsAt_succ, ee2, runStepsAt_zero]
  have hloadsE : loadAddrsAt ramInstrAt2 2 s = [] := by
    apply loadAddrsAt_eq_nil
    intro t ht d ca
    interval_cases t
    · show ramInstrAt2 s.pc ≠ .loadD d ca
      rw [hpc]
      intro hh; cases hh
    · rw [show runStepsAt ramInstrAt2 1 s = e1 from ee1]
      intro hh; cases hh
  have hstoresE : storeAddrsAt ramInstrAt2 2 s = [] := by
    apply storeAddrsAt_eq_nil
    intro t ht ca ds
    interval_cases t
    · show ramInstrAt2 s.pc ≠ .storeD ca ds
      rw [hpc]
      intro hh; cases hh
    · rw [show runStepsAt ramInstrAt2 1 s = e1 from ee1]
      intro hh; cases hh
  have hvE2Hi : e2.ctrl rHi = 0 := by
    rw [he2]
    simp only [Function.update_self]
  have hvE2One : e2.ctrl rOne = 1 := by
    rw [he2, he1]
    simp [Function.update_of_ne (show rOne ≠ rHi by decide),
      Function.update_of_ne (show rOne ≠ rCursor by decide), hOne]
  have hvE2Cur : e2.ctrl rCursor = k := by
    rw [he2]
    simp [Function.update_of_ne (show rCursor ≠ rHi by decide), hvE1Cur]
  have hrunE2 : e2.st = RamStatus.running := hrun
  have hclogle : Nat.clog 2 k ≤ k :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨stepsC, y1, hstepsC, hy1fin, hy1pc, hy1st, hy1Hi, hy1Cur, hy1One,
    hy1data, hy1frame, hy1bd, hy1loads, hy1stores, hy1out, hy1min, hCpc71⟩ :=
    ramNewtonCountLoop (Nat.clog 2 k) k 0 e2 rfl hrunE2 hvE2Cur hvE2Hi
      hvE2One rfl (by omega) (by simp only [Nat.zero_add]; omega) hbE2
  have hy1Hi' : y1.ctrl rHi = Nat.clog 2 k := by
    rw [hy1Hi]
    exact Nat.zero_add _
  have hy1A : y1.data dAcc = enc w A := (hy1data dAcc).trans hA
  have hy1B : y1.data dCell = enc w B := (hy1data dCell).trans hB
  have hy1C : y1.data dX = enc w C := (hy1data dX).trans hC
  have hy1Mid : y1.ctrl rMid = w - k :=
    (hy1frame rMid (by decide) (by decide) (by decide) (by decide)).trans hmid
  have hy1One' : y1.ctrl rOne = 1 := hy1One
  -- Initialization segment: four steps to label 85.
  set i1 : RamState n w := { y1 with pc := 82, data := Function.update y1.data dTmp (BitVec.ofNat w 1) } with hi1
  have hrunI1 : i1.st = RamStatus.running := hy1st
  have ie1 : stepAt ramInstrAt2 y1 = i1 := by
    rw [hi1, stepAt_constD hy1st (by rw [hy1pc]; rfl), hy1pc]
  have hvI1X : i1.data dX = enc w C := by
    rw [hi1]
    simp only [Function.update_of_ne (show dX ≠ dTmp by decide)]
    exact hy1C
  set i2 : RamState n w := { i1 with pc := 83, data := Function.update i1.data dSh1 (i1.data dX &&& i1.data dTmp) } with hi2
  have hrunI2 : i2.st = RamStatus.running := hy1st
  have ie2 : stepAt ramInstrAt2 i1 = i2 := by
    rw [hi2, stepAt_andD hrunI1 (by rw [hi1]; rfl)]
  have hvI2T : i2.data dSh1 =
      enc w (CoupledNewton.initialBit C) := by
    rw [hi2]
    simp only [Function.update_self]
    rw [hvI1X, show i1.data dTmp = BitVec.ofNat w 1 from by
      rw [hi1]
      simp only [Function.update_self]]
    exact enc_and_one hk hkw C
  set i3 : RamState n w := { i2 with pc := 84, data := Function.update i2.data dOne (BitVec.ofNat w 1) } with hi3
  have hrunI3 : i3.st = RamStatus.running := hy1st
  have ie3 : stepAt ramInstrAt2 i2 = i3 := by
    rw [hi3, stepAt_constD hrunI2 (by rw [hi2]; rfl)]
  have hvI3U : i3.data dOne = enc w (1 : ZMod (2 ^ k)) := by
    rw [hi3]
    simp only [Function.update_self]
    exact (enc_one hk).symm
  set i4 : RamState n w := { i3 with pc := 85, ctrl := Function.update i3.ctrl rLo (i3.ctrl rHi) } with hi4
  have ie4 : stepAt ramInstrAt2 i3 = i4 := by
    rw [hi4, stepAt_movC hrunI3 (by rw [hi3]; rfl)]
  have hvI4Lo : i4.ctrl rLo = Nat.clog 2 k := by
    rw [hi4]
    simp only [Function.update_self]
    have hHi : i3.ctrl rHi = Nat.clog 2 k := by
      have h : i3.ctrl rHi = y1.ctrl rHi := rfl
      rw [h]
      exact hy1Hi'
    exact hHi
  have hvI4T : i4.data dSh1 = enc w (CoupledNewton.initialBit C) := hvI2T
  have hvI4U : i4.data dOne = enc w (1 : ZMod (2 ^ k)) := hvI3U
  have hvI4A : i4.data dAcc = enc w A := hy1A
  have hvI4B : i4.data dCell = enc w B := hy1B
  have hvI4C : i4.data dX = enc w C := hy1C
  have hvI4Mid : i4.ctrl rMid = w - k := by
    have h : i4.ctrl rMid = y1.ctrl rMid := rfl
    rw [h]
    exact hy1Mid
  have hvI4One : i4.ctrl rOne = 1 := by
    have h : i4.ctrl rOne = y1.ctrl rOne := rfl
    rw [h]
    exact hy1One'
  have hbI1 : CtrlBounded i1 := by
    rw [← ie1]
    exact stepAt_ctrlBounded hy1bd hy1st
  have hbI2 : CtrlBounded i2 := by
    rw [← ie2]
    exact stepAt_ctrlBounded hbI1 hrunI1
  have hbI3 : CtrlBounded i3 := by
    rw [← ie3]
    exact stepAt_ctrlBounded hbI2 hrunI2
  have hbI4 : CtrlBounded i4 := by
    rw [← ie4]
    exact stepAt_ctrlBounded hbI3 hrunI3
  have hfinI : runStepsAt ramInstrAt2 4 y1 = i4 := by
    rw [runStepsAt_succ, ie1, runStepsAt_succ, ie2, runStepsAt_succ, ie3,
      runStepsAt_succ, ie4, runStepsAt_zero]
  have j1 : runStepsAt ramInstrAt2 1 y1 = i1 := ie1
  have j2 : runStepsAt ramInstrAt2 2 y1 = i2 := by
    rw [runStepsAt_succ, ie1]
    exact ie2
  have j3 : runStepsAt ramInstrAt2 3 y1 = i3 := by
    rw [runStepsAt_succ, ie1, runStepsAt_succ, ie2]
    exact ie3
  have hloadsI : loadAddrsAt ramInstrAt2 4 y1 = [] := by
    apply loadAddrsAt_eq_nil
    intro t ht d ca
    interval_cases t
    · show ramInstrAt2 y1.pc ≠ .loadD d ca
      rw [hy1pc]
      intro hh; cases hh
    · rw [j1]
      intro hh; cases hh
    · rw [j2]
      intro hh; cases hh
    · rw [j3]
      intro hh; cases hh
  have hstoresI : storeAddrsAt ramInstrAt2 4 y1 = [] := by
    apply storeAddrsAt_eq_nil
    intro t ht ca ds
    interval_cases t
    · show ramInstrAt2 y1.pc ≠ .storeD ca ds
      rw [hy1pc]
      intro hh; cases hh
    · rw [j1]
      intro hh; cases hh
    · rw [j2]
      intro hh; cases hh
    · rw [j3]
      intro hh; cases hh
  obtain ⟨y, hLfin, hLpc, hLst, hLT, hLU, hLA, hLB, hLC, hLZ, hLMid, hLOne,
    hLctrl, hLframe, hLbd, hLloads, hLstores, hLout, hLmin, hLpc71⟩ :=
    ramNewtonLoop hk hkw A B C (Nat.clog 2 k) i4
      (CoupledNewton.initialBit C) 1 rfl hy1st hvI4Lo hvI4T hvI4U hvI4A
      hvI4B hvI4C hvI4Mid hvI4One hbI4
  have hfinTot : runStepsAt ramInstrAt2
      (2 + stepsC + 4 + (45 * Nat.clog 2 k + 4)) s = y := by
    rw [runStepsAt_add ramInstrAt2 (2 + stepsC + 4) (45 * Nat.clog 2 k + 4) s,
      runStepsAt_add ramInstrAt2 (2 + stepsC) 4 s,
      runStepsAt_add ramInstrAt2 2 stepsC s, hfinE, hy1fin, hfinI]
    exact hLfin
  have hstores : storeAddrsAt ramInstrAt2
      (2 + stepsC + 4 + (45 * Nat.clog 2 k + 4)) s = [] := by
    rw [storeAddrsAt_add ramInstrAt2 (2 + stepsC + 4) (45 * Nat.clog 2 k + 4) s,
      storeAddrsAt_add ramInstrAt2 (2 + stepsC) 4 s,
      storeAddrsAt_add ramInstrAt2 2 stepsC s,
      runStepsAt_add ramInstrAt2 (2 + stepsC) 4 s,
      runStepsAt_add ramInstrAt2 2 stepsC s, hfinE, hy1fin,
      hfinI, hstoresE, hy1stores, hstoresI, hLstores]
    rfl
  have hmin : ∀ q, q < 2 + stepsC + 4 + (45 * Nat.clog 2 k + 4) →
      (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
    intro q hq
    by_cases hqE : q < 2
    · interval_cases q
      · exact hrun
      · rw [show runStepsAt ramInstrAt2 1 s = e1 from ee1]
        exact hrun
    · by_cases hqC : q < 2 + stepsC
      · rw [show q = 2 + (q - 2) by omega, runStepsAt_add, hfinE]
        exact hy1min (q - 2) (by omega)
      · by_cases hqI : q < 2 + stepsC + 4
        · rw [show q = (2 + stepsC) + (q - (2 + stepsC)) by omega,
            runStepsAt_add, runStepsAt_add, hfinE, hy1fin]
          have hqr : q - (2 + stepsC) = 0 ∨ q - (2 + stepsC) = 1 ∨
              q - (2 + stepsC) = 2 ∨ q - (2 + stepsC) = 3 := by omega
          rcases hqr with hr | hr | hr | hr
          · rw [hr]
            exact hy1st
          · rw [hr, j1]
            exact hy1st
          · rw [hr, j2]
            exact hy1st
          · rw [hr, j3]
            exact hy1st
        · rw [show q = (2 + stepsC + 4) + (q - (2 + stepsC + 4)) by omega,
            runStepsAt_add, runStepsAt_add, runStepsAt_add, hfinE, hy1fin,
            hfinI]
          exact hLmin (q - (2 + stepsC + 4)) (by omega)
  have hpc71 : ∀ q, q < 2 + stepsC + 4 + (45 * Nat.clog 2 k + 4) → q ≠ 0 →
      (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
    intro q hq hq0
    by_cases hqE : q < 2
    · interval_cases q
      · exact absurd rfl hq0
      · rw [show runStepsAt ramInstrAt2 1 s = e1 from ee1]; simp only [he1]; decide
    · by_cases hqC : q < 2 + stepsC
      · rw [show q = 2 + (q - 2) by omega, runStepsAt_add, hfinE]
        exact hCpc71 (q - 2) (by omega)
      · by_cases hqI : q < 2 + stepsC + 4
        · rw [show q = (2 + stepsC) + (q - (2 + stepsC)) by omega,
            runStepsAt_add, runStepsAt_add, hfinE, hy1fin]
          have hqr : q - (2 + stepsC) = 0 ∨ q - (2 + stepsC) = 1 ∨
              q - (2 + stepsC) = 2 ∨ q - (2 + stepsC) = 3 := by omega
          rcases hqr with hr | hr | hr | hr
          · rw [hr]
            show y1.pc ≠ 71
            rw [hy1pc]; decide
          · rw [hr, j1]; simp only [hi1]; decide
          · rw [hr, j2]; simp only [hi2]; decide
          · rw [hr, j3]; simp only [hi3]; decide
        · rw [show q = (2 + stepsC + 4) + (q - (2 + stepsC + 4)) by omega,
            runStepsAt_add, runStepsAt_add, runStepsAt_add, hfinE, hy1fin, hfinI]
          exact hLpc71 (q - (2 + stepsC + 4)) (by omega)
  have hexec : (CoupledNewton.execute k A B C).output =
      CoupledNewton.rounds A B C (Nat.clog 2 k)
        (CoupledNewton.initialBit C, 1) :=
    CoupledNewton.execute_correct k A B C
  have hI4frame : ∀ c, c ≠ rLo → i4.ctrl c = y1.ctrl c := by
    intro c hc
    simp only [hi4, hi3, hi2, hi1, Function.update_of_ne hc]
  have hframeN : y.ctrl rN = s.ctrl rN := by
    rw [hLctrl rN (by decide) (by decide) (by decide),
      hI4frame rN (by decide),
      hy1frame rN (by decide) (by decide) (by decide) (by decide)]
    simp only [he2, he1, Function.update_of_ne (show rN ≠ rHi by decide),
      Function.update_of_ne (show rN ≠ rCursor by decide)]
  have hframeW : y.ctrl rW = s.ctrl rW := by
    rw [hLctrl rW (by decide) (by decide) (by decide),
      hI4frame rW (by decide),
      hy1frame rW (by decide) (by decide) (by decide) (by decide)]
    simp only [he2, he1, Function.update_of_ne (show rW ≠ rHi by decide),
      Function.update_of_ne (show rW ≠ rCursor by decide)]
  have hframeE : y.ctrl rE = s.ctrl rE := by
    rw [hLctrl rE (by decide) (by decide) (by decide),
      hI4frame rE (by decide),
      hy1frame rE (by decide) (by decide) (by decide) (by decide)]
    simp only [he2, he1, Function.update_of_ne (show rE ≠ rHi by decide),
      Function.update_of_ne (show rE ≠ rCursor by decide)]
  have hframeM : y.ctrl rM = s.ctrl rM := by
    rw [hLctrl rM (by decide) (by decide) (by decide),
      hI4frame rM (by decide),
      hy1frame rM (by decide) (by decide) (by decide) (by decide)]
    simp only [he2, he1, Function.update_of_ne (show rM ≠ rHi by decide),
      Function.update_of_ne (show rM ≠ rCursor by decide)]
  have hframeI : y.ctrl rI = s.ctrl rI := by
    rw [hLctrl rI (by decide) (by decide) (by decide),
      hI4frame rI (by decide),
      hy1frame rI (by decide) (by decide) (by decide) (by decide)]
    simp only [he2, he1, Function.update_of_ne (show rI ≠ rHi by decide),
      Function.update_of_ne (show rI ≠ rCursor by decide)]
  have hframeR : y.ctrl rRowEnd = s.ctrl rRowEnd := by
    rw [hLctrl rRowEnd (by decide) (by decide) (by decide),
      hI4frame rRowEnd (by decide),
      hy1frame rRowEnd (by decide) (by decide) (by decide) (by decide)]
    simp only [he2, he1, Function.update_of_ne (show rRowEnd ≠ rHi by decide),
      Function.update_of_ne (show rRowEnd ≠ rCursor by decide)]
  have hframeDiff : y.ctrl rDiff = s.ctrl rDiff := by
    rw [hLctrl rDiff (by decide) (by decide) (by decide),
      hI4frame rDiff (by decide),
      hy1frame rDiff (by decide) (by decide) (by decide) (by decide)]
    simp only [he2, he1, Function.update_of_ne (show rDiff ≠ rHi by decide),
      Function.update_of_ne (show rDiff ≠ rCursor by decide)]
  have hframeZ : y.data dZero = s.data dZero := by
    rw [hLframe dZero (by decide) (by decide) (by decide) (by decide)]
    have e1 : i4.data dZero = y1.data dZero := by
      simp only [hi4, hi3, hi2, hi1,
        Function.update_of_ne (show dZero ≠ dTmp by decide),
        Function.update_of_ne (show dZero ≠ dSh1 by decide),
        Function.update_of_ne (show dZero ≠ dOne by decide)]
    rw [e1, hy1data dZero]
  refine ⟨2 + stepsC + 4 + (45 * Nat.clog 2 k + 4), y, ?_, hfinTot, hLpc,
    hLst, hLT, hLU, ?_, ?_, ?_, ?_, ?_, hframeM, hframeN, hframeW, hframeE,
    hframeI, hframeR, hframeDiff, hframeZ, hLOne, hLMid, hLbd, by rw [hLpc]; decide, ?_,
    hstores, ?_, ?_, hmin, hpc71⟩
  · rw [hstepsC]
    ring
  · rw [hexec]
    exact hLT
  · rw [hexec]
    exact hLU
  · exact hLA.trans (hy1data dAcc)
  · exact hLB.trans (hy1data dCell)
  · exact hLC.trans (hy1data dX)
  · rw [loadAddrsAt_add ramInstrAt2 (2 + stepsC + 4) (45 * Nat.clog 2 k + 4) s,
      loadAddrsAt_add ramInstrAt2 (2 + stepsC) 4 s,
      loadAddrsAt_add ramInstrAt2 2 stepsC s,
      runStepsAt_add ramInstrAt2 (2 + stepsC) 4 s,
      runStepsAt_add ramInstrAt2 2 stepsC s, hfinE, hy1fin, hfinI,
      hloadsE, hy1loads, hloadsI, hLloads]
    rfl
  · exact hLout.trans hy1out
  · rw [← hfinTot]
    exact runStepsAt_input ramInstrAt2 _ _
end Dyadic.RankOne
