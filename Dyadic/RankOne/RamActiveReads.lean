module

public import Dyadic.RankOne.RamWidth
public import Dyadic.RankOne.RamAddressing
public import Dyadic.RankOne.CandidateExecution
public import Dyadic.RankOne.RamSolverContent
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-! ## Derived coefficient access

The relocated random-access load block at labels 132–148 (the content block at
54–70 shifted by 78) loads any packed coefficient into `dCell` with the same
13-step schedule, charged loads and preservation properties as the content program
(`ramRand_correct`), in particular storing nothing and preserving the output
list. Derived views (`activeFormAt` entries, doubled entries, centers, the
divided square target) are built from this block plus straight-line
arithmetic at logical width, never materializing `P`, `S` or `T`. -/

theorem ramRand2_correct {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) {i j : Fin n} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 132)
    (hi : s.ctrl rI = i.val) (hj : s.ctrl rRowEnd = j.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    (runStepsAt ramInstrAt2 13 s).pc = 148 ∧
      (runStepsAt ramInstrAt2 13 s).st = RamStatus.running ∧
      (runStepsAt ramInstrAt2 13 s).data dCell = coeffData Q s(i, j) ∧
      (runStepsAt ramInstrAt2 13 s).ctrl rAddr = triAddr n i.val j.val ∧
      loadAddrsAt ramInstrAt2 13 s = [triAddr n i.val j.val] ∧
      (runStepsAt ramInstrAt2 13 s).input = s.input ∧
      CtrlBounded (runStepsAt ramInstrAt2 13 s) ∧
      (∀ d : Fin 8, d ≠ dCell →
        (runStepsAt ramInstrAt2 13 s).data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        (runStepsAt ramInstrAt2 13 s).ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 13 s = [] ∧
      (runStepsAt ramInstrAt2 13 s).output = s.output := by
  classical
  have loadNil : ∀ (k : ℕ) (x : RamState n w),
      (∀ t, t < k → ∀ d ca, ramInstrAt2 (runStepsAt ramInstrAt2 t x).pc ≠
        .loadD d ca) →
      loadAddrsAt ramInstrAt2 k x = [] := by
    intro k
    induction k with
    | zero => intro x h; rfl
    | succ k ih =>
        intro x h
        rw [loadAddrsAt_succ]
        have htail : loadAddrsAt ramInstrAt2 k (stepAt ramInstrAt2 x) = [] := by
          apply ih
          intro t ht d ca
          have ht1 := h (t + 1) (by omega) d ca
          rwa [runStepsAt_succ] at ht1
        cases hh : ramInstrAt2 x.pc with
        | loadD d ca => exact absurd hh (h 0 (by omega) d ca)
        | _ =>
            by_cases hrunx : x.st = RamStatus.running
            · rw [ite_eq_left hrunx, htail]
              rfl
            · rw [ite_eq_right hrunx, htail]
              rfl
  -- Prefix: five steps to 140 with rLo/rHi set to min/max.
  obtain ⟨u, hpre5, hupc, hrunu, hulo, huhi, huN, huOne, huI, huRow,
    huinput, hubd, hudata, huframe, hpreloads, hprestores⟩ :
      ∃ u : RamState n w, runStepsAt ramInstrAt2 5 s = u ∧ u.pc = 140 ∧
        u.st = RamStatus.running ∧ u.ctrl rLo = min i.val j.val ∧
        u.ctrl rHi = max i.val j.val ∧ u.ctrl rN = n ∧ u.ctrl rOne = 1 ∧
        u.ctrl rI = i.val ∧ u.ctrl rRowEnd = j.val ∧
        u.input = s.input ∧ CtrlBounded u ∧
        (∀ d : Fin 8, u.data d = s.data d) ∧
        (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rCond → u.ctrl c = s.ctrl c) ∧
        loadAddrsAt ramInstrAt2 5 s = [] ∧
        storeAddrsAt ramInstrAt2 5 s = [] := by
    set s1 : RamState n w := { s with pc := 133, ctrl := Function.update s.ctrl rCond (if i.val < j.val then 1 else 0) } with hs1
    have hrun1 : s1.st = RamStatus.running := hrun
    have e1 : stepAt ramInstrAt2 s = s1 := by
      rw [hs1, stepAt_cmpLTC hrun (by rw [hpc]; rfl), hi, hj, hpc]
    have hb1 : CtrlBounded s1 := by
      rw [← e1]
      exact stepAt_ctrlBounded hbd hrun
    by_cases hlt : i.val < j.val
    · set s2 : RamState n w := { s1 with pc := 137 } with hs2
      set s3 : RamState n w := { s2 with pc := 138, ctrl := Function.update s2.ctrl rLo (s2.ctrl rI) } with hs3
      set s4 : RamState n w := { s3 with pc := 139, ctrl := Function.update s3.ctrl rHi (s3.ctrl rRowEnd) } with hs4
      set s5 : RamState n w := { s4 with pc := 140 } with hs5
      have hrun2 : s2.st = RamStatus.running := hrun
      have hrun3 : s3.st = RamStatus.running := hrun
      have hrun4 : s4.st = RamStatus.running := hrun
      have hc1 : s1.ctrl rCond = 1 := by
        rw [hs1]
        simp only [Function.update_self]
        exact ite_eq_left hlt
      have e2 : stepAt ramInstrAt2 s1 = s2 := by
        rw [hs2, stepAt_jumpIfC hrun1 (by rw [hs1]; rfl),
          ite_eq_left (show s1.ctrl rCond ≠ 0 by rw [hc1]; decide)]
      have e3 : stepAt ramInstrAt2 s2 = s3 :=
        stepAt_movC hrun2 (by rw [hs2]; rfl)
      have e4 : stepAt ramInstrAt2 s3 = s4 :=
        stepAt_movC hrun3 (by rw [hs3]; rfl)
      have e5 : stepAt ramInstrAt2 s4 = s5 :=
        stepAt_jump hrun4 (by rw [hs4]; rfl)
      have hvN1 : s1.ctrl rN = n := by
        rw [hs1]
        simp [Function.update_of_ne (show rN ≠ rCond by decide), hN]
      have hvOne1 : s1.ctrl rOne = 1 := by
        rw [hs1]
        simp [Function.update_of_ne (show rOne ≠ rCond by decide), hOne]
      have hvI1 : s1.ctrl rI = i.val := by
        rw [hs1]
        simp [Function.update_of_ne (show rI ≠ rCond by decide), hi]
      have hvRow1 : s1.ctrl rRowEnd = j.val := by
        rw [hs1]
        simp [Function.update_of_ne (show rRowEnd ≠ rCond by decide), hj]
      refine ⟨s5, ?_, rfl, hrun, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_,
        fun d => rfl, ?_, ?_, ?_⟩
      · rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_zero]
      · rw [hs5, hs4]
        simp [Function.update_self, Function.update_of_ne (show rLo ≠ rHi by decide),
          hs3, Function.update_self, hs2, hvI1, min_eq_left hlt.le]
      · rw [hs5, hs4]
        simp only [Function.update_self]
        rw [hs3]
        simp only [Function.update_of_ne (show rRowEnd ≠ rLo by decide)]
        exact hvRow1.trans (max_eq_right hlt.le).symm
      · rw [hs5, hs4, hs3]
        simp only [Function.update_of_ne (show rN ≠ rHi by decide),
          Function.update_of_ne (show rN ≠ rLo by decide)]
        exact hvN1
      · rw [hs5, hs4, hs3]
        simp only [Function.update_of_ne (show rOne ≠ rHi by decide),
          Function.update_of_ne (show rOne ≠ rLo by decide)]
        exact hvOne1
      · rw [hs5, hs4, hs3]
        simp only [Function.update_of_ne (show rI ≠ rHi by decide),
          Function.update_of_ne (show rI ≠ rLo by decide)]
        exact hvI1
      · rw [hs5, hs4, hs3]
        simp only [Function.update_of_ne (show rRowEnd ≠ rHi by decide),
          Function.update_of_ne (show rRowEnd ≠ rLo by decide)]
        exact hvRow1
      · have hb2 : CtrlBounded s2 := by
          rw [← e2]
          exact stepAt_ctrlBounded hb1 hrun1
        have hb3 : CtrlBounded s3 := by
          rw [← e3]
          exact stepAt_ctrlBounded hb2 hrun2
        have hb4 : CtrlBounded s4 := by
          rw [← e4]
          exact stepAt_ctrlBounded hb3 hrun3
        rw [← e5]
        exact stepAt_ctrlBounded hb4 hrun4
      · intro c hLo hHi hCond
        simp only [hs5, hs4, hs3, hs2, hs1, Function.update_of_ne hHi, Function.update_of_ne hLo, Function.update_of_ne hCond]
      · apply loadNil
        intro t ht d ca
        have r2 : runStepsAt ramInstrAt2 2 s = s2 := by
          rw [runStepsAt_succ, e1]
          exact e2
        have r3 : runStepsAt ramInstrAt2 3 s = s3 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
          exact e3
        have r4 : runStepsAt ramInstrAt2 4 s = s4 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
          exact e4
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .loadD d ca
          rw [hpc]
          intro hh; cases hh
        · show ramInstrAt2 (stepAt ramInstrAt2 s).pc ≠ .loadD d ca
          rw [e1]
          intro hh; cases hh
        · rw [r2]
          intro hh; cases hh
        · rw [r3]
          intro hh; cases hh
        · rw [r4]
          intro hh; cases hh
      · apply storeAddrsAt_eq_nil
        intro t ht ca ds
        have r2 : runStepsAt ramInstrAt2 2 s = s2 := by
          rw [runStepsAt_succ, e1]
          exact e2
        have r3 : runStepsAt ramInstrAt2 3 s = s3 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
          exact e3
        have r4 : runStepsAt ramInstrAt2 4 s = s4 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
          exact e4
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .storeD ca ds
          rw [hpc]
          intro hh; cases hh
        · show ramInstrAt2 (stepAt ramInstrAt2 s).pc ≠ .storeD ca ds
          rw [e1]
          intro hh; cases hh
        · rw [r2]
          intro hh; cases hh
        · rw [r3]
          intro hh; cases hh
        · rw [r4]
          intro hh; cases hh
    · set s2 : RamState n w := { s1 with pc := 134 } with hs2
      set s3 : RamState n w := { s2 with pc := 135, ctrl := Function.update s2.ctrl rLo (s2.ctrl rRowEnd) } with hs3
      set s4 : RamState n w := { s3 with pc := 136, ctrl := Function.update s3.ctrl rHi (s3.ctrl rI) } with hs4
      set s5 : RamState n w := { s4 with pc := 140 } with hs5
      have hrun2 : s2.st = RamStatus.running := hrun
      have hrun3 : s3.st = RamStatus.running := hrun
      have hrun4 : s4.st = RamStatus.running := hrun
      have hc1 : s1.ctrl rCond = 0 := by
        rw [hs1]
        simp only [Function.update_self]
        exact ite_eq_right hlt
      have e2 : stepAt ramInstrAt2 s1 = s2 := by
        rw [hs2, stepAt_jumpIfC hrun1 (by rw [hs1]; rfl),
          ite_eq_right (show ¬ s1.ctrl rCond ≠ 0 by rw [hc1]; decide)]
      have e3 : stepAt ramInstrAt2 s2 = s3 :=
        stepAt_movC hrun2 (by rw [hs2]; rfl)
      have e4 : stepAt ramInstrAt2 s3 = s4 :=
        stepAt_movC hrun3 (by rw [hs3]; rfl)
      have e5 : stepAt ramInstrAt2 s4 = s5 :=
        stepAt_jump hrun4 (by rw [hs4]; rfl)
      have hvN1 : s1.ctrl rN = n := by
        rw [hs1]
        simp [Function.update_of_ne (show rN ≠ rCond by decide), hN]
      have hvOne1 : s1.ctrl rOne = 1 := by
        rw [hs1]
        simp [Function.update_of_ne (show rOne ≠ rCond by decide), hOne]
      have hvI1 : s1.ctrl rI = i.val := by
        rw [hs1]
        simp [Function.update_of_ne (show rI ≠ rCond by decide), hi]
      have hvRow1 : s1.ctrl rRowEnd = j.val := by
        rw [hs1]
        simp [Function.update_of_ne (show rRowEnd ≠ rCond by decide), hj]
      refine ⟨s5, ?_, rfl, hrun, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_,
        fun d => rfl, ?_, ?_, ?_⟩
      · rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_zero]
      · rw [hs5, hs4]
        simp [Function.update_self, Function.update_of_ne (show rLo ≠ rHi by decide),
          hs3, Function.update_self, hs2, hvRow1,
          min_eq_right (le_of_not_gt hlt)]
      · rw [hs5, hs4]
        simp only [Function.update_self]
        rw [hs3]
        simp only [Function.update_of_ne (show rI ≠ rLo by decide)]
        exact hvI1.trans (max_eq_left (le_of_not_gt hlt)).symm
      · rw [hs5, hs4, hs3]
        simp only [Function.update_of_ne (show rN ≠ rHi by decide),
          Function.update_of_ne (show rN ≠ rLo by decide)]
        exact hvN1
      · rw [hs5, hs4, hs3]
        simp only [Function.update_of_ne (show rOne ≠ rHi by decide),
          Function.update_of_ne (show rOne ≠ rLo by decide)]
        exact hvOne1
      · rw [hs5, hs4, hs3]
        simp only [Function.update_of_ne (show rI ≠ rHi by decide),
          Function.update_of_ne (show rI ≠ rLo by decide)]
        exact hvI1
      · rw [hs5, hs4, hs3]
        simp only [Function.update_of_ne (show rRowEnd ≠ rHi by decide),
          Function.update_of_ne (show rRowEnd ≠ rLo by decide)]
        exact hvRow1
      · have hb2 : CtrlBounded s2 := by
          rw [← e2]
          exact stepAt_ctrlBounded hb1 hrun1
        have hb3 : CtrlBounded s3 := by
          rw [← e3]
          exact stepAt_ctrlBounded hb2 hrun2
        have hb4 : CtrlBounded s4 := by
          rw [← e4]
          exact stepAt_ctrlBounded hb3 hrun3
        rw [← e5]
        exact stepAt_ctrlBounded hb4 hrun4
      · intro c hLo hHi hCond
        simp only [hs5, hs4, hs3, hs2, hs1, Function.update_of_ne hHi, Function.update_of_ne hLo, Function.update_of_ne hCond]
      · apply loadNil
        intro t ht d ca
        have r2 : runStepsAt ramInstrAt2 2 s = s2 := by
          rw [runStepsAt_succ, e1]
          exact e2
        have r3 : runStepsAt ramInstrAt2 3 s = s3 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
          exact e3
        have r4 : runStepsAt ramInstrAt2 4 s = s4 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
          exact e4
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .loadD d ca
          rw [hpc]
          intro hh; cases hh
        · show ramInstrAt2 (stepAt ramInstrAt2 s).pc ≠ .loadD d ca
          rw [e1]
          intro hh; cases hh
        · rw [r2]
          intro hh; cases hh
        · rw [r3]
          intro hh; cases hh
        · rw [r4]
          intro hh; cases hh
      · apply storeAddrsAt_eq_nil
        intro t ht ca ds
        have r2 : runStepsAt ramInstrAt2 2 s = s2 := by
          rw [runStepsAt_succ, e1]
          exact e2
        have r3 : runStepsAt ramInstrAt2 3 s = s3 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
          exact e3
        have r4 : runStepsAt ramInstrAt2 4 s = s4 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
          exact e4
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .storeD ca ds
          rw [hpc]
          intro hh; cases hh
        · show ramInstrAt2 (stepAt ramInstrAt2 s).pc ≠ .storeD ca ds
          rw [e1]
          intro hh; cases hh
        · rw [r2]
          intro hh; cases hh
        · rw [r3]
          intro hh; cases hh
        · rw [r4]
          intro hh; cases hh
  -- Continuation: eight steps from 140 to 148.
  have hlo_n : min i.val j.val ≤ n := by
    have := i.isLt
    omega
  have hhi_n : max i.val j.val < n := by
    have h1 := i.isLt
    have h2 := j.isLt
    omega
  have hminmax : min i.val j.val ≤ max i.val j.val := by omega
  set u1 : RamState n w := { u with pc := 141, ctrl := Function.update u.ctrl rDiff (u.ctrl rHi - u.ctrl rLo) } with hu1
  set u2 : RamState n w := { u1 with pc := 142, ctrl := Function.update u1.ctrl rTmp (u1.ctrl rN + u1.ctrl rN) } with hu2
  set u3 : RamState n w := { u2 with pc := 143, ctrl := Function.update u2.ctrl rTmp (u2.ctrl rTmp + u2.ctrl rOne) } with hu3
  set u4 : RamState n w := { u3 with pc := 144, ctrl := Function.update u3.ctrl rTmp2 (u3.ctrl rTmp - u3.ctrl rLo) } with hu4
  set u5 : RamState n w := { u4 with pc := 145, ctrl := Function.update u4.ctrl rMid (u4.ctrl rLo * u4.ctrl rTmp2) } with hu5
  set u6 : RamState n w := { u5 with pc := 146, ctrl := Function.update u5.ctrl rMid (u5.ctrl rMid >>> u5.ctrl rOne) } with hu6
  set u7 : RamState n w := { u6 with pc := 147, ctrl := Function.update u6.ctrl rAddr (u6.ctrl rMid + u6.ctrl rDiff) } with hu7
  have hrun1 : u1.st = RamStatus.running := hrunu
  have hrun2 : u2.st = RamStatus.running := hrunu
  have hrun3 : u3.st = RamStatus.running := hrunu
  have hrun4 : u4.st = RamStatus.running := hrunu
  have hrun5 : u5.st = RamStatus.running := hrunu
  have hrun6 : u6.st = RamStatus.running := hrunu
  have hrun7 : u7.st = RamStatus.running := hrunu
  have f1 : stepAt ramInstrAt2 u = u1 := by
    rw [hu1, stepAt_subC hrunu (by rw [hupc]; rfl) (by rw [hulo, huhi]; omega), hupc]
  have hv1N : u1.ctrl rN = n := by
    rw [hu1]
    simp [Function.update_of_ne (show rN ≠ rDiff by decide), huN]
  have hv1Diff : u1.ctrl rDiff = max i.val j.val - min i.val j.val := by
    rw [hu1]
    simp [Function.update_self, hulo, huhi]
  have f2 : stepAt ramInstrAt2 u1 = u2 := by
    rw [hu2, stepAt_addC hrun1 (by rw [hu1]; rfl) (by
      rw [hv1N]
      exact lt_ctrlBound_of_le_two_mul (by omega))]
  have hv2Tmp : u2.ctrl rTmp = n + n := by
    rw [hu2]
    simp [Function.update_self, hv1N]
  have hv2N : u2.ctrl rN = n := by
    rw [hu2]
    simp [Function.update_of_ne (show rN ≠ rTmp by decide), hv1N]
  have hv2One : u2.ctrl rOne = 1 := by
    rw [hu2]
    simp [Function.update_of_ne (show rOne ≠ rTmp by decide), Function.update_of_ne (show rOne ≠ rDiff by decide), huOne, hu1]
  have f3 : stepAt ramInstrAt2 u2 = u3 := by
    rw [hu3, stepAt_addC hrun2 (by rw [hu2]; rfl) (by
      rw [hv2Tmp, hv2One]
      exact lt_ctrlBound_of_le_two_mul (by omega))]
  have hv3Tmp : u3.ctrl rTmp = n + n + 1 := by
    rw [hu3]
    simp [Function.update_self, hv2Tmp, hv2One]
  have hv3Lo : u3.ctrl rLo = min i.val j.val := by
    rw [hu3, hu2, hu1]
    simp [Function.update_of_ne (show rLo ≠ rTmp by decide), Function.update_of_ne (show rLo ≠ rDiff by decide), hulo]
  have f4 : stepAt ramInstrAt2 u3 = u4 := by
    rw [hu4, stepAt_subC hrun3 (by rw [hu3]; rfl) (by
      rw [hv3Tmp, hv3Lo]
      omega)]
  have hv4Tmp2 : u4.ctrl rTmp2 = n + n + 1 - min i.val j.val := by
    rw [hu4]
    simp [Function.update_self, hv3Tmp, hv3Lo]
  have hv4Lo : u4.ctrl rLo = min i.val j.val := by
    rw [hu4]
    simp [Function.update_of_ne (show rLo ≠ rTmp2 by decide), hv3Lo]
  have f5 : stepAt ramInstrAt2 u4 = u5 := by
    rw [hu5, stepAt_mulC hrun4 (by rw [hu4]; rfl) (by
      rw [hv4Lo, hv4Tmp2]
      exact mul_lt_ctrlBound_aux hn hlo_n (by omega))]
  have hv5Mid : u5.ctrl rMid =
      min i.val j.val * (n + n + 1 - min i.val j.val) := by
    rw [hu5]
    simp [Function.update_self, hv4Lo, hv4Tmp2]
  have hv5One : u5.ctrl rOne = 1 := by
    rw [hu5, hu4, hu3, hu2, hu1]
    simp [Function.update_of_ne (show rOne ≠ rMid by decide), Function.update_of_ne (show rOne ≠ rTmp2 by decide), Function.update_of_ne (show rOne ≠ rTmp by decide), Function.update_of_ne (show rOne ≠ rDiff by decide), huOne]
  have f6 : stepAt ramInstrAt2 u5 = u6 := by
    rw [hu6, stepAt_shrC hrun5 (by rw [hu5]; rfl)]
  have hv6Mid : u6.ctrl rMid = baseAddr n (min i.val j.val) := by
    rw [hu6]
    simp only [Function.update_self, hv5Mid, hv5One]
    rw [Nat.shiftRight_eq_div_pow]
    have hbd2 := baseAddr_eq_div (n := n) (i := min i.val j.val) hlo_n
    have heq : n + n + 1 - min i.val j.val =
        2 * n - min i.val j.val + 1 := by omega
    rw [heq]
    omega
  have hv6Diff : u6.ctrl rDiff = max i.val j.val - min i.val j.val := by
    rw [hu6, hu5, hu4, hu3, hu2]
    simp [Function.update_of_ne (show rDiff ≠ rMid by decide), Function.update_of_ne (show rDiff ≠ rTmp2 by decide), Function.update_of_ne (show rDiff ≠ rTmp by decide), hv1Diff]
  have f7 : stepAt ramInstrAt2 u6 = u7 := by
    rw [hu7, stepAt_addC hrun6 (by rw [hu6]; rfl) (by
      rw [hv6Mid, hv6Diff]
      have hlt : triAddrOfLe n (min i.val j.val) (max i.val j.val) < triangular n :=
        triAddrOfLe_lt hminmax hhi_n
      have hle2 : triangular n ≤ (n + w + 2) ^ 2 :=
        le_trans (triangular_le_sq n)
          (by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))
      exact lt_of_le_of_lt (le_of_lt hlt) (lt_ctrlBound_of_le_sq hle2))]
  have hv7Addr : u7.ctrl rAddr = triAddr n i.val j.val := by
    rw [hu7]
    simp [Function.update_self, hv6Mid, hv6Diff, triAddr]
  have haddr_lt : u7.ctrl rAddr < u7.input.length := by
    rw [hv7Addr, show u7.input = u.input from rfl, huinput, hinput,
      packedInput_length]
    exact triAddrOfLe_lt hminmax hhi_n
  set u8 : RamState n w := { u7 with pc := 148, data := Function.update u7.data dCell (coeffData Q s(i, j)) } with hu8
  have hrun8 : u8.st = RamStatus.running := hrunu
  have f8 : stepAt ramInstrAt2 u7 = u8 := by
    have hval : u7.input[u7.ctrl rAddr]'haddr_lt = coeffData Q s(i, j) := by
      have hget : u7.input[u7.ctrl rAddr]? =
          some (coeffData Q s(i, j)) := by
        rw [show u7.input = packedInput Q from by
          rw [show u7.input = u.input from rfl, huinput, hinput], hv7Addr,
          show triAddr n i.val j.val =
            triAddrOfLe n (min i.val j.val) (max i.val j.val) from rfl,
          List.getElem?_eq_getElem (by
            rw [packedInput_length]
            exact triAddrOfLe_lt hminmax hhi_n),
          packedInput_get Q hminmax hhi_n]
        by_cases hle : i.val ≤ j.val
        · simp only [min_eq_left hle, max_eq_right hle]
        · have hle' : j.val ≤ i.val := by omega
          simp only [min_eq_right hle', max_eq_left hle']
          exact congrArg some (congrArg (coeffData Q) (Sym2.eq.mpr
            (Sym2.rel_iff.mpr (Or.inr ⟨rfl, rfl⟩))))
      exact Option.some.inj (by
        rw [← List.getElem?_eq_getElem haddr_lt, hget])
    rw [hu8, stepAt_loadD hrun7 (by rw [hu7]; rfl) haddr_lt, hval]
  have hfin : runStepsAt ramInstrAt2 8 u = u8 := by
    rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3,
      runStepsAt_succ, f4, runStepsAt_succ, f5, runStepsAt_succ, f6,
      runStepsAt_succ, f7, runStepsAt_succ, f8, runStepsAt_zero]
  have h13 : runStepsAt ramInstrAt2 13 s = u8 := by
    have hadd := runStepsAt_add ramInstrAt2 5 8 s
    rw [hpre5, hfin] at hadd
    exact hadd
  have hcontloads : loadAddrsAt ramInstrAt2 8 u =
      [triAddr n i.val j.val] := by
    have hnil7 : loadAddrsAt ramInstrAt2 7 u = [] := by
      apply loadNil
      intro t ht d ca
      have r1 : runStepsAt ramInstrAt2 1 u = u1 := f1
      have r2 : runStepsAt ramInstrAt2 2 u = u2 := by
        rw [runStepsAt_succ, f1]
        exact f2
      have r3 : runStepsAt ramInstrAt2 3 u = u3 := by
        rw [runStepsAt_succ, f1, runStepsAt_succ, f2]
        exact f3
      have r4 : runStepsAt ramInstrAt2 4 u = u4 := by
        rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3]
        exact f4
      have r5 : runStepsAt ramInstrAt2 5 u = u5 := by
        rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3,
          runStepsAt_succ, f4]
        exact f5
      have r6 : runStepsAt ramInstrAt2 6 u = u6 := by
        rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3,
          runStepsAt_succ, f4, runStepsAt_succ, f5]
        exact f6
      interval_cases t
      · show ramInstrAt2 u.pc ≠ .loadD d ca
        rw [hupc]
        intro hh; cases hh
      · rw [r1]
        intro hh; cases hh
      · rw [r2]
        intro hh; cases hh
      · rw [r3]
        intro hh; cases hh
      · rw [r4]
        intro hh; cases hh
      · rw [r5]
        intro hh; cases hh
      · rw [r6]
        intro hh; cases hh
    have h7 : runStepsAt ramInstrAt2 7 u = u7 := by
      rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3,
        runStepsAt_succ, f4, runStepsAt_succ, f5, runStepsAt_succ, f6,
        runStepsAt_succ, f7, runStepsAt_zero]
    have h1load : loadAddrsAt ramInstrAt2 1 u7 = [triAddr n i.val j.val] := by
      have hf7 : ramInstrAt2 u7.pc = .loadD dCell rAddr := rfl
      rw [loadAddrsAt_succ, ite_eq_left hrun7]
      simp only [hf7]
      simp [loadAddrsAt, hv7Addr]
    rw [show (8 : ℕ) = 7 + 1 from rfl, loadAddrsAt_add, hnil7, h7, h1load]
    rfl
  have hcontstores : storeAddrsAt ramInstrAt2 8 u = [] := by
    apply storeAddrsAt_eq_nil
    intro t ht ca ds
    have r1 : runStepsAt ramInstrAt2 1 u = u1 := f1
    have r2 : runStepsAt ramInstrAt2 2 u = u2 := by
      rw [runStepsAt_succ, f1]
      exact f2
    have r3 : runStepsAt ramInstrAt2 3 u = u3 := by
      rw [runStepsAt_succ, f1, runStepsAt_succ, f2]
      exact f3
    have r4 : runStepsAt ramInstrAt2 4 u = u4 := by
      rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3]
      exact f4
    have r5 : runStepsAt ramInstrAt2 5 u = u5 := by
      rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3,
        runStepsAt_succ, f4]
      exact f5
    have r6 : runStepsAt ramInstrAt2 6 u = u6 := by
      rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3,
        runStepsAt_succ, f4, runStepsAt_succ, f5]
      exact f6
    have r7 : runStepsAt ramInstrAt2 7 u = u7 := by
      rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3,
        runStepsAt_succ, f4, runStepsAt_succ, f5, runStepsAt_succ, f6]
      exact f7
    interval_cases t
    · show ramInstrAt2 u.pc ≠ .storeD ca ds
      rw [hupc]
      intro hh; cases hh
    · rw [r1]
      intro hh; cases hh
    · rw [r2]
      intro hh; cases hh
    · rw [r3]
      intro hh; cases hh
    · rw [r4]
      intro hh; cases hh
    · rw [r5]
      intro hh; cases hh
    · rw [r6]
      intro hh; cases hh
    · rw [r7]
      intro hh; cases hh
  have hstores13 : storeAddrsAt ramInstrAt2 13 s = [] := by
    rw [show (13 : ℕ) = 5 + 8 from rfl, storeAddrsAt_add, hpre5, hprestores,
      hcontstores]
    rfl
  have houtput13 : (runStepsAt ramInstrAt2 13 s).output = s.output :=
    runStepsAt_output_of_storeAddrsAt_eq_nil 13 s hstores13
  have hfinbd : CtrlBounded u8 := by
    have hb1 : CtrlBounded u1 := by
      rw [← f1]
      exact stepAt_ctrlBounded hubd hrunu
    have hb2 : CtrlBounded u2 := by
      rw [← f2]
      exact stepAt_ctrlBounded hb1 hrun1
    have hb3 : CtrlBounded u3 := by
      rw [← f3]
      exact stepAt_ctrlBounded hb2 hrun2
    have hb4 : CtrlBounded u4 := by
      rw [← f4]
      exact stepAt_ctrlBounded hb3 hrun3
    have hb5 : CtrlBounded u5 := by
      rw [← f5]
      exact stepAt_ctrlBounded hb4 hrun4
    have hb6 : CtrlBounded u6 := by
      rw [← f6]
      exact stepAt_ctrlBounded hb5 hrun5
    have hb7 : CtrlBounded u7 := by
      rw [← f7]
      exact stepAt_ctrlBounded hb6 hrun6
    rw [← f8]
    exact stepAt_ctrlBounded hb7 hrun7
  refine ⟨by rw [h13], by rw [h13]; exact hrunu, by
    rw [h13, hu8]
    simp [Function.update_self], by
    rw [h13]
    exact hv7Addr, by
    rw [show (13 : ℕ) = 5 + 8 from rfl, loadAddrsAt_add, hpre5, hpreloads,
      hcontloads]
    rfl, by rw [h13]; exact huinput, by rw [h13]; exact hfinbd, ?_, ?_,
    hstores13, houtput13⟩
  · intro d hd
    rw [h13, hu8]
    simp [hu7, hu6, hu5, hu4, hu3, hu2, hu1, Function.update_of_ne hd, hudata d]
  · intro c hLo hHi hDiff hTmp hTmp2 hMid hAddr hCond
    rw [h13]
    simp only [hu8, hu7, hu6, hu5, hu4, hu3, hu2, hu1, Function.update_of_ne hDiff, Function.update_of_ne hTmp, Function.update_of_ne hTmp2, Function.update_of_ne hMid, Function.update_of_ne hAddr]
    exact huframe c hLo hHi hCond


theorem enc_activeFormAt {n w e : ℕ} (he : e ≤ w) (Q : FormalQuadraticForm n w)
    (p : CoefficientIndex n) :
    (coeffData Q p) >>> e = enc w (activeFormAt Q e he p) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, coeffData_toNat,
    enc_toNat (by omega : w - e ≤ w)]
  show (Q p).val / 2 ^ e = (exactDivPowTwo he (Q p)).val
  unfold exactDivPowTwo
  rw [ZMod.val_natCast]
  symm
  apply Nat.mod_eq_of_lt
  have hlt : (Q p).val < 2 ^ w := ZMod.val_lt _
  have hpow : (2 : ℕ) ^ w = 2 ^ e * 2 ^ (w - e) := by
    rw [← pow_add]
    congr 1
    omega
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e), Nat.mul_comm, ← hpow]
  exact hlt

theorem runStepsAt_ctrlBounded {n w : ℕ} {prog : ℕ → Instr} {k : ℕ} {x : RamState n w}
    (bd : CtrlBounded x) : CtrlBounded (runStepsAt prog k x) := by
  induction k with
  | zero => exact bd
  | succ k ih =>
    rw [runStepsAt_succ']
    by_cases h : (runStepsAt prog k x).st = .running
    · exact stepAt_ctrlBounded ih h
    · rwa [stepAt_of_not_running h]

/-- PC predicate along a finite trace, indexed by the number of remaining
steps after the current instruction. Unfolds alongside runStepsAt. -/
def ReadPrefix {n w : ℕ} (prog : ℕ → Instr) (P : ℕ → ℕ → Prop) :
    ℕ → RamState n w → Prop
  | 0, _ => True
  | k+1, x => P k x.pc ∧ ReadPrefix prog P k (stepAt prog x)

theorem ReadPrefix.atStep {n w k : ℕ} {prog : ℕ → Instr} {P : ℕ → ℕ → Prop}
    {x : RamState n w} (a : ReadPrefix prog P k x) (q : ℕ) (lt : q < k) :
    P (k-1-q) (runStepsAt prog q x).pc := by
  induction k generalizing q x with
  | zero => omega
  | succ k ih =>
    rw [ReadPrefix] at a
    cases q with
    | zero => simpa [runStepsAt] using a.1
    | succ q =>
      rw [show k+1-1-(q+1) = k-1-q by omega,runStepsAt_succ]
      exact ih a.2 q (by omega)

theorem runningBeforeReadExit {n w k : ℕ} {prog : ℕ → Instr} {x : RamState n w}
    (h : (runStepsAt prog k x).st = .running) (q : ℕ) (lt : q < k) :
    (runStepsAt prog q x).st = .running := by
  by_contra ne
  rw [show k = q + (k-q) by omega,runStepsAt_add,runStepsAt_of_not_running ne] at h
  exact ne h

/- A site certificate describes 17 consecutive fetches. The two paths
   through the ordering test rejoin before the address calculation. -/
private structure LoadSiteD (prg : ℕ → Instr) (p : ℕ) : Prop where
  f0 : prg p = .cmpLTC rCond rI rRowEnd
  f1 : prg (p+1) = .jumpIfC rCond (p+5)
  f2 : prg (p+2) = .movC rLo rRowEnd
  f3 : prg (p+3) = .movC rHi rI
  f4 : prg (p+4) = .jump (p+8)
  f5 : prg (p+5) = .movC rLo rI
  f6 : prg (p+6) = .movC rHi rRowEnd
  f7 : prg (p+7) = .jump (p+8)
  f8 : prg (p+8) = .subC rDiff rHi rLo
  f9 : prg (p+9) = .addC rTmp rN rN
  f10 : prg (p+10) = .addC rTmp rTmp rOne
  f11 : prg (p+11) = .subC rTmp2 rTmp rLo
  f12 : prg (p+12) = .mulC rMid rLo rTmp2
  f13 : prg (p+13) = .shrC rMid rMid rOne
  f14 : prg (p+14) = .addC rAddr rMid rDiff
  f15 : prg (p+15) = .loadD dCell rAddr
  f16 : prg (p+16) = .shrD dCell dCell rE


private theorem orderedD {prg : ℕ → Instr} {base : ℕ} (site : LoadSiteD prg base) {n w e : ℕ} (hn : 1 ≤ n) (_hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = (base + 8))
    (hlo : z.ctrl rLo = a.val) (hhi : z.ctrl rHi = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt prg 9 z = y ∧ y.pc = (base + 17) ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt prg 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt prg 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt prg q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt prg q z).pc = (base + 8) + q) := by
  have b1 : n + n < ctrlBound n w := lt_ctrlBound_of_le_two_mul (by omega)
  have b2 : n + n + 1 < ctrlBound n w := lt_ctrlBound_of_le_two_mul (by omega)
  have b3 : a.val ≤ n+n+1 := by omega
  have b4 : a.val * (n+n+1-a.val) < ctrlBound n w :=
    mul_lt_ctrlBound_aux hn a.isLt.le (by omega)
  have addr : (a.val * (n+n+1-a.val)) >>> 1 = baseAddr n a.val := by
    rw [baseAddr_eq_div a.isLt.le,Nat.shiftRight_eq_div_pow,two_mul]
    rw [show n+n+1-a.val = n+n-a.val+1 by omega]
  have lt := triAddrOfLe_lt hle b.isLt
  have b6 : baseAddr n a.val + (b.val-a.val) < ctrlBound n w :=
    lt_ctrlBound_of_le_sq (le_trans lt.le (le_trans (triangular_le_sq n)
      (by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))))
  have b7 : triAddrOfLe n a.val b.val < z.input.length := by rw [hinput,packedInput_length]; exact lt
  have val : z.input[triAddrOfLe n a.val b.val]'b7 = coeffData Q s(a,b) := by
    simpa only [hinput] using packedInput_get Q hle b.isLt
  have add : baseAddr n a.val + (b.val-a.val) = triAddrOfLe n a.val b.val := rfl
  change triAddrOfLe n a.val b.val < ctrlBound n w at b6
  have h : let y := runStepsAt prg 9 z
           y.pc = base + 17 ∧ y.st = .running ∧
           y.data dCell = enc w (activeFormAt Q e he.le s(a,b)) ∧
           y.ctrl rAddr = triAddr n a.val b.val ∧
           loadAddrsAt prg 9 z = [triAddr n a.val b.val] ∧
           (∀ d, d ≠ dCell → y.data d = z.data d) ∧
           (∀ c, c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
             c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
           storeAddrsAt prg 9 z = [] ∧ y.output = z.output ∧
           ReadPrefix prg (fun k pc => pc = base + 8 + (8-k)) 9 z := by
    simp only [Nat.add_assoc] at b2 b3 b4 addr
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,dite_true,stepAt,ramNextPc,
      hpc,hrun,site.f8,site.f9,site.f10,site.f11,site.f12,site.f13,site.f14,site.f15,site.f16,
      Function.update_apply,Nat.add_assoc,Nat.reduceAdd,Nat.reduceSub,↓reduceIte,
      hN,hOne,hE,hlo,hhi,hle,b1,b2,b3,b4,addr,add,b6,b7,val,he,
      enc_activeFormAt he.le,(triAddr_eq_of_le hle).1,List.nil_append,List.append_nil,
      true_and,and_true]
    exact ⟨fun d hd => by simp [hd],fun c hf ht hu hm ha _ => by simp [hf,ht,hu,hm,ha]⟩
  obtain ⟨pc,st,v,a',l,fd,fc,s',out,trace⟩ := h
  refine ⟨_,rfl,pc,st,v,a',l,fd,fc,s',runStepsAt_input _ _ _,out,runStepsAt_ctrlBounded hbd,
    runningBeforeReadExit st,?_⟩
  intro q hq
  simpa only [show 8-(9-1-q) = q by omega] using trace.atStep q hq

private theorem sharedAccess {prg : ℕ → Instr} {base : ℕ} (site : LoadSiteD prg base) (lo : 71 < base) {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = base)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt prg 14 s = y ∧ y.pc = (base + 17) ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt prg 14 s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        y.ctrl c = s.ctrl c) ∧
      storeAddrsAt prg 14 s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧ CtrlBounded y ∧
      (∀ q, q < 14 → (runStepsAt prg q s).st = RamStatus.running) ∧
      (∀ q, q < 14 → (runStepsAt prg q s).pc ≠ 71) := by
  let i := min a b
  let j := max a b
  have hle : i.val ≤ j.val := le_trans (min_le_left a b) (le_max_left a b)
  have sym : s(i,j) = s(a,b) ∧ triAddr n a.val b.val = triAddrOfLe n i.val j.val := by
    rcases le_total a b with h | h
    · rw [show i = a from min_eq_left h,show j = b from max_eq_right h]
      exact ⟨rfl,(triAddr_eq_of_le h).1⟩
    · rw [show i = b from min_eq_right h,show j = a from max_eq_left h]
      exact ⟨Sym2.eq_swap,(triAddr_eq_of_le h).2⟩
  let k := 5
  have sort : let z := runStepsAt prg k s
              z.pc = base + 8 ∧ z.st = .running ∧ z.input = s.input ∧ z.output = s.output ∧
              z.data = s.data ∧ z.ctrl rLo = i.val ∧ z.ctrl rHi = j.val ∧
              (∀ c, c ≠ rCond → c ≠ rLo → c ≠ rHi → z.ctrl c = s.ctrl c) ∧
              loadAddrsAt prg k s = [] ∧ storeAddrsAt prg k s = [] ∧
              ReadPrefix prg (fun _ pc => base ≤ pc ∧ pc < base+17) k s := by
    by_cases h : a.val < b.val
    · have h1 : i = a := min_eq_left (le_of_lt (show a < b from h))
      have h2 : j = b := max_eq_right (le_of_lt (show a < b from h))
      simp +decide only [k,runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
        hpc,hrun,site.f0,site.f1,site.f5,site.f6,site.f7,
        Function.update_apply,ha,hb,h,h1,h2,Nat.add_assoc,Nat.reduceAdd,↓reduceIte,
        List.nil_append,true_and,and_true,Nat.le_add_right,Nat.add_lt_add_iff_left]
      exact ⟨fun c hc hu hv => by simp [hc,hu,hv], le_rfl, by omega⟩
    · have h1 : i = b := min_eq_right (le_of_not_gt (show ¬ a < b from h))
      have h2 : j = a := max_eq_left (le_of_not_gt (show ¬ a < b from h))
      simp +decide only [k,runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
        hpc,hrun,site.f0,site.f1,site.f2,site.f3,site.f4,
        Function.update_apply,ha,hb,h,h1,h2,Nat.add_assoc,Nat.reduceAdd,↓reduceIte,
        List.nil_append,true_and,and_true,Nat.le_add_right,Nat.add_lt_add_iff_left]
      exact ⟨fun c hc hu hv => by simp [hc,hu,hv], le_rfl, by omega⟩
  obtain ⟨pc,st,inp,out,data,hlo,hhi,frame,ls,ss,pre⟩ := sort
  let z := runStepsAt prg k s
  have nz : z.ctrl rN = n := (frame rN (by decide) (by decide) (by decide)).trans hN
  have oz : z.ctrl rOne = 1 := (frame rOne (by decide) (by decide) (by decide)).trans hOne
  have ez : z.ctrl rE = e := (frame rE (by decide) (by decide) (by decide)).trans hE
  obtain ⟨y,run,p,r,v,addr,l,fd,fc,s',_,out',_,_,post⟩ :=
    orderedD site hn hw he Q z st pc hlo hhi hle nz oz ez (inp.trans hinput)
      (runStepsAt_ctrlBounded hbd)
  have eq : runStepsAt prg 14 s = y := (runStepsAt_add prg k 9 s).trans run
  rw [sym.1] at v
  have aa := (triAddr_eq_of_le hle).1.trans sym.2.symm
  refine ⟨_,eq,p,r,v,addr.trans aa,?_,?_,?_,?_,out'.trans out,
    eq ▸ runStepsAt_input prg 14 s,?_,runningBeforeReadExit (by rw [eq]; exact r),?_⟩
  · rw [show 14 = k+9 by rfl,loadAddrsAt_add,ls,List.nil_append,l,aa]
  · intro d hd; exact (fd d hd).trans (congrFun data d)
  · intro c h1 h2 h3 h4 h5 h6 h7 h8
    exact (fc c h3 h4 h5 h6 h7 h8).trans (frame c h8 h1 h2)
  · rw [show 14 = k+9 by rfl,storeAddrsAt_add,ss,List.nil_append]; exact s'
  · rw [← eq]; exact runStepsAt_ctrlBounded hbd
  · intro q hq
    by_cases h : q < k
    · exact (lo.trans_le (pre.atStep q h).1).ne'
    rw [show q = k+(q-k) by omega,runStepsAt_add,post (q-k) (by omega)]
    omega

/-- Active coefficient access (14 steps): the relocated random-access load
followed by the active shift right by `e` at label 148. -/
theorem ramActiveAccess_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i j : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 132)
    (hi : s.ctrl rI = i.val) (hj : s.ctrl rRowEnd = j.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 14 s = y ∧ y.pc = 149 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, j)) ∧
      y.ctrl rAddr = triAddr n i.val j.val ∧
      loadAddrsAt ramInstrAt2 14 s = [triAddr n i.val j.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 14 s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧ CtrlBounded y ∧
      ∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
  obtain ⟨y,r,p,st,v,addr,loads,fd,fc,stores,out,inp,bd,h,_⟩ :=
    sharedAccess (prg := ramInstrAt2) (base := 132) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by decide)
      hn hw he Q s hrun hpc hi hj hN hOne hE hinput hbd
  exact ⟨y,r,p,st,v,addr,loads,fd,fc,stores,out,inp,bd,h⟩

/-- Shifting jump targets by `off`; all other instructions unchanged. -/
def shiftInstr (off : ℕ) : Instr → Instr
  | .jump t => .jump (t + off)
  | .jumpIfC c t => .jumpIfC c (t + off)
  | i => i

/-- Two states related by a program-counter shift. -/
structure ShiftRel (off : ℕ) {n w : ℕ} (s s' : RamState n w) : Prop where
  pc : s'.pc = s.pc + off
  st : s'.st = s.st
  data : s'.data = s.data
  ctrl : s'.ctrl = s.ctrl
  input : s'.input = s.input
  output : s'.output = s.output

theorem ramState_ext {n w : ℕ} {x y : RamState n w}
    (hpc : x.pc = y.pc) (hst : x.st = y.st) (hdata : x.data = y.data)
    (hctrl : x.ctrl = y.ctrl) (hinput : x.input = y.input)
    (houtput : x.output = y.output) : x = y := by
  obtain ⟨a, b, c, d, e, f⟩ := x
  obtain ⟨a', b', c', d', e', f'⟩ := y
  simp_all

theorem stepAt_shift_state {n w : ℕ} {prog prog' : ℕ → Instr} {off : ℕ}
    {s s' : RamState n w} (h : ShiftRel off s s')
    (hf : prog' (s.pc + off) = shiftInstr off (prog s.pc))
    (hrun : s.st = RamStatus.running) :
    stepAt prog' s' = { stepAt prog s with pc := (stepAt prog s).pc + off } := by
  have hrun' : s'.st = RamStatus.running := by
    rw [h.st]; exact hrun
  have hf' : prog' s'.pc = shiftInstr off (prog s.pc) := by
    rw [h.pc]; exact hf
  obtain ⟨hpc, hst, hdata, hctrl, hinput, houtput⟩ := h
  unfold stepAt
  rw [ite_eq_left hrun, ite_eq_left hrun', hf']
  cases hh : prog s.pc <;> simp only [shiftInstr] <;> (try rw [hctrl]) <;>
    (try rw [hinput]) <;> (try rw [houtput]) <;> (try split_ifs) <;>
    apply ramState_ext <;> simp_all <;> omega

theorem stepAt_shiftRel {n w : ℕ} {prog prog' : ℕ → Instr} {off : ℕ}
    {s s' : RamState n w} (h : ShiftRel off s s')
    (hf : prog' (s.pc + off) = shiftInstr off (prog s.pc)) :
    ShiftRel off (stepAt prog s) (stepAt prog' s') := by
  by_cases hrun : s.st = RamStatus.running
  · rw [stepAt_shift_state h hf hrun]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hrun' : s'.st ≠ RamStatus.running := by
      rw [h.st]; exact hrun
    rw [stepAt_of_not_running hrun, stepAt_of_not_running hrun']
    exact h

theorem runStepsAt_shiftRel {n w : ℕ} {prog prog' : ℕ → Instr} {off lo hi : ℕ}
    (hshift : ∀ pc, lo ≤ pc → pc < hi →
      prog' (pc + off) = shiftInstr off (prog pc))
    (hbound : ∀ {s : RamState n w}, lo ≤ s.pc → s.pc < hi →
      lo ≤ (stepAt prog s).pc ∧ (stepAt prog s).pc < hi) :
    ∀ (k : ℕ) {s s' : RamState n w}, ShiftRel off s s' → lo ≤ s.pc →
      s.pc < hi →
      ShiftRel off (runStepsAt prog k s) (runStepsAt prog' k s') ∧
      lo ≤ (runStepsAt prog k s).pc ∧ (runStepsAt prog k s).pc < hi := by
  intro k
  induction k with
  | zero =>
      intro s s' hrel hlo hhi
      exact ⟨hrel, hlo, hhi⟩
  | succ k ih =>
      intro s s' hrel hlo hhi
      rw [runStepsAt_succ, runStepsAt_succ]
      have hstep : ShiftRel off (stepAt prog s) (stepAt prog' s') :=
        stepAt_shiftRel hrel (hshift s.pc hlo hhi)
      exact ih hstep (hbound hlo hhi).1 (hbound hlo hhi).2

theorem loadAddrsAt_shiftRel {n w : ℕ} {prog prog' : ℕ → Instr} {off lo hi : ℕ}
    (hshift : ∀ pc, lo ≤ pc → pc < hi →
      prog' (pc + off) = shiftInstr off (prog pc))
    (hbound : ∀ {s : RamState n w}, lo ≤ s.pc → s.pc < hi →
      lo ≤ (stepAt prog s).pc ∧ (stepAt prog s).pc < hi) :
    ∀ (k : ℕ) {s s' : RamState n w}, ShiftRel off s s' → lo ≤ s.pc →
      s.pc < hi → loadAddrsAt prog' k s' = loadAddrsAt prog k s := by
  intro k
  induction k with
  | zero => intro s s' _ _ _; rfl
  | succ k ih =>
      intro s s' hrel hlo hhi
      have hf : prog' s'.pc = shiftInstr off (prog s.pc) := by
        rw [hrel.pc]; exact hshift s.pc hlo hhi
      have hstep : ShiftRel off (stepAt prog s) (stepAt prog' s') :=
        stepAt_shiftRel hrel (hshift s.pc hlo hhi)
      rw [loadAddrsAt_succ, loadAddrsAt_succ, hf,
        ih hstep (hbound hlo hhi).1 (hbound hlo hhi).2]
      congr 1
      rw [hrel.st, hrel.ctrl]
      cases prog s.pc <;> simp [shiftInstr]

theorem storeAddrsAt_shiftRel {n w : ℕ} {prog prog' : ℕ → Instr} {off lo hi : ℕ}
    (hshift : ∀ pc, lo ≤ pc → pc < hi →
      prog' (pc + off) = shiftInstr off (prog pc))
    (hbound : ∀ {s : RamState n w}, lo ≤ s.pc → s.pc < hi →
      lo ≤ (stepAt prog s).pc ∧ (stepAt prog s).pc < hi) :
    ∀ (k : ℕ) {s s' : RamState n w}, ShiftRel off s s' → lo ≤ s.pc →
      s.pc < hi → storeAddrsAt prog' k s' = storeAddrsAt prog k s := by
  intro k
  induction k with
  | zero => intro s s' _ _ _; rfl
  | succ k ih =>
      intro s s' hrel hlo hhi
      have hf : prog' s'.pc = shiftInstr off (prog s.pc) := by
        rw [hrel.pc]; exact hshift s.pc hlo hhi
      have hstep : ShiftRel off (stepAt prog s) (stepAt prog' s') :=
        stepAt_shiftRel hrel (hshift s.pc hlo hhi)
      rw [storeAddrsAt_succ, storeAddrsAt_succ, hf,
        ih hstep (hbound hlo hhi).1 (hbound hlo hhi).2]
      congr 1
      rw [hrel.st, hrel.ctrl]
      cases prog s.pc <;> simp [shiftInstr]

/-- The content random-access block range `[54, 71)` is step-closed. -/
theorem ramStepAt_pc_range {n w : ℕ} {s : RamState n w}
    (hlo : 54 ≤ s.pc) (hhi : s.pc < 71) :
    54 ≤ (stepAt ramInstrAt s).pc ∧ (stepAt ramInstrAt s).pc < 71 := by
  have htgt : ∀ pc, pc < 71 → 54 ≤ pc →
      54 ≤ (match ramInstrAt pc with
      | .jump t => t
      | .jumpIfC _ t => t
      | _ => pc) := by decide
  by_cases hrun : s.st = RamStatus.running
  · unfold stepAt
    rw [ite_eq_left hrun]
    by_cases h70 : s.pc = 70
    · rw [show ramInstrAt s.pc = .haltA from by rw [h70]; rfl]
      exact ⟨by omega, by omega⟩
    · have hpc70 : s.pc < 70 := by omega
      cases hh : ramInstrAt s.pc with
      | jump t =>
          have h1 := htgt s.pc hhi hlo
          rw [hh] at h1
          have h2 := ramInstrAt_jumpTarget_lt s.pc hhi
          rw [hh] at h2
          exact ⟨h1, h2⟩
      | jumpIfC c t =>
          have h1 := htgt s.pc hhi hlo
          rw [hh] at h1
          have h2 := ramInstrAt_jumpTarget_lt s.pc hhi
          rw [hh] at h2
          simp only []
          split_ifs
          · exact ⟨h1, h2⟩
          · show 54 ≤ s.pc + 1 ∧ s.pc + 1 < 71
            omega
      | _ =>
          dsimp only
          (try split_ifs) <;> first
            | exact ⟨hlo, hhi⟩
            | (show 54 ≤ s.pc + 1 ∧ s.pc + 1 < 71; omega)
  · rw [stepAt_of_not_running hrun]
    exact ⟨hlo, hhi⟩

/-- Relocated random-access load: any copy of the content block at labels
`54 + off … 70 + off` in a program whose instructions there are the shifted
content instructions (`hshift`, decidable at each concrete site) has the same
13-step behavior. -/
theorem ramRandReloc {n w off : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (hshift : ∀ pc, 54 ≤ pc → pc < 71 →
      ramInstrAt2 (pc + off) = shiftInstr off (ramInstrAt pc))
    (Q : FormalQuadraticForm n w) {i j : Fin n} (s' : RamState n w)
    (hrun : s'.st = RamStatus.running) (hpc : s'.pc = 54 + off)
    (hi : s'.ctrl rI = i.val) (hj : s'.ctrl rRowEnd = j.val)
    (hN : s'.ctrl rN = n) (hOne : s'.ctrl rOne = 1)
    (hinput : s'.input = packedInput Q) (hbd : CtrlBounded s') :
    (runStepsAt ramInstrAt2 13 s').pc = 70 + off ∧
      (runStepsAt ramInstrAt2 13 s').st = RamStatus.running ∧
      (runStepsAt ramInstrAt2 13 s').data dCell = coeffData Q s(i, j) ∧
      (runStepsAt ramInstrAt2 13 s').ctrl rAddr = triAddr n i.val j.val ∧
      loadAddrsAt ramInstrAt2 13 s' = [triAddr n i.val j.val] ∧
      (runStepsAt ramInstrAt2 13 s').input = s'.input ∧
      CtrlBounded (runStepsAt ramInstrAt2 13 s') ∧
      (∀ d : Fin 8, d ≠ dCell →
        (runStepsAt ramInstrAt2 13 s').data d = s'.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        (runStepsAt ramInstrAt2 13 s').ctrl c = s'.ctrl c) ∧
      storeAddrsAt ramInstrAt2 13 s' = [] ∧
      (runStepsAt ramInstrAt2 13 s').output = s'.output := by
  obtain ⟨hpc54, hst54, hdata54, hctrl54, hloads54, hinput54, hbd54,
    hframeD54, hframeC54, hstores54, houtput54⟩ :=
    ramRand_correct hn hw Q { s' with pc := 54 } hrun (by rfl) hi hj hN hOne
      hinput hbd
  have hrel : ShiftRel off { s' with pc := 54 } s' :=
    ⟨by rw [hpc], rfl, rfl, rfl, rfl, rfl⟩
  have hpc71 : ({ s' with pc := 54 } : RamState n w).pc < 71 := by
    show (54 : ℕ) < 71
    norm_num
  have hlo54 : 54 ≤ ({ s' with pc := 54 } : RamState n w).pc := by
    show 54 ≤ (54 : ℕ)
    norm_num
  have hrel13 :=
    (runStepsAt_shiftRel hshift (fun h1 h2 => ramStepAt_pc_range h1 h2) 13 hrel
      hlo54 hpc71).1
  have hloads := loadAddrsAt_shiftRel hshift
    (fun h1 h2 => ramStepAt_pc_range h1 h2) 13 hrel hlo54 hpc71
  have hstores := storeAddrsAt_shiftRel hshift
    (fun h1 h2 => ramStepAt_pc_range h1 h2) 13 hrel hlo54 hpc71
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrel13.pc, hpc54]
    rfl
  · exact hrel13.st.trans hst54
  · exact (congrFun hrel13.data dCell).trans hdata54
  · exact (congrFun hrel13.ctrl rAddr).trans hctrl54
  · rw [hloads]
    exact hloads54
  · exact hrel13.input.trans hinput54
  · intro c
    rw [congrFun hrel13.ctrl c]
    exact hbd54 c
  · intro d hd
    exact (congrFun hrel13.data d).trans (hframeD54 d hd)
  · intro c h1 h2 h3 h4 h5 h6 h7 h8
    exact (congrFun hrel13.ctrl c).trans (hframeC54 c h1 h2 h3 h4 h5 h6 h7 h8)
  · rw [hstores]
    exact hstores54
  · exact hrel13.output.trans houtput54
/-- Doubled entry access (labels 132–155): active coefficient read followed
by the conditional-doubling arithmetic at logical width `w - e`. -/
theorem ramDoubledEntry_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i j : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 132)
    (hi : s.ctrl rI = i.val) (hj : s.ctrl rRowEnd = j.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 20 ∧
      runStepsAt ramInstrAt2 steps s = y ∧ y.pc = 156 ∧
      y.st = RamStatus.running ∧
      y.data dCell =
        enc w (doubledEntry (activeFormAt Q e he.le) i j) ∧
      y.ctrl rAddr = triAddr n i.val j.val ∧
      loadAddrsAt ramInstrAt2 steps s = [triAddr n i.val j.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 steps s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧ CtrlBounded y ∧
      ∀ q, q < steps →
        (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
  obtain ⟨y1, hfin1, hpc1, hst1, hcell1, haddr1, hloads1, hframeD1, hframeC1,
    hstores1, houtput1, hinput1, hbd1, hmin1⟩ :=
    ramActiveAccess_correct hn hw he Q s hrun hpc hi hj hN hOne hE hinput hbd
  have hE1 : y1.ctrl rE = e :=
    (hframeC1 rE (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hE
  have hI1 : y1.ctrl rI = i.val :=
    (hframeC1 rI (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hi
  have hJ1 : y1.ctrl rRowEnd = j.val :=
    (hframeC1 rRowEnd (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hj
  by_cases hij : i = j
  · subst hij
    set c1 : RamState n w := { y1 with pc := 150, ctrl := Function.update y1.ctrl rCond (if y1.ctrl rI = y1.ctrl rRowEnd then 1 else 0) } with hsc1
    have hrunC1 : c1.st = RamStatus.running := hst1
    have ce1 : stepAt ramInstrAt2 y1 = c1 := by
      rw [hsc1, stepAt_cmpEQC hst1 (by rw [hpc1]; rfl), hpc1]
    have hcC1 : c1.ctrl rCond = 1 := by
      rw [hsc1]
      simp only [Function.update_self]
      rw [ite_eq_left (show y1.ctrl rI = y1.ctrl rRowEnd by rw [hI1, hJ1])]
    set c2 : RamState n w := { c1 with pc := 152 } with hsc2
    have hrunC2 : c2.st = RamStatus.running := hst1
    have ce2 : stepAt ramInstrAt2 c1 = c2 := by
      rw [hsc2, stepAt_jumpIfC hrunC1 (by rw [hsc1]; rfl),
        ite_eq_left (show c1.ctrl rCond ≠ 0 by rw [hcC1]; decide)]
    have hvC2 : c2.data dCell = enc w (activeFormAt Q e he.le s(i, i)) := hcell1
    set c3 : RamState n w := { c2 with pc := 153, data := Function.update c2.data dCell (c2.data dCell + c2.data dCell) } with hsc3
    have hrunC3 : c3.st = RamStatus.running := hst1
    have ce3 : stepAt ramInstrAt2 c2 = c3 := by
      rw [hsc3, stepAt_addD hrunC2 (by rw [hsc2]; rfl)]
    have hvC3 : c3.data dCell =
        enc w (activeFormAt Q e he.le s(i, i)) +
          enc w (activeFormAt Q e he.le s(i, i)) := by
      rw [hsc3]
      simp only [Function.update_self]
      rw [hvC2]
    set c4 : RamState n w := { c3 with pc := 154, data := Function.update c3.data dCell (c3.data dCell <<< c3.ctrl rE) } with hsc4
    have hrunC4 : c4.st = RamStatus.running := hst1
    have ce4 : stepAt ramInstrAt2 c3 = c4 := by
      rw [hsc4, stepAt_shlD hrunC3 (by rw [hsc3]; rfl) (by
        have hE3 : c3.ctrl rE = e := by
          rw [hsc3, hsc2, hsc1]
          simp [Function.update_of_ne (show rE ≠ rCond by decide), hE1]
        rw [hE3]; exact he)]
    have hvC4 : c4.data dCell =
        (enc w (activeFormAt Q e he.le s(i, i)) +
          enc w (activeFormAt Q e he.le s(i, i))) <<< e := by
      rw [hsc4]
      simp only [Function.update_self]
      have hE3 : c3.ctrl rE = e := by
        rw [hsc3, hsc2, hsc1]
        simp [Function.update_of_ne (show rE ≠ rCond by decide), hE1]
      rw [hvC3, hE3]
    set c5 : RamState n w := { c4 with pc := 155, data := Function.update c4.data dCell (c4.data dCell >>> c4.ctrl rE) } with hsc5
    have ce5 : stepAt ramInstrAt2 c4 = c5 := by
      rw [hsc5, stepAt_shrD hrunC4 (by rw [hsc4]; rfl) (by
        have hE4 : c4.ctrl rE = e := by
          rw [hsc4, hsc3, hsc2, hsc1]
          simp [Function.update_of_ne (show rE ≠ rCond by decide), hE1]
        rw [hE4]; exact he)]
    have hvC5 : c5.data dCell =
        enc w (2 * activeFormAt Q e he.le s(i, i)) := by
      rw [hsc5]
      simp only [Function.update_self]
      have hE4 : c4.ctrl rE = e := by
        rw [hsc4, hsc3, hsc2, hsc1]
        simp [Function.update_of_ne (show rE ≠ rCond by decide), hE1]
      rw [hvC4, hE4]
      have htrunc : ((enc w (activeFormAt Q e he.le s(i, i)) +
            enc w (activeFormAt Q e he.le s(i, i))) <<< e) >>> e =
          truncBV w (w - e) (enc w (activeFormAt Q e he.le s(i, i)) +
            enc w (activeFormAt Q e he.le s(i, i))) := by
        unfold truncBV
        rw [show w - (w - e) = e by omega]
      rw [htrunc, truncBV_enc_add (by omega) (by omega), ← two_mul]
    set c6 : RamState n w := { c5 with pc := 156 } with hsc6
    have hrunC5 : c5.st = RamStatus.running := hst1
    have ce6 : stepAt ramInstrAt2 c5 = c6 := by
      rw [hsc6, stepAt_jump hrunC5 (by rw [hsc5]; rfl)]
    have hbC1 : CtrlBounded c1 := by
      rw [← ce1]
      exact stepAt_ctrlBounded hbd1 hst1
    have hbC2 : CtrlBounded c2 := by
      rw [← ce2]
      exact stepAt_ctrlBounded hbC1 hrunC1
    have hbC3 : CtrlBounded c3 := by
      rw [← ce3]
      exact stepAt_ctrlBounded hbC2 hrunC2
    have hbC4 : CtrlBounded c4 := by
      rw [← ce4]
      exact stepAt_ctrlBounded hbC3 hrunC3
    have hbC5 : CtrlBounded c5 := by
      rw [← ce5]
      exact stepAt_ctrlBounded hbC4 hrunC4
    have hbC6 : CtrlBounded c6 := by
      rw [← ce6]
      exact stepAt_ctrlBounded hbC5 hst1
    have hfinC : runStepsAt ramInstrAt2 6 y1 = c6 := by
      rw [runStepsAt_succ, ce1, runStepsAt_succ, ce2, runStepsAt_succ, ce3,
        runStepsAt_succ, ce4, runStepsAt_succ, ce5, runStepsAt_succ, ce6,
        runStepsAt_zero]
    have q1 : runStepsAt ramInstrAt2 1 y1 = c1 := ce1
    have q2 : runStepsAt ramInstrAt2 2 y1 = c2 := by
      rw [runStepsAt_succ, ce1]
      exact ce2
    have q3 : runStepsAt ramInstrAt2 3 y1 = c3 := by
      rw [runStepsAt_succ, ce1, runStepsAt_succ, ce2]
      exact ce3
    have q4 : runStepsAt ramInstrAt2 4 y1 = c4 := by
      rw [runStepsAt_succ, ce1, runStepsAt_succ, ce2, runStepsAt_succ, ce3]
      exact ce4
    have q5 : runStepsAt ramInstrAt2 5 y1 = c5 := by
      rw [runStepsAt_succ, ce1, runStepsAt_succ, ce2, runStepsAt_succ, ce3,
        runStepsAt_succ, ce4]
      exact ce5
    have hloadsC : loadAddrsAt ramInstrAt2 6 y1 = [] := by
      apply loadAddrsAt_eq_nil
      intro t ht d ca
      interval_cases t
      · show ramInstrAt2 y1.pc ≠ .loadD d ca
        rw [hpc1]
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
    have hstoresC : storeAddrsAt ramInstrAt2 6 y1 = [] := by
      apply storeAddrsAt_eq_nil
      intro t ht ca ds
      interval_cases t
      · show ramInstrAt2 y1.pc ≠ .storeD ca ds
        rw [hpc1]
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
    have hminC : ∀ q, q < 6 →
        (runStepsAt ramInstrAt2 q y1).st = RamStatus.running := by
      intro q hq
      interval_cases q
      · exact hst1
      · rw [q1]
        exact hst1
      · rw [q2]
        exact hst1
      · rw [q3]
        exact hst1
      · rw [q4]
        exact hst1
      · rw [q5]
        exact hst1
    have hfinTot : runStepsAt ramInstrAt2 (14 + 6) s = c6 := by
      rw [runStepsAt_add, hfin1]
      exact hfinC
    have hstoresTot : storeAddrsAt ramInstrAt2 (14 + 6) s = [] := by
      rw [storeAddrsAt_add, hfin1, hstores1, hstoresC]
      rfl
    refine ⟨14 + 6, c6, by norm_num, hfinTot, rfl, hst1, ?_, ?_, ?_, ?_, ?_,
      hstoresTot, ?_, ?_, hbC6, ?_⟩
    · show c6.data dCell =
        enc w (doubledEntry (activeFormAt Q e he.le) i i)
      have hdbl : doubledEntry (activeFormAt Q e he.le) i i =
          2 * activeFormAt Q e he.le s(i, i) := by
        unfold doubledEntry
        rw [ite_eq_left rfl]
      rw [hdbl]
      exact hvC5
    · exact haddr1
    · rw [loadAddrsAt_add, hfin1, hloads1, hloadsC]
      rfl
    · intro d hd
      have hseg : c6.data d = y1.data d := by
        simp only [hsc6, hsc5, hsc4, hsc3, hsc2, hsc1,
          Function.update_of_ne hd]
      exact hseg.trans (hframeD1 d hd)
    · intro c h1 h2 h3 h4 h5 h6 h7 h8
      have hseg : c6.ctrl c = y1.ctrl c := by
        simp only [hsc6, hsc5, hsc4, hsc3, hsc2, hsc1,
          Function.update_of_ne h8]
      exact hseg.trans (hframeC1 c h1 h2 h3 h4 h5 h6 h7 h8)
    · rw [← hfinTot]
      exact runStepsAt_output_of_storeAddrsAt_eq_nil _ s hstoresTot
    · rw [← hfinTot]
      exact runStepsAt_input ramInstrAt2 _ _
    · intro q hq
      by_cases hq14 : q < 14
      · exact hmin1 q hq14
      · rw [show q = 14 + (q - 14) by omega, runStepsAt_add, hfin1]
        exact hminC (q - 14) (by omega)
  · have hne : i.val ≠ j.val := fun h => hij (Fin.eq_of_val_eq h)
    set c1 : RamState n w := { y1 with pc := 150, ctrl := Function.update y1.ctrl rCond (if y1.ctrl rI = y1.ctrl rRowEnd then 1 else 0) } with hsc1
    have hrunC1 : c1.st = RamStatus.running := hst1
    have ce1 : stepAt ramInstrAt2 y1 = c1 := by
      rw [hsc1, stepAt_cmpEQC hst1 (by rw [hpc1]; rfl), hpc1]
    have hcC1 : c1.ctrl rCond = 0 := by
      rw [hsc1]
      simp only [Function.update_self]
      rw [ite_eq_right (show ¬ y1.ctrl rI = y1.ctrl rRowEnd by rw [hI1, hJ1]; exact hne)]
    have hvC1 : c1.data dCell = enc w (activeFormAt Q e he.le s(i, j)) := hcell1
    set c2 : RamState n w := { c1 with pc := 151 } with hsc2
    have hrunC2 : c2.st = RamStatus.running := hst1
    have ce2 : stepAt ramInstrAt2 c1 = c2 := by
      rw [hsc2, stepAt_jumpIfC hrunC1 (by rw [hsc1]; rfl),
        ite_eq_right (show ¬ c1.ctrl rCond ≠ 0 by rw [hcC1]; decide)]
    set c3 : RamState n w := { c2 with pc := 156 } with hsc3
    have ce3 : stepAt ramInstrAt2 c2 = c3 := by
      rw [hsc3, stepAt_jump hrunC2 (by rw [hsc2]; rfl)]
    have hbC1 : CtrlBounded c1 := by
      rw [← ce1]
      exact stepAt_ctrlBounded hbd1 hst1
    have hbC2 : CtrlBounded c2 := by
      rw [← ce2]
      exact stepAt_ctrlBounded hbC1 hrunC1
    have hbC3 : CtrlBounded c3 := by
      rw [← ce3]
      exact stepAt_ctrlBounded hbC2 hrunC2
    have hfinC : runStepsAt ramInstrAt2 3 y1 = c3 := by
      rw [runStepsAt_succ, ce1, runStepsAt_succ, ce2, runStepsAt_succ, ce3,
        runStepsAt_zero]
    have q1 : runStepsAt ramInstrAt2 1 y1 = c1 := ce1
    have q2 : runStepsAt ramInstrAt2 2 y1 = c2 := by
      rw [runStepsAt_succ, ce1]
      exact ce2
    have hloadsC : loadAddrsAt ramInstrAt2 3 y1 = [] := by
      apply loadAddrsAt_eq_nil
      intro t ht d ca
      interval_cases t
      · show ramInstrAt2 y1.pc ≠ .loadD d ca
        rw [hpc1]
        intro hh; cases hh
      · rw [q1]
        intro hh; cases hh
      · rw [q2]
        intro hh; cases hh
    have hstoresC : storeAddrsAt ramInstrAt2 3 y1 = [] := by
      apply storeAddrsAt_eq_nil
      intro t ht ca ds
      interval_cases t
      · show ramInstrAt2 y1.pc ≠ .storeD ca ds
        rw [hpc1]
        intro hh; cases hh
      · rw [q1]
        intro hh; cases hh
      · rw [q2]
        intro hh; cases hh
    have hminC : ∀ q, q < 3 →
        (runStepsAt ramInstrAt2 q y1).st = RamStatus.running := by
      intro q hq
      interval_cases q
      · exact hst1
      · rw [q1]
        exact hst1
      · rw [q2]
        exact hst1
    have hfinTot : runStepsAt ramInstrAt2 (14 + 3) s = c3 := by
      rw [runStepsAt_add, hfin1]
      exact hfinC
    have hstoresTot : storeAddrsAt ramInstrAt2 (14 + 3) s = [] := by
      rw [storeAddrsAt_add, hfin1, hstores1, hstoresC]
      rfl
    refine ⟨14 + 3, c3, by norm_num, hfinTot, rfl, hst1, ?_, haddr1, ?_, ?_,
      ?_, hstoresTot, ?_, ?_, hbC3, ?_⟩
    · show c3.data dCell =
        enc w (doubledEntry (activeFormAt Q e he.le) i j)
      have hdbl : doubledEntry (activeFormAt Q e he.le) i j =
          activeFormAt Q e he.le s(i, j) := by
        unfold doubledEntry
        rw [ite_eq_right hij]
      rw [hdbl]
      exact hvC1
    · rw [loadAddrsAt_add, hfin1, hloads1, hloadsC]
      rfl
    · intro d hd
      have hseg : c3.data d = y1.data d := by
        simp only [hsc3, hsc2, hsc1]
      exact hseg.trans (hframeD1 d hd)
    · intro c h1 h2 h3 h4 h5 h6 h7 h8
      have hseg : c3.ctrl c = y1.ctrl c := by
        simp only [hsc3, hsc2, hsc1, Function.update_of_ne h8]
      exact hseg.trans (hframeC1 c h1 h2 h3 h4 h5 h6 h7 h8)
    · rw [← hfinTot]
      exact runStepsAt_output_of_storeAddrsAt_eq_nil _ s hstoresTot
    · rw [← hfinTot]
      exact runStepsAt_input ramInstrAt2 _ _
    · intro q hq
      by_cases hq14 : q < 14
      · exact hmin1 q hq14
      · rw [show q = 14 + (q - 14) by omega, runStepsAt_add, hfin1]
        exact hminC (q - 14) (by omega)

/-- Half-safe segment (labels 156–162, 5 steps): halving at logical width
`m` without shifting by the physical width. -/
theorem ramHalfSafe_correct {n w m : ℕ} (hmw : m ≤ w) (hw : 1 ≤ w)
    (x : ZMod (2 ^ m)) (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 156)
    (hx : s.data dCell = enc w x) (hm : s.ctrl rM = m)
    (hOne : s.ctrl rOne = 1) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 5 s = y ∧ y.pc = 163 ∧
      y.st = RamStatus.running ∧ y.data dCell = enc w (halfSafe x) ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rTmp2 → c ≠ rCond → y.ctrl c = s.ctrl c) ∧
      CtrlBounded y ∧ loadAddrsAt ramInstrAt2 5 s = [] ∧
      storeAddrsAt ramInstrAt2 5 s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧
      ∀ q, q < 5 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
  have h1lt : 1 < ctrlBound n w := one_lt_ctrlBound n w
  set x1 : RamState n w := { s with pc := 157, ctrl := Function.update s.ctrl rTmp2 1 } with hsx1
  have hrun1 : x1.st = RamStatus.running := hrun
  have e1 : stepAt ramInstrAt2 s = x1 := by
    rw [hsx1, stepAt_constC hrun (by rw [hpc]; rfl) h1lt, hpc]
  have hv1Tmp2 : x1.ctrl rTmp2 = 1 := by
    rw [hsx1]
    simp only [Function.update_self]
  have hv1M : x1.ctrl rM = m := by
    rw [hsx1]
    simp [Function.update_of_ne (show rM ≠ rTmp2 by decide), hm]
  set x2 : RamState n w := { x1 with pc := 158, ctrl := Function.update x1.ctrl rCond (if x1.ctrl rTmp2 < x1.ctrl rM then 1 else 0) } with hsx2
  have hrun2 : x2.st = RamStatus.running := hrun
  have e2 : stepAt ramInstrAt2 x1 = x2 := by
    rw [hsx2, stepAt_cmpLTC hrun1 (by rw [hsx1]; rfl)]
  have hb1 : CtrlBounded x1 := by
    rw [← e1]
    exact stepAt_ctrlBounded hbd hrun
  have hb2 : CtrlBounded x2 := by
    rw [← e2]
    exact stepAt_ctrlBounded hb1 hrun1
  by_cases hm1 : m ≤ 1
  · have hc2 : x2.ctrl rCond = 0 := by
      rw [hsx2]
      simp only [Function.update_self]
      rw [ite_eq_right (show ¬ x1.ctrl rTmp2 < x1.ctrl rM by
        rw [hv1Tmp2, hv1M]; omega)]
    set x3 : RamState n w := { x2 with pc := 159 } with hsx3
    have hrun3 : x3.st = RamStatus.running := hrun
    have e3 : stepAt ramInstrAt2 x2 = x3 := by
      rw [hsx3, stepAt_jumpIfC hrun2 (by rw [hsx2]; rfl),
        ite_eq_right (show ¬ x2.ctrl rCond ≠ 0 by rw [hc2]; decide)]
    set x4 : RamState n w := { x3 with pc := 162 } with hsx4
    have e4 : stepAt ramInstrAt2 x3 = x4 := by
      rw [hsx4, stepAt_jump hrun3 (by rw [hsx3]; rfl)]
    set x5 : RamState n w := { x4 with pc := 163, data := Function.update x4.data dCell (BitVec.ofNat w 0) } with hsx5
    have hrun4 : x4.st = RamStatus.running := hrun
    have e5 : stepAt ramInstrAt2 x4 = x5 := by
      rw [hsx5, stepAt_constD hrun4 (by rw [hsx4]; rfl)]
    have hb3 : CtrlBounded x3 := by
      rw [← e3]
      exact stepAt_ctrlBounded hb2 hrun2
    have hb4 : CtrlBounded x4 := by
      rw [← e4]
      exact stepAt_ctrlBounded hb3 hrun3
    have hb5 : CtrlBounded x5 := by
      rw [← e5]
      exact stepAt_ctrlBounded hb4 hrun3
    have hfin : runStepsAt ramInstrAt2 5 s = x5 := by
      rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
        runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_zero]
    have r1 : runStepsAt ramInstrAt2 1 s = x1 := e1
    have r2 : runStepsAt ramInstrAt2 2 s = x2 := by
      rw [runStepsAt_succ, e1]
      exact e2
    have r3 : runStepsAt ramInstrAt2 3 s = x3 := by
      rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
      exact e3
    have r4 : runStepsAt ramInstrAt2 4 s = x4 := by
      rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
      exact e4
    have hloads : loadAddrsAt ramInstrAt2 5 s = [] := by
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
      · rw [r4]
        intro hh; cases hh
    have hstores : storeAddrsAt ramInstrAt2 5 s = [] := by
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
      · rw [r4]
        intro hh; cases hh
    have hmin : ∀ q, q < 5 →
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
      · rw [r4]
        exact hrun
    have hzero : halfSafe x = 0 := by
      rw [halfSafe_eq]
      apply ZMod.val_injective
      show ((x.val / 2 : ℕ) : ZMod (2 ^ m)).val = (0 : ZMod (2 ^ m)).val
      rw [ZMod.val_natCast, ZMod.val_zero]
      have hx2 : x.val < 2 := by
        have h1 := ZMod.val_lt x
        have h2 : 2 ^ m ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) hm1
        omega
      rw [Nat.div_eq_of_lt hx2]
      simp
    have henc0 : enc w (halfSafe x) = BitVec.ofNat w 0 := by
      rw [hzero]
      apply BitVec.eq_of_toNat_eq
      rw [enc_toNat hmw]
      simp [BitVec.toNat_ofNat]
    refine ⟨x5, hfin, rfl, hrun, ?_, ?_, ?_, hb5, hloads, hstores, ?_, ?_,
      hmin⟩
    · rw [hsx5]
      simp only [Function.update_self]
      exact henc0.symm
    · intro d hd
      simp only [hsx5, hsx4, hsx3, hsx2, hsx1, Function.update_of_ne hd]
    · intro c hc1 hc2
      simp only [hsx5, hsx4, hsx3, hsx2, hsx1, Function.update_of_ne hc2,
        Function.update_of_ne hc1]
    · rw [← hfin]
      exact runStepsAt_output_of_storeAddrsAt_eq_nil 5 s hstores
    · rw [← hfin]
      exact runStepsAt_input ramInstrAt2 5 s
  · have hm2 : 2 ≤ m := by omega
    have hc2 : x2.ctrl rCond = 1 := by
      rw [hsx2]
      simp only [Function.update_self]
      rw [ite_eq_left (show x1.ctrl rTmp2 < x1.ctrl rM by
        rw [hv1Tmp2, hv1M]; omega)]
    set x3 : RamState n w := { x2 with pc := 160 } with hsx3
    have hrun3 : x3.st = RamStatus.running := hrun
    have e3 : stepAt ramInstrAt2 x2 = x3 := by
      rw [hsx3, stepAt_jumpIfC hrun2 (by rw [hsx2]; rfl),
        ite_eq_left (show x2.ctrl rCond ≠ 0 by rw [hc2]; decide)]
    have hv3One : x3.ctrl rOne = 1 := by
      rw [hsx3, hsx2, hsx1]
      simp [Function.update_of_ne (show rOne ≠ rCond by decide),
        Function.update_of_ne (show rOne ≠ rTmp2 by decide), hOne]
    set x4 : RamState n w := { x3 with pc := 161, data := Function.update x3.data dCell (x3.data dCell >>> x3.ctrl rOne) } with hsx4
    have e4 : stepAt ramInstrAt2 x3 = x4 := by
      rw [hsx4, stepAt_shrD hrun3 (by rw [hsx3]; rfl) (by
        rw [hv3One]
        omega)]
    have hv4 : x4.data dCell = enc w (halfSafe x) := by
      rw [hsx4]
      simp only [Function.update_self]
      have hv3 : x3.data dCell = enc w x := hx
      rw [hv3, hv3One]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, enc_toNat hmw,
        halfSafe_eq, enc_toNat hmw]
      show x.val / 2 ^ 1 = ((x.val / 2 : ℕ) : ZMod (2 ^ m)).val
      rw [ZMod.val_natCast]
      have hlt : x.val / 2 < 2 ^ m :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt x)
      rw [Nat.mod_eq_of_lt hlt]
    set x5 : RamState n w := { x4 with pc := 163 } with hsx5
    have hrun4 : x4.st = RamStatus.running := hrun
    have e5 : stepAt ramInstrAt2 x4 = x5 := by
      rw [hsx5, stepAt_jump hrun4 (by rw [hsx4]; rfl)]
    have hb3 : CtrlBounded x3 := by
      rw [← e3]
      exact stepAt_ctrlBounded hb2 hrun2
    have hb4 : CtrlBounded x4 := by
      rw [← e4]
      exact stepAt_ctrlBounded hb3 hrun3
    have hb5 : CtrlBounded x5 := by
      rw [← e5]
      exact stepAt_ctrlBounded hb4 hrun3
    have hfin : runStepsAt ramInstrAt2 5 s = x5 := by
      rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
        runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_zero]
    have r1 : runStepsAt ramInstrAt2 1 s = x1 := e1
    have r2 : runStepsAt ramInstrAt2 2 s = x2 := by
      rw [runStepsAt_succ, e1]
      exact e2
    have r3 : runStepsAt ramInstrAt2 3 s = x3 := by
      rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
      exact e3
    have r4 : runStepsAt ramInstrAt2 4 s = x4 := by
      rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
      exact e4
    have hloads : loadAddrsAt ramInstrAt2 5 s = [] := by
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
      · rw [r4]
        intro hh; cases hh
    have hstores : storeAddrsAt ramInstrAt2 5 s = [] := by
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
      · rw [r4]
        intro hh; cases hh
    have hmin : ∀ q, q < 5 →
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
      · rw [r4]
        exact hrun
    refine ⟨x5, hfin, rfl, hrun, hv4, ?_, ?_, hb5, hloads, hstores, ?_, ?_,
      hmin⟩
    · intro d hd
      simp only [hsx5, hsx4, hsx3, hsx2, hsx1, Function.update_of_ne hd]
    · intro c hc1 hc2
      simp only [hsx5, hsx4, hsx3, hsx2, hsx1, Function.update_of_ne hc2,
        Function.update_of_ne hc1]
    · rw [← hfin]
      exact runStepsAt_output_of_storeAddrsAt_eq_nil 5 s hstores
    · rw [← hfin]
      exact runStepsAt_input ramInstrAt2 5 s
/-- Center-coordinate access (labels 164–189): relocated active read followed
by the pivot test and guarded halving at logical width `w - e`. -/
theorem ramCenterCoordinate_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i j : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 164)
    (hi : s.ctrl rI = i.val) (hj : s.ctrl rRowEnd = j.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hmM : s.ctrl rM = w - e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 21 ∧
      runStepsAt ramInstrAt2 steps s = y ∧ y.pc = 190 ∧
      y.st = RamStatus.running ∧
      y.data dCell =
        enc w (centerCoordinate (activeFormAt Q e he.le) i j) ∧
      y.ctrl rAddr = triAddr n i.val j.val ∧
      loadAddrsAt ramInstrAt2 steps s = [triAddr n i.val j.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 steps s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧ CtrlBounded y ∧
      ∀ q, q < steps →
        (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
  classical
  obtain ⟨u9,hfin14,hu9,hrun9,hv9,hv7Addr,hloads14,hframe9D,hframe9C,
      hstores14,_,_,hb9,hmin14,_⟩ :=
    sharedAccess (prg := ramInstrAt2) (base := 164) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by decide)
      hn hw he Q s hrun hpc hi hj hN hOne hE hinput hbd
  have hI9 : u9.ctrl rI = i.val :=
    (hframe9C rI (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hi
  have hJ9 : u9.ctrl rRowEnd = j.val :=
    (hframe9C rRowEnd (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hj
  have hM9 : u9.ctrl rM = w - e :=
    (hframe9C rM (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hmM
  set z1 : RamState n w := { u9 with pc := 182, ctrl := Function.update u9.ctrl rCond (if u9.ctrl rRowEnd = u9.ctrl rI then 1 else 0) } with hz1
  have hrunZ1 : z1.st = RamStatus.running := hrun9
  have ze1 : stepAt ramInstrAt2 u9 = z1 := by
    rw [hz1, stepAt_cmpEQC hrun9 (by rw [hu9]; rfl), hu9]
  have hbZ1 : CtrlBounded z1 := by
    rw [← ze1]
    exact stepAt_ctrlBounded hb9 hrun9
  have hfinZ1 : runStepsAt ramInstrAt2 1 u9 = z1 := ze1
  by_cases hjk : j = i
  · subst hjk
    have hcZ1 : z1.ctrl rCond = 1 := by
      rw [hz1]
      simp only [Function.update_self]
      rw [ite_eq_left (show u9.ctrl rRowEnd = u9.ctrl rI by rw [hJ9, hI9])]
    set z2 : RamState n w := { z1 with pc := 190 } with hz2
    have ze2 : stepAt ramInstrAt2 z1 = z2 := by
      rw [hz2, stepAt_jumpIfC hrunZ1 (by rw [hz1]; rfl),
        ite_eq_left (show z1.ctrl rCond ≠ 0 by rw [hcZ1]; decide)]
    have hbZ2 : CtrlBounded z2 := by
      rw [← ze2]
      exact stepAt_ctrlBounded hbZ1 hrunZ1
    have hfinZ : runStepsAt ramInstrAt2 2 u9 = z2 := by
      rw [runStepsAt_succ, ze1, runStepsAt_succ, ze2, runStepsAt_zero]
    have hloadsZ : loadAddrsAt ramInstrAt2 2 u9 = [] := by
      apply loadAddrsAt_eq_nil
      intro t ht d ca
      interval_cases t
      · show ramInstrAt2 u9.pc ≠ .loadD d ca
        rw [hu9]
        intro hh; cases hh
      · rw [hfinZ1]
        intro hh; cases hh
    have hstoresZ : storeAddrsAt ramInstrAt2 2 u9 = [] := by
      apply storeAddrsAt_eq_nil
      intro t ht ca ds
      interval_cases t
      · show ramInstrAt2 u9.pc ≠ .storeD ca ds
        rw [hu9]
        intro hh; cases hh
      · rw [hfinZ1]
        intro hh; cases hh
    have hminZ : ∀ q, q < 2 →
        (runStepsAt ramInstrAt2 q u9).st = RamStatus.running := by
      intro q hq
      interval_cases q
      · exact hrun9
      · rw [hfinZ1]
        exact hrun9
    have hfinTot : runStepsAt ramInstrAt2 (14 + 2) s = z2 := by
      rw [runStepsAt_add, hfin14]
      exact hfinZ
    have hstoresTot : storeAddrsAt ramInstrAt2 (14 + 2) s = [] := by
      rw [storeAddrsAt_add, hfin14, hstores14, hstoresZ]
      rfl
    refine ⟨14 + 2, z2, by norm_num, hfinTot, rfl, hrun9, ?_, ?_, ?_, ?_, ?_,
      hstoresTot, ?_, ?_, hbZ2, ?_⟩
    · show z2.data dCell =
        enc w (centerCoordinate (activeFormAt Q e he.le) j j)
      have hcent : centerCoordinate (activeFormAt Q e he.le) j j =
          activeFormAt Q e he.le s(j, j) := by
        unfold centerCoordinate
        rw [ite_eq_left rfl]
      rw [hcent]
      exact hv9
    · exact hv7Addr
    · rw [loadAddrsAt_add, hfin14, hloads14, hloadsZ]
      rfl
    · intro d hd
      have hseg : z2.data d = u9.data d := by
        simp only [hz2, hz1]
      exact hseg.trans (hframe9D d hd)
    · intro c h1 h2 h3 h4 h5 h6 h7 h8
      have hseg : z2.ctrl c = u9.ctrl c := by
        simp only [hz2, hz1, Function.update_of_ne h8]
      exact hseg.trans (hframe9C c h1 h2 h3 h4 h5 h6 h7 h8)
    · rw [← hfinTot]
      exact runStepsAt_output_of_storeAddrsAt_eq_nil _ s hstoresTot
    · rw [← hfinTot]
      exact runStepsAt_input ramInstrAt2 _ _
    · intro q hq
      by_cases hq14 : q < 14
      · exact hmin14 q hq14
      · rw [show q = 14 + (q - 14) by omega, runStepsAt_add, hfin14]
        exact hminZ (q - 14) (by omega)
  · have hne : j.val ≠ i.val := fun h => hjk (Fin.eq_of_val_eq h)
    have hcZ1 : z1.ctrl rCond = 0 := by
      rw [hz1]
      simp only [Function.update_self]
      rw [ite_eq_right (show ¬ u9.ctrl rRowEnd = u9.ctrl rI by
        rw [hJ9, hI9]; exact hne)]
    set z2 : RamState n w := { z1 with pc := 183 } with hz2
    have hrunZ2 : z2.st = RamStatus.running := hrun9
    have ze2 : stepAt ramInstrAt2 z1 = z2 := by
      rw [hz2, stepAt_jumpIfC hrunZ1 (by rw [hz1]; rfl),
        ite_eq_right (show ¬ z1.ctrl rCond ≠ 0 by rw [hcZ1]; decide)]
    set z3 : RamState n w := { z2 with pc := 184, ctrl := Function.update z2.ctrl rTmp2 1 } with hz3
    have hrunZ3 : z3.st = RamStatus.running := hrun9
    have ze3 : stepAt ramInstrAt2 z2 = z3 := by
      rw [hz3, stepAt_constC hrunZ2 (by rw [hz2]; rfl) (one_lt_ctrlBound n w)]
    have hvZ3Tmp2 : z3.ctrl rTmp2 = 1 := by
      rw [hz3]
      simp only [Function.update_self]
    have hvZ3M : z3.ctrl rM = w - e := by
      simp only [hz3, hz2, hz1,
        Function.update_of_ne (show rM ≠ rTmp2 by decide),
        Function.update_of_ne (show rM ≠ rCond by decide)]
      exact hM9
    set z4 : RamState n w := { z3 with pc := 185, ctrl := Function.update z3.ctrl rCond (if z3.ctrl rTmp2 < z3.ctrl rM then 1 else 0) } with hz4
    have hrunZ4 : z4.st = RamStatus.running := hrun9
    have ze4 : stepAt ramInstrAt2 z3 = z4 := by
      rw [hz4, stepAt_cmpLTC hrunZ3 (by rw [hz3]; rfl)]
    have hbZ2 : CtrlBounded z2 := by
      rw [← ze2]
      exact stepAt_ctrlBounded hbZ1 hrunZ1
    have hbZ3 : CtrlBounded z3 := by
      rw [← ze3]
      exact stepAt_ctrlBounded hbZ2 hrunZ2
    have hbZ4 : CtrlBounded z4 := by
      rw [← ze4]
      exact stepAt_ctrlBounded hbZ3 hrunZ3
    have q2 : runStepsAt ramInstrAt2 2 u9 = z2 := by
      rw [runStepsAt_succ, ze1]
      exact ze2
    have q3 : runStepsAt ramInstrAt2 3 u9 = z3 := by
      rw [runStepsAt_succ, ze1, runStepsAt_succ, ze2]
      exact ze3
    have q4 : runStepsAt ramInstrAt2 4 u9 = z4 := by
      rw [runStepsAt_succ, ze1, runStepsAt_succ, ze2, runStepsAt_succ, ze3]
      exact ze4
    by_cases hm1 : w - e ≤ 1
    · have hcZ4 : z4.ctrl rCond = 0 := by
        rw [hz4]
        simp only [Function.update_self]
        rw [ite_eq_right (show ¬ z3.ctrl rTmp2 < z3.ctrl rM by
          rw [hvZ3Tmp2, hvZ3M]; omega)]
      set z5 : RamState n w := { z4 with pc := 186 } with hz5
      have hrunZ5 : z5.st = RamStatus.running := hrun9
      have ze5 : stepAt ramInstrAt2 z4 = z5 := by
        rw [hz5, stepAt_jumpIfC hrunZ4 (by rw [hz4]; rfl),
          ite_eq_right (show ¬ z4.ctrl rCond ≠ 0 by rw [hcZ4]; decide)]
      set z6 : RamState n w := { z5 with pc := 189 } with hz6
      have ze6 : stepAt ramInstrAt2 z5 = z6 := by
        rw [hz6, stepAt_jump hrunZ5 (by rw [hz5]; rfl)]
      set z7 : RamState n w := { z6 with pc := 190, data := Function.update z6.data dCell (BitVec.ofNat w 0) } with hz7
      have hrunZ6 : z6.st = RamStatus.running := hrun9
      have ze7 : stepAt ramInstrAt2 z6 = z7 := by
        rw [hz7, stepAt_constD hrunZ6 (by rw [hz6]; rfl)]
      have hbZ5 : CtrlBounded z5 := by
        rw [← ze5]
        exact stepAt_ctrlBounded hbZ4 hrunZ4
      have hbZ6 : CtrlBounded z6 := by
        rw [← ze6]
        exact stepAt_ctrlBounded hbZ5 hrunZ5
      have hbZ7 : CtrlBounded z7 := by
        rw [← ze7]
        exact stepAt_ctrlBounded hbZ6 hrunZ6
      have hfinZ : runStepsAt ramInstrAt2 7 u9 = z7 := by
        rw [runStepsAt_succ, ze1, runStepsAt_succ,
          show stepAt ramInstrAt2 z1 = z2 from ze2, runStepsAt_succ, ze3,
          runStepsAt_succ, ze4, runStepsAt_succ, ze5, runStepsAt_succ, ze6,
          runStepsAt_succ, ze7, runStepsAt_zero]
      have q5 : runStepsAt ramInstrAt2 5 u9 = z5 := by
        rw [runStepsAt_succ, ze1, runStepsAt_succ, ze2, runStepsAt_succ, ze3,
          runStepsAt_succ, ze4]
        exact ze5
      have q6 : runStepsAt ramInstrAt2 6 u9 = z6 := by
        rw [runStepsAt_succ, ze1, runStepsAt_succ, ze2, runStepsAt_succ, ze3,
          runStepsAt_succ, ze4, runStepsAt_succ, ze5]
        exact ze6
      have hloadsZ : loadAddrsAt ramInstrAt2 7 u9 = [] := by
        apply loadAddrsAt_eq_nil
        intro t ht d ca
        interval_cases t
        · show ramInstrAt2 u9.pc ≠ .loadD d ca
          rw [hu9]
          intro hh; cases hh
        · rw [hfinZ1]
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
      have hstoresZ : storeAddrsAt ramInstrAt2 7 u9 = [] := by
        apply storeAddrsAt_eq_nil
        intro t ht ca ds
        interval_cases t
        · show ramInstrAt2 u9.pc ≠ .storeD ca ds
          rw [hu9]
          intro hh; cases hh
        · rw [hfinZ1]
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
      have hminZ : ∀ q, q < 7 →
          (runStepsAt ramInstrAt2 q u9).st = RamStatus.running := by
        intro q hq
        interval_cases q
        · exact hrun9
        · rw [hfinZ1]
          exact hrun9
        · rw [q2]
          exact hrun9
        · rw [q3]
          exact hrun9
        · rw [q4]
          exact hrun9
        · rw [q5]
          exact hrun9
        · rw [q6]
          exact hrun9
      have hfinTot : runStepsAt ramInstrAt2 (14 + 7) s = z7 := by
        rw [runStepsAt_add, hfin14]
        exact hfinZ
      have hstoresTot : storeAddrsAt ramInstrAt2 (14 + 7) s = [] := by
        rw [storeAddrsAt_add, hfin14, hstores14, hstoresZ]
        rfl
      refine ⟨14 + 7, z7, by norm_num, hfinTot, rfl, hrun9, ?_, ?_, ?_, ?_, ?_,
        hstoresTot, ?_, ?_, hbZ7, ?_⟩
      · show z7.data dCell =
          enc w (centerCoordinate (activeFormAt Q e he.le) i j)
        have hcent : centerCoordinate (activeFormAt Q e he.le) i j =
            half (activeFormAt Q e he.le s(i, j)) := by
          unfold centerCoordinate
          rw [ite_eq_right hjk]
        rw [hcent]
        have hzero : half (activeFormAt Q e he.le s(i, j)) = 0 := by
          apply ZMod.val_injective
          unfold half
          rw [ZMod.val_natCast, ZMod.val_zero]
          have hx2 : (activeFormAt Q e he.le s(i, j)).val < 2 := by
            have h1 := ZMod.val_lt (activeFormAt Q e he.le s(i, j))
            have h2 : 2 ^ (w - e) ≤ 2 ^ 1 :=
              pow_le_pow_right₀ (by norm_num) hm1
            omega
          rw [Nat.div_eq_of_lt hx2]
          simp
        rw [hz7]
        simp only [Function.update_self]
        rw [hzero]
        apply BitVec.eq_of_toNat_eq
        rw [enc_toNat (by omega : w - e ≤ w)]
        simp [BitVec.toNat_ofNat]
      · exact hv7Addr
      · rw [loadAddrsAt_add, hfin14, hloads14, hloadsZ]
        rfl
      · intro d hd
        have hseg : z7.data d = u9.data d := by
          simp only [hz7, hz6, hz5, hz4, hz3, hz2, hz1,
            Function.update_of_ne hd]
        exact hseg.trans (hframe9D d hd)
      · intro c h1 h2 h3 h4 h5 h6 h7 h8
        have hseg : z7.ctrl c = u9.ctrl c := by
          simp only [hz7, hz6, hz5, hz4, hz3, hz2, hz1,
            Function.update_of_ne h5, Function.update_of_ne h8]
        exact hseg.trans (hframe9C c h1 h2 h3 h4 h5 h6 h7 h8)
      · rw [← hfinTot]
        exact runStepsAt_output_of_storeAddrsAt_eq_nil _ s hstoresTot
      · rw [← hfinTot]
        exact runStepsAt_input ramInstrAt2 _ _
      · intro q hq
        by_cases hq14 : q < 14
        · exact hmin14 q hq14
        · rw [show q = 14 + (q - 14) by omega, runStepsAt_add, hfin14]
          exact hminZ (q - 14) (by omega)
    · have hm2 : 2 ≤ w - e := by omega
      have hcZ4 : z4.ctrl rCond = 1 := by
        rw [hz4]
        simp only [Function.update_self]
        rw [ite_eq_left (show z3.ctrl rTmp2 < z3.ctrl rM by
          rw [hvZ3Tmp2, hvZ3M]; omega)]
      set z5 : RamState n w := { z4 with pc := 187 } with hz5
      have hrunZ5 : z5.st = RamStatus.running := hrun9
      have ze5 : stepAt ramInstrAt2 z4 = z5 := by
        rw [hz5, stepAt_jumpIfC hrunZ4 (by rw [hz4]; rfl),
          ite_eq_left (show z4.ctrl rCond ≠ 0 by rw [hcZ4]; decide)]
      have hvZ5One : z5.ctrl rOne = 1 := by
        have h9 : u9.ctrl rOne = 1 :=
          (hframe9C rOne (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans hOne
        simp only [hz5, hz4, hz3, hz2, hz1,
          Function.update_of_ne (show rOne ≠ rCond by decide),
          Function.update_of_ne (show rOne ≠ rTmp2 by decide)]
        exact h9
      set z6 : RamState n w := { z5 with pc := 188, data := Function.update z5.data dCell (z5.data dCell >>> z5.ctrl rOne) } with hz6
      have hrunZ6 : z6.st = RamStatus.running := hrun9
      have ze6 : stepAt ramInstrAt2 z5 = z6 := by
        rw [hz6, stepAt_shrD hrunZ5 (by rw [hz5]; rfl) (by
          rw [hvZ5One]
          omega)]
      have hvZ5 : z5.data dCell = enc w (activeFormAt Q e he.le s(i, j)) := hv9
      have hvZ6 : z6.data dCell =
          enc w (half (activeFormAt Q e he.le s(i, j))) := by
        rw [hz6]
        simp only [Function.update_self]
        rw [hvZ5, hvZ5One]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          enc_toNat (by omega : w - e ≤ w), enc_toNat (by omega : w - e ≤ w)]
        have hhalfval : (half (activeFormAt Q e he.le s(i, j))).val =
            (activeFormAt Q e he.le s(i, j)).val / 2 := by
          unfold half
          rw [ZMod.val_natCast]
          have hlt : (activeFormAt Q e he.le s(i, j)).val / 2 < 2 ^ (w - e) :=
            lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)
          rw [Nat.mod_eq_of_lt hlt]
        rw [hhalfval]
      set z7 : RamState n w := { z6 with pc := 190 } with hz7
      have ze7 : stepAt ramInstrAt2 z6 = z7 := by
        rw [hz7, stepAt_jump hrunZ6 (by rw [hz6]; rfl)]
      have hbZ5 : CtrlBounded z5 := by
        rw [← ze5]
        exact stepAt_ctrlBounded hbZ4 hrunZ4
      have hbZ6 : CtrlBounded z6 := by
        rw [← ze6]
        exact stepAt_ctrlBounded hbZ5 hrunZ5
      have hbZ7 : CtrlBounded z7 := by
        rw [← ze7]
        exact stepAt_ctrlBounded hbZ6 hrunZ6
      have hfinZ : runStepsAt ramInstrAt2 7 u9 = z7 := by
        rw [runStepsAt_succ, ze1, runStepsAt_succ, ze2, runStepsAt_succ, ze3,
          runStepsAt_succ, ze4, runStepsAt_succ, ze5, runStepsAt_succ, ze6,
          runStepsAt_succ, ze7, runStepsAt_zero]
      have q5 : runStepsAt ramInstrAt2 5 u9 = z5 := by
        rw [runStepsAt_succ, ze1, runStepsAt_succ, ze2, runStepsAt_succ, ze3,
          runStepsAt_succ, ze4]
        exact ze5
      have q6 : runStepsAt ramInstrAt2 6 u9 = z6 := by
        rw [runStepsAt_succ, ze1, runStepsAt_succ, ze2, runStepsAt_succ, ze3,
          runStepsAt_succ, ze4, runStepsAt_succ, ze5]
        exact ze6
      have hloadsZ : loadAddrsAt ramInstrAt2 7 u9 = [] := by
        apply loadAddrsAt_eq_nil
        intro t ht d ca
        interval_cases t
        · show ramInstrAt2 u9.pc ≠ .loadD d ca
          rw [hu9]
          intro hh; cases hh
        · rw [hfinZ1]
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
      have hstoresZ : storeAddrsAt ramInstrAt2 7 u9 = [] := by
        apply storeAddrsAt_eq_nil
        intro t ht ca ds
        interval_cases t
        · show ramInstrAt2 u9.pc ≠ .storeD ca ds
          rw [hu9]
          intro hh; cases hh
        · rw [hfinZ1]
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
      have hminZ : ∀ q, q < 7 →
          (runStepsAt ramInstrAt2 q u9).st = RamStatus.running := by
        intro q hq
        interval_cases q
        · exact hrun9
        · rw [hfinZ1]
          exact hrun9
        · rw [q2]
          exact hrun9
        · rw [q3]
          exact hrun9
        · rw [q4]
          exact hrun9
        · rw [q5]
          exact hrun9
        · rw [q6]
          exact hrun9
      have hfinTot : runStepsAt ramInstrAt2 (14 + 7) s = z7 := by
        rw [runStepsAt_add, hfin14]
        exact hfinZ
      have hstoresTot : storeAddrsAt ramInstrAt2 (14 + 7) s = [] := by
        rw [storeAddrsAt_add, hfin14, hstores14, hstoresZ]
        rfl
      refine ⟨14 + 7, z7, by norm_num, hfinTot, rfl, hrun9, ?_, ?_, ?_, ?_, ?_,
        hstoresTot, ?_, ?_, hbZ7, ?_⟩
      · show z7.data dCell =
          enc w (centerCoordinate (activeFormAt Q e he.le) i j)
        have hcent : centerCoordinate (activeFormAt Q e he.le) i j =
            half (activeFormAt Q e he.le s(i, j)) := by
          unfold centerCoordinate
          rw [ite_eq_right hjk]
        rw [hcent]
        exact hvZ6
      · exact hv7Addr
      · rw [loadAddrsAt_add, hfin14, hloads14, hloadsZ]
        rfl
      · intro d hd
        have hseg : z7.data d = u9.data d := by
          simp only [hz7, hz6, hz5, hz4, hz3, hz2, hz1,
            Function.update_of_ne hd]
        exact hseg.trans (hframe9D d hd)
      · intro c h1 h2 h3 h4 h5 h6 h7 h8
        have hseg : z7.ctrl c = u9.ctrl c := by
          simp only [hz7, hz6, hz5, hz4, hz3, hz2, hz1,
            Function.update_of_ne h5, Function.update_of_ne h8]
        exact hseg.trans (hframe9C c h1 h2 h3 h4 h5 h6 h7 h8)
      · rw [← hfinTot]
        exact runStepsAt_output_of_storeAddrsAt_eq_nil _ s hstoresTot
      · rw [← hfinTot]
        exact runStepsAt_input ramInstrAt2 _ _
      · intro q hq
        by_cases hq14 : q < 14
        · exact hmin14 q hq14
        · rw [show q = 14 + (q - 14) by omega, runStepsAt_add, hfin14]
          exact hminZ (q - 14) (by omega)

private theorem site192 : LoadSiteD ramInstrAt2 192 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site211 : LoadSiteD ramInstrAt2 211 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site242 : LoadSiteD ramInstrAt2 242 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site271 : LoadSiteD ramInstrAt2 271 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site305 : LoadSiteD ramInstrAt2 305 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site334 : LoadSiteD ramInstrAt2 334 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site386 : LoadSiteD ramInstrAt2 386 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ramActiveAccessCopy1 {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i j : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 192)
    (hi : s.ctrl rI = i.val) (hj : s.ctrl rRowEnd = j.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 14 s = y ∧ y.pc = 209 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, j)) ∧
      y.ctrl rAddr = triAddr n i.val j.val ∧
      loadAddrsAt ramInstrAt2 14 s = [triAddr n i.val j.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 14 s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧ CtrlBounded y ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  exact sharedAccess site192 (by decide) hn hw he Q s hrun hpc hi hj hN hOne hE hinput hbd

theorem ramActiveAccessCopy2 {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i j : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 211)
    (hi : s.ctrl rI = i.val) (hj : s.ctrl rRowEnd = j.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 14 s = y ∧ y.pc = 228 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, j)) ∧
      y.ctrl rAddr = triAddr n i.val j.val ∧
      loadAddrsAt ramInstrAt2 14 s = [triAddr n i.val j.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 14 s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧ CtrlBounded y ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  exact sharedAccess site211 (by decide) hn hw he Q s hrun hpc hi hj hN hOne hE hinput hbd

theorem ramActiveAccessCopy3 {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i j : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 242)
    (hi : s.ctrl rI = i.val) (hj : s.ctrl rRowEnd = j.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 14 s = y ∧ y.pc = 259 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, j)) ∧
      y.ctrl rAddr = triAddr n i.val j.val ∧
      loadAddrsAt ramInstrAt2 14 s = [triAddr n i.val j.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 14 s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧ CtrlBounded y ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  exact sharedAccess site242 (by decide) hn hw he Q s hrun hpc hi hj hN hOne hE hinput hbd

theorem ramActiveAccessCopy4 {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i j : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 271)
    (hi : s.ctrl rI = i.val) (hj : s.ctrl rRowEnd = j.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 14 s = y ∧ y.pc = 288 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, j)) ∧
      y.ctrl rAddr = triAddr n i.val j.val ∧
      loadAddrsAt ramInstrAt2 14 s = [triAddr n i.val j.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 14 s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧ CtrlBounded y ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  exact sharedAccess site271 (by decide) hn hw he Q s hrun hpc hi hj hN hOne hE hinput hbd

theorem ramActiveAccessCopy5 {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i j : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 305)
    (hi : s.ctrl rI = i.val) (hj : s.ctrl rRowEnd = j.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 14 s = y ∧ y.pc = 322 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, j)) ∧
      y.ctrl rAddr = triAddr n i.val j.val ∧
      loadAddrsAt ramInstrAt2 14 s = [triAddr n i.val j.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 14 s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧ CtrlBounded y ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  exact sharedAccess site305 (by decide) hn hw he Q s hrun hpc hi hj hN hOne hE hinput hbd

theorem ramActiveAccessCopy6 {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i j : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 334)
    (hi : s.ctrl rI = i.val) (hj : s.ctrl rRowEnd = j.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 14 s = y ∧ y.pc = 351 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, j)) ∧
      y.ctrl rAddr = triAddr n i.val j.val ∧
      loadAddrsAt ramInstrAt2 14 s = [triAddr n i.val j.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 14 s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧ CtrlBounded y ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  exact sharedAccess site334 (by decide) hn hw he Q s hrun hpc hi hj hN hOne hE hinput hbd

theorem ramActiveAccessScan {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i j : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 386)
    (hi : s.ctrl rI = i.val) (hj : s.ctrl rRowEnd = j.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 14 s = y ∧ y.pc = 403 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, j)) ∧
      y.ctrl rAddr = triAddr n i.val j.val ∧
      loadAddrsAt ramInstrAt2 14 s = [triAddr n i.val j.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 14 s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧ CtrlBounded y ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  exact sharedAccess site386 (by decide) hn hw he Q s hrun hpc hi hj hN hOne hE hinput hbd

end Dyadic.RankOne
