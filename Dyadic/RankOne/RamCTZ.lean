module

public import Dyadic.RankOne.RamScan
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Dyadic.RamCTZ

open Dyadic.RankOne

/-- The `w`-bit two-shift low-bits test agrees with `lowBitsZero` on the
canonical representative. No shift by `w` is needed for the equivalence. -/
theorem bitVec_lowBits_eq {w : ℕ} (a : BitVec w) (m : ℕ) :
    ((a >>> m) <<< m) = a ↔ lowBitsZero a.toNat m = true := by
  have hle : (a.toNat >>> m) <<< m ≤ a.toNat := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    exact Nat.div_mul_le_self _ _
  have heq : ((a.toNat >>> m) <<< m) % 2 ^ w = (a.toNat >>> m) <<< m :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt hle a.isLt)
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, heq] at ht
    simp [lowBitsZero, ht]
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, heq]
    exact of_decide_eq_true h



/-- Binary-search CTZ loop on the machine: from `pcCtzHead` with interval
`[lo, hi)` containing `factorization 2 accB.toNat`, reach `pcDispatch`
with `rE` equal to that factorization, in at most `11k + 5` steps when
`hi - lo ≤ 2^k`, loading nothing. -/
theorem ramCTZLoop {n w : ℕ} (accB : BitVec w) (hxne : accB.toNat ≠ 0)
    (_hxvw : accB.toNat < 2 ^ w) :
    ∀ (k lo hi : ℕ) (_hlohi : lo ≤ hi) (_hlen : hi - lo ≤ 2 ^ k)
      (_hhiw : hi ≤ w) (x : RamState n w),
      x.pc = pcCtzHead → x.st = RamStatus.running → x.ctrl rLo = lo →
      x.ctrl rHi = hi → x.ctrl rN = n → x.ctrl rW = w → x.ctrl rOne = 1 →
      x.data dX = accB → x.output = [] → CtrlBounded x →
      lo ≤ accB.toNat.factorization 2 → accB.toNat.factorization 2 < hi →
      ∃ (steps : ℕ) (y : RamState n w),
        steps ≤ 11 * k + 5 ∧ runStepsAt ramInstrAt steps x = y ∧
        y.pc = pcDispatch ∧ y.st = RamStatus.running ∧
        y.ctrl rE = accB.toNat.factorization 2 ∧
        y.ctrl rN = n ∧ y.ctrl rW = w ∧ y.ctrl rOne = 1 ∧
        y.data dX = accB ∧ y.data dAcc = x.data dAcc ∧
        y.data dOne = x.data dOne ∧ y.data dZero = x.data dZero ∧
        y.ctrl rAddr = x.ctrl rAddr ∧ y.input = x.input ∧
        y.output = [] ∧
        CtrlBounded y ∧ loadAddrsAt ramInstrAt steps x = [] ∧
        storeAddrsAt ramInstrAt steps x = [] ∧
        ∀ t, t < steps →
          (runStepsAt ramInstrAt t x).st = RamStatus.running := by
  classical
  intro k
  induction k with
  | zero =>
      intro lo hi hlohi hlen hhiw x hpcx hrunx hxLo hxHi hxN hxW hxOne hxX
        hxout hbd hvlo hvhi
      have hdiff : hi - lo ≤ 1 := by
        simpa using hlen
      have hv : accB.toNat.factorization 2 = lo := by omega
      set x1 : RamState n w := { x with pc := 21, ctrl := Function.update x.ctrl rDiff (x.ctrl rHi - x.ctrl rLo) } with hsx1
      set x2 : RamState n w := { x1 with pc := 22, ctrl := Function.update x1.ctrl rCond (if x1.ctrl rOne < x1.ctrl rDiff then 1 else 0) } with hsx2
      set x3 : RamState n w := { x2 with pc := 23 } with hsx3
      set x4 : RamState n w := { x3 with pc := 24, ctrl := Function.update x3.ctrl rE (x3.ctrl rLo) } with hsx4
      set x5 : RamState n w := { x4 with pc := 37 } with hsx5
      have hrun1 : x1.st = RamStatus.running := hrunx
      have hrun2 : x2.st = RamStatus.running := hrunx
      have hrun3 : x3.st = RamStatus.running := hrunx
      have hrun4 : x4.st = RamStatus.running := hrunx
      have e1 : stepAt ramInstrAt x = x1 := by
        rw [hsx1, stepAt_subC hrunx (by rw [hpcx]; rfl) (by
          rw [hxLo, hxHi]; exact hlohi), hpcx]
        rfl
      have hvDiff : x1.ctrl rDiff = hi - lo := by
        rw [hsx1]
        simp only [Function.update_self]
        rw [hxHi, hxLo]
      have hc2 : x2.ctrl rCond = 0 := by
        rw [hsx2]
        simp only [Function.update_self]
        exact ite_eq_right (by
          show x1.ctrl rOne < x1.ctrl rDiff → False
          rw [show x1.ctrl rOne = 1 from hxOne, hvDiff]
          omega)
      have e2 : stepAt ramInstrAt x1 = x2 :=
        stepAt_cmpLTC hrun1 (by rw [hsx1]; rfl)
      have e3 : stepAt ramInstrAt x2 = x3 := by
        rw [hsx3, stepAt_jumpIfC hrun2 (by rw [hsx2]; rfl),
          ite_eq_right (show ¬ x2.ctrl rCond ≠ 0 by rw [hc2]; decide)]
      have e4 : stepAt ramInstrAt x3 = x4 :=
        stepAt_movC hrun3 (by rw [hsx3]; rfl)
      have e5 : stepAt ramInstrAt x4 = x5 :=
        stepAt_jump hrun4 (by rw [hsx4]; rfl)
      have hb1 : CtrlBounded x1 := by
        rw [← e1]
        exact stepAt_ctrlBounded hbd hrunx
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
      have hloads : loadAddrsAt ramInstrAt 5 x = [] := by
        apply loadAddrsAt_eq_nil
        intro t ht d ca
        have r1 : runStepsAt ramInstrAt 1 x = x1 := e1
        have r2 : runStepsAt ramInstrAt 2 x = x2 := by
          rw [runStepsAt_succ, e1]
          exact e2
        have r3 : runStepsAt ramInstrAt 3 x = x3 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
          exact e3
        have r4 : runStepsAt ramInstrAt 4 x = x4 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
          exact e4
        interval_cases t
        · intro hh
          change ramInstrAt x.pc = .loadD d ca at hh
          rw [hpcx] at hh
          rw [show ramInstrAt pcCtzHead = .subC rDiff rHi rLo from rfl] at hh
          cases hh
        · rw [r1]
          intro hh
          rw [show ramInstrAt x1.pc = .cmpLTC rCond rOne rDiff from by
            rw [hsx1]; rfl] at hh
          cases hh
        · rw [r2]
          intro hh
          rw [show ramInstrAt x2.pc = .jumpIfC rCond 25 from by
            rw [hsx2]; rfl] at hh
          cases hh
        · rw [r3]
          intro hh
          rw [show ramInstrAt x3.pc = .movC rE rLo from by
            rw [hsx3]; rfl] at hh
          cases hh
        · rw [r4]
          intro hh
          rw [show ramInstrAt x4.pc = .jump 37 from by
            rw [hsx4]; rfl] at hh
          cases hh
      have q1 : runStepsAt ramInstrAt 1 x = x1 := e1
      have q2 : runStepsAt ramInstrAt 2 x = x2 := by
        rw [runStepsAt_succ, e1]
        exact e2
      have q3 : runStepsAt ramInstrAt 3 x = x3 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
        exact e3
      have q4 : runStepsAt ramInstrAt 4 x = x4 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
        exact e4
      have hstores5 : storeAddrsAt ramInstrAt 5 x = [] := by
        apply storeAddrsAt_eq_nil
        intro t ht ca ds
        interval_cases t
        · intro hh
          change ramInstrAt x.pc = .storeD ca ds at hh
          rw [hpcx] at hh
          rw [show ramInstrAt pcCtzHead = .subC rDiff rHi rLo from rfl] at hh
          cases hh
        · rw [q1]
          intro hh
          rw [show ramInstrAt x1.pc = .cmpLTC rCond rOne rDiff from by
            rw [hsx1]; rfl] at hh
          cases hh
        · rw [q2]
          intro hh
          rw [show ramInstrAt x2.pc = .jumpIfC rCond 25 from by
            rw [hsx2]; rfl] at hh
          cases hh
        · rw [q3]
          intro hh
          rw [show ramInstrAt x3.pc = .movC rE rLo from by
            rw [hsx3]; rfl] at hh
          cases hh
        · rw [q4]
          intro hh
          rw [show ramInstrAt x4.pc = .jump 37 from by
            rw [hsx4]; rfl] at hh
          cases hh
      have hmin5 : ∀ t, t < 5 → (runStepsAt ramInstrAt t x).st =
          RamStatus.running := by
        intro t ht
        interval_cases t
        · exact hrunx
        · rw [q1]
          exact hrunx
        · rw [q2]
          exact hrunx
        · rw [q3]
          exact hrunx
        · rw [q4]
          exact hrunx
      refine ⟨5, x5, by simp, ?_, rfl, hrunx, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, hxout,
        hb5, hloads, hstores5, hmin5⟩
      · rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_zero]
      · show x4.ctrl rE = accB.toNat.factorization 2
        rw [hsx4]
        simp only [Function.update_self]
        show x.ctrl rLo = accB.toNat.factorization 2
        rw [hxLo, hv]
      · show x.ctrl rN = n
        exact hxN
      · show x.ctrl rW = w
        exact hxW
      · show x.ctrl rOne = 1
        exact hxOne
      · show x.data dX = accB
        exact hxX
  | succ k ih =>
      intro lo hi hlohi hlen hhiw x hpcx hrunx hxLo hxHi hxN hxW hxOne hxX
        hxout hbd hvlo hvhi
      by_cases hexit : hi - lo ≤ 1
      · have hv : accB.toNat.factorization 2 = lo := by omega
        set x1 : RamState n w := { x with pc := 21, ctrl := Function.update x.ctrl rDiff (x.ctrl rHi - x.ctrl rLo) } with hsx1
        set x2 : RamState n w := { x1 with pc := 22, ctrl := Function.update x1.ctrl rCond (if x1.ctrl rOne < x1.ctrl rDiff then 1 else 0) } with hsx2
        set x3 : RamState n w := { x2 with pc := 23 } with hsx3
        set x4 : RamState n w := { x3 with pc := 24, ctrl := Function.update x3.ctrl rE (x3.ctrl rLo) } with hsx4
        set x5 : RamState n w := { x4 with pc := 37 } with hsx5
        have hrun1 : x1.st = RamStatus.running := hrunx
        have hrun2 : x2.st = RamStatus.running := hrunx
        have hrun3 : x3.st = RamStatus.running := hrunx
        have hrun4 : x4.st = RamStatus.running := hrunx
        have e1 : stepAt ramInstrAt x = x1 := by
          rw [hsx1, stepAt_subC hrunx (by rw [hpcx]; rfl) (by
            rw [hxLo, hxHi]; exact hlohi), hpcx]
          rfl
        have hvDiff : x1.ctrl rDiff = hi - lo := by
          rw [hsx1]
          simp only [Function.update_self]
          rw [hxHi, hxLo]
        have hc2 : x2.ctrl rCond = 0 := by
          rw [hsx2]
          simp only [Function.update_self]
          exact ite_eq_right (by
            show x1.ctrl rOne < x1.ctrl rDiff → False
            rw [show x1.ctrl rOne = 1 from hxOne, hvDiff]
            omega)
        have e2 : stepAt ramInstrAt x1 = x2 :=
          stepAt_cmpLTC hrun1 (by rw [hsx1]; rfl)
        have e3 : stepAt ramInstrAt x2 = x3 := by
          rw [hsx3, stepAt_jumpIfC hrun2 (by rw [hsx2]; rfl),
            ite_eq_right (show ¬ x2.ctrl rCond ≠ 0 by rw [hc2]; decide)]
        have e4 : stepAt ramInstrAt x3 = x4 :=
          stepAt_movC hrun3 (by rw [hsx3]; rfl)
        have e5 : stepAt ramInstrAt x4 = x5 :=
          stepAt_jump hrun4 (by rw [hsx4]; rfl)
        have hb1 : CtrlBounded x1 := by
          rw [← e1]
          exact stepAt_ctrlBounded hbd hrunx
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
        have hloads : loadAddrsAt ramInstrAt 5 x = [] := by
          apply loadAddrsAt_eq_nil
          intro t ht d ca
          have r1 : runStepsAt ramInstrAt 1 x = x1 := e1
          have r2 : runStepsAt ramInstrAt 2 x = x2 := by
            rw [runStepsAt_succ, e1]
            exact e2
          have r3 : runStepsAt ramInstrAt 3 x = x3 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
            exact e3
          have r4 : runStepsAt ramInstrAt 4 x = x4 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
            exact e4
          interval_cases t
          · intro hh
            change ramInstrAt x.pc = .loadD d ca at hh
            rw [hpcx] at hh
            rw [show ramInstrAt pcCtzHead = .subC rDiff rHi rLo from rfl] at hh
            cases hh
          · rw [r1]
            intro hh
            rw [show ramInstrAt x1.pc = .cmpLTC rCond rOne rDiff from by
              rw [hsx1]; rfl] at hh
            cases hh
          · rw [r2]
            intro hh
            rw [show ramInstrAt x2.pc = .jumpIfC rCond 25 from by
              rw [hsx2]; rfl] at hh
            cases hh
          · rw [r3]
            intro hh
            rw [show ramInstrAt x3.pc = .movC rE rLo from by
              rw [hsx3]; rfl] at hh
            cases hh
          · rw [r4]
            intro hh
            rw [show ramInstrAt x4.pc = .jump 37 from by
              rw [hsx4]; rfl] at hh
            cases hh
        have q1 : runStepsAt ramInstrAt 1 x = x1 := e1
        have q2 : runStepsAt ramInstrAt 2 x = x2 := by
          rw [runStepsAt_succ, e1]
          exact e2
        have q3 : runStepsAt ramInstrAt 3 x = x3 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
          exact e3
        have q4 : runStepsAt ramInstrAt 4 x = x4 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
          exact e4
        have hstores5 : storeAddrsAt ramInstrAt 5 x = [] := by
          apply storeAddrsAt_eq_nil
          intro t ht ca ds
          interval_cases t
          · intro hh
            change ramInstrAt x.pc = .storeD ca ds at hh
            rw [hpcx] at hh
            rw [show ramInstrAt pcCtzHead = .subC rDiff rHi rLo from rfl] at hh
            cases hh
          · rw [q1]
            intro hh
            rw [show ramInstrAt x1.pc = .cmpLTC rCond rOne rDiff from by
              rw [hsx1]; rfl] at hh
            cases hh
          · rw [q2]
            intro hh
            rw [show ramInstrAt x2.pc = .jumpIfC rCond 25 from by
              rw [hsx2]; rfl] at hh
            cases hh
          · rw [q3]
            intro hh
            rw [show ramInstrAt x3.pc = .movC rE rLo from by
              rw [hsx3]; rfl] at hh
            cases hh
          · rw [q4]
            intro hh
            rw [show ramInstrAt x4.pc = .jump 37 from by
              rw [hsx4]; rfl] at hh
            cases hh
        have hmin5 : ∀ t, t < 5 → (runStepsAt ramInstrAt t x).st =
            RamStatus.running := by
          intro t ht
          interval_cases t
          · exact hrunx
          · rw [q1]
            exact hrunx
          · rw [q2]
            exact hrunx
          · rw [q3]
            exact hrunx
          · rw [q4]
            exact hrunx
        refine ⟨5, x5, by omega, ?_, rfl, hrunx, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl,
          rfl, hxout, hb5, hloads, hstores5, hmin5⟩
        · rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
            runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_zero]
        · show x4.ctrl rE = accB.toNat.factorization 2
          rw [hsx4]
          simp only [Function.update_self]
          show x.ctrl rLo = accB.toNat.factorization 2
          rw [hxLo, hv]
        · show x.ctrl rN = n
          exact hxN
        · show x.ctrl rW = w
          exact hxW
        · show x.ctrl rOne = 1
          exact hxOne
        · show x.data dX = accB
          exact hxX
      · -- One binary-search iteration (11 steps), then the IH.
        have hlen2 : 2 ≤ hi - lo := by omega
        have hpow : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by
          rw [pow_succ, Nat.mul_comm]
        set x1 : RamState n w := { x with pc := 21, ctrl := Function.update x.ctrl rDiff (x.ctrl rHi - x.ctrl rLo) } with hsx1
        set x2 : RamState n w := { x1 with pc := 22, ctrl := Function.update x1.ctrl rCond (if x1.ctrl rOne < x1.ctrl rDiff then 1 else 0) } with hsx2
        set x3 : RamState n w := { x2 with pc := 25 } with hsx3
        set x4 : RamState n w := { x3 with pc := 26, ctrl := Function.update x3.ctrl rTmp (x3.ctrl rDiff >>> x3.ctrl rOne) } with hsx4
        set x5 : RamState n w := { x4 with pc := 27, ctrl := Function.update x4.ctrl rMid (x4.ctrl rLo + x4.ctrl rTmp) } with hsx5
        set x6 : RamState n w := { x5 with pc := 28, data := Function.update x5.data dSh1 (x5.data dX >>> x5.ctrl rMid) } with hsx6
        set x7 : RamState n w := { x6 with pc := 29, data := Function.update x6.data dSh1 (x6.data dSh1 <<< x6.ctrl rMid) } with hsx7
        set x8 : RamState n w := { x7 with pc := 30, ctrl := Function.update x7.ctrl rCond (if x7.data dSh1 = x7.data dX then 1 else 0) } with hsx8
        have hrun1 : x1.st = RamStatus.running := hrunx
        have hrun2 : x2.st = RamStatus.running := hrunx
        have hrun3 : x3.st = RamStatus.running := hrunx
        have hrun4 : x4.st = RamStatus.running := hrunx
        have hrun5 : x5.st = RamStatus.running := hrunx
        have hrun6 : x6.st = RamStatus.running := hrunx
        have hrun7 : x7.st = RamStatus.running := hrunx
        have hrun8 : x8.st = RamStatus.running := hrunx
        have e1 : stepAt ramInstrAt x = x1 := by
          rw [hsx1, stepAt_subC hrunx (by rw [hpcx]; rfl) (by
            rw [hxLo, hxHi]; exact hlohi), hpcx]
          rfl
        have hvDiff : x1.ctrl rDiff = hi - lo := by
          rw [hsx1]
          simp only [Function.update_self]
          rw [hxHi, hxLo]
        have e2 : stepAt ramInstrAt x1 = x2 :=
          stepAt_cmpLTC hrun1 (by rw [hsx1]; rfl)
        have hc2 : x2.ctrl rCond = 1 := by
          rw [hsx2]
          simp only [Function.update_self]
          exact ite_eq_left (by
            rw [show x1.ctrl rOne = 1 from hxOne, hvDiff]
            omega)
        have e3 : stepAt ramInstrAt x2 = x3 := by
          rw [hsx3, stepAt_jumpIfC hrun2 (by rw [hsx2]; rfl),
            ite_eq_left (show x2.ctrl rCond ≠ 0 by rw [hc2]; decide)]
        have e4 : stepAt ramInstrAt x3 = x4 :=
          stepAt_shrC hrun3 (by rw [hsx3]; rfl)
        have hvTmp : x4.ctrl rTmp = (hi - lo) / 2 := by
          rw [hsx4]
          simp only [Function.update_self]
          rw [show x3.ctrl rDiff = hi - lo from hvDiff,
            show x3.ctrl rOne = 1 from hxOne, Nat.shiftRight_eq_div_pow, pow_one]
        have e5 : stepAt ramInstrAt x4 = x5 := by
          rw [hsx5, stepAt_addC hrun4 (by rw [hsx4]; rfl) (by
            rw [show x4.ctrl rLo = lo from hxLo, hvTmp]
            exact lt_of_le_of_lt (by omega) (w_lt_ctrlBound n w))]
        have hvMid : x5.ctrl rMid = lo + (hi - lo) / 2 := by
          rw [hsx5]
          simp only [Function.update_self]
          show x4.ctrl rLo + x4.ctrl rTmp = lo + (hi - lo) / 2
          rw [show x4.ctrl rLo = lo from hxLo, hvTmp]
        have hmidlt : lo + (hi - lo) / 2 < w := by omega
        have e6 : stepAt ramInstrAt x5 = x6 :=
          stepAt_shrD hrun5 (by rw [hsx5]; rfl) (by
            show x5.ctrl rMid < w
            rw [hvMid]
            exact hmidlt)
        have e7 : stepAt ramInstrAt x6 = x7 :=
          stepAt_shlD hrun6 (by rw [hsx6]; rfl) (by
            rw [show x6.ctrl rMid = lo + (hi - lo) / 2 from hvMid]
            exact hmidlt)
        have e8 : stepAt ramInstrAt x7 = x8 :=
          stepAt_eqD hrun7 (by rw [hsx7]; rfl)
        have hsh1 : x7.data dSh1 =
            ((accB >>> (lo + (hi - lo) / 2)) <<< (lo + (hi - lo) / 2)) := by
          rw [hsx7]
          simp only [Function.update_self]
          rw [hsx6]
          simp only [Function.update_self]
          rw [show x5.data dX = accB from hxX,
            show x5.ctrl rMid = lo + (hi - lo) / 2 from hvMid]
        have hb1 : CtrlBounded x1 := by
          rw [← e1]
          exact stepAt_ctrlBounded hbd hrunx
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
        have hb8 : CtrlBounded x8 := by
          rw [← e8]
          exact stepAt_ctrlBounded hb7 hrun7
        by_cases hlow : lowBitsZero accB.toNat (lo + (hi - lo) / 2) = true
        · -- lo := mid path (pc 33, 34)
          set x9 : RamState n w := { x8 with pc := 33 } with hsx9
          set x10 : RamState n w := { x9 with pc := 34, ctrl := Function.update x9.ctrl rLo (x9.ctrl rMid) } with hsx10
          set x11 : RamState n w := { x10 with pc := 20 } with hsx11
          have hrun9 : x9.st = RamStatus.running := hrunx
          have hrun10 : x10.st = RamStatus.running := hrunx
          have hrun11 : x11.st = RamStatus.running := hrunx
          have hvCond8 : x8.ctrl rCond = 1 := by
            rw [hsx8]
            simp only [Function.update_self]
            exact ite_eq_left (by
              rw [hsh1, show x8.data dX = accB from hxX]
              exact (bitVec_lowBits_eq _ _).mpr hlow)
          have e9 : stepAt ramInstrAt x8 = x9 := by
            rw [hsx9, stepAt_jumpIfC hrun8 (by rw [hsx8]; rfl),
              ite_eq_left (show x8.ctrl rCond ≠ 0 by rw [hvCond8]; decide)]
          have e10 : stepAt ramInstrAt x9 = x10 :=
            stepAt_movC hrun9 (by rw [hsx9]; rfl)
          have e11 : stepAt ramInstrAt x10 = x11 :=
            stepAt_jump hrun10 (by rw [hsx10]; rfl)
          have hb9 : CtrlBounded x9 := by
            rw [← e9]
            exact stepAt_ctrlBounded hb8 hrun8
          have hb10 : CtrlBounded x10 := by
            rw [← e10]
            exact stepAt_ctrlBounded hb9 hrun9
          have hb11 : CtrlBounded x11 := by
            rw [← e11]
            exact stepAt_ctrlBounded hb10 hrun10
          have hvMid11 : x11.ctrl rLo = lo + (hi - lo) / 2 := by
            show x10.ctrl rLo = lo + (hi - lo) / 2
            rw [hsx10]
            simp only [Function.update_self]
            exact hvMid
          have hmid_le : lo + (hi - lo) / 2 ≤ accB.toNat.factorization 2 :=
            (Nat.prime_two.pow_dvd_iff_le_factorization hxne).mp
              ((lowBitsZero_eq_true_iff_dvd _ _).mp hlow)
          have hlen' : hi - (lo + (hi - lo) / 2) ≤ 2 ^ k := by
            have h1 : hi - lo ≤ 2 * 2 ^ k := by
              have := hlen
              omega
            omega
          obtain ⟨steps, y, hsteps_le, hy1, hypc, hyst, hyE, hyN, hyW, hyOne,
            hyX, hyAccI, hyAddrI, hyOneD, hyZeroD, hyinput, hyout, hybd, hyloads, hyStoresI, hyMinI⟩ :=
            ih (lo + (hi - lo) / 2) hi (by omega) hlen' hhiw x11 rfl hrun11
              hvMid11 (show x11.ctrl rHi = hi from hxHi)
              (show x11.ctrl rN = n from hxN) (show x11.ctrl rW = w from hxW)
              (show x11.ctrl rOne = 1 from hxOne)
              (show x11.data dX = accB from hxX)
              (show x11.output = [] from hxout) hb11 hmid_le hvhi
          have hfin11 : runStepsAt ramInstrAt 11 x = x11 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
              runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
              runStepsAt_succ, e7, runStepsAt_succ, e8, runStepsAt_succ, e9,
              runStepsAt_succ, e10, runStepsAt_succ, e11, runStepsAt_zero]
          have hloads11 : loadAddrsAt ramInstrAt 11 x = [] := by
            apply loadAddrsAt_eq_nil
            intro t ht d ca
            have r1 : runStepsAt ramInstrAt 1 x = x1 := e1
            have r2 : runStepsAt ramInstrAt 2 x = x2 := by
              rw [runStepsAt_succ, e1]
              exact e2
            have r3 : runStepsAt ramInstrAt 3 x = x3 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
              exact e3
            have r4 : runStepsAt ramInstrAt 4 x = x4 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
              exact e4
            have r5 : runStepsAt ramInstrAt 5 x = x5 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
                runStepsAt_succ, e4]
              exact e5
            have r6 : runStepsAt ramInstrAt 6 x = x6 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
                runStepsAt_succ, e4, runStepsAt_succ, e5]
              exact e6
            have r7 : runStepsAt ramInstrAt 7 x = x7 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
                runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6]
              exact e7
            have r8 : runStepsAt ramInstrAt 8 x = x8 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
                runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
                runStepsAt_succ, e7]
              exact e8
            have r9 : runStepsAt ramInstrAt 9 x = x9 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
                runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
                runStepsAt_succ, e7, runStepsAt_succ, e8]
              exact e9
            have r10 : runStepsAt ramInstrAt 10 x = x10 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
                runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
                runStepsAt_succ, e7, runStepsAt_succ, e8, runStepsAt_succ, e9]
              exact e10
            interval_cases t
            · intro hh
              change ramInstrAt x.pc = .loadD d ca at hh
              rw [hpcx] at hh
              rw [show ramInstrAt pcCtzHead = .subC rDiff rHi rLo from rfl] at hh
              cases hh
            · rw [r1]
              intro hh
              rw [show ramInstrAt x1.pc = .cmpLTC rCond rOne rDiff from by
                rw [hsx1]; rfl] at hh
              cases hh
            · rw [r2]
              intro hh
              rw [show ramInstrAt x2.pc = .jumpIfC rCond 25 from by
                rw [hsx2]; rfl] at hh
              cases hh
            · rw [r3]
              intro hh
              rw [show ramInstrAt x3.pc = .shrC rTmp rDiff rOne from by
                rw [hsx3]; rfl] at hh
              cases hh
            · rw [r4]
              intro hh
              rw [show ramInstrAt x4.pc = .addC rMid rLo rTmp from by
                rw [hsx4]; rfl] at hh
              cases hh
            · rw [r5]
              intro hh
              rw [show ramInstrAt x5.pc = .shrD dSh1 dX rMid from by
                rw [hsx5]; rfl] at hh
              cases hh
            · rw [r6]
              intro hh
              rw [show ramInstrAt x6.pc = .shlD dSh1 dSh1 rMid from by
                rw [hsx6]; rfl] at hh
              cases hh
            · rw [r7]
              intro hh
              rw [show ramInstrAt x7.pc = .eqD rCond dSh1 dX from by
                rw [hsx7]; rfl] at hh
              cases hh
            · rw [r8]
              intro hh
              rw [show ramInstrAt x8.pc = .jumpIfC rCond 33 from by
                rw [hsx8]; rfl] at hh
              cases hh
            · rw [r9]
              intro hh
              rw [show ramInstrAt x9.pc = .movC rLo rMid from by
                rw [hsx9]; rfl] at hh
              cases hh
            · rw [r10]
              intro hh
              rw [show ramInstrAt x10.pc = .jump 20 from by
                rw [hsx10]; rfl] at hh
              cases hh
          have q1 : runStepsAt ramInstrAt 1 x = x1 := e1
          have q2 : runStepsAt ramInstrAt 2 x = x2 := by
            rw [runStepsAt_succ, e1]
            exact e2
          have q3 : runStepsAt ramInstrAt 3 x = x3 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
            exact e3
          have q4 : runStepsAt ramInstrAt 4 x = x4 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
            exact e4
          have q5 : runStepsAt ramInstrAt 5 x = x5 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
              runStepsAt_succ, e4]
            exact e5
          have q6 : runStepsAt ramInstrAt 6 x = x6 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
              runStepsAt_succ, e4, runStepsAt_succ, e5]
            exact e6
          have q7 : runStepsAt ramInstrAt 7 x = x7 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
              runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6]
            exact e7
          have q8 : runStepsAt ramInstrAt 8 x = x8 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
              runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
              runStepsAt_succ, e7]
            exact e8
          have q9 : runStepsAt ramInstrAt 9 x = x9 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
              runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
              runStepsAt_succ, e7, runStepsAt_succ, e8]
            exact e9
          have q10 : runStepsAt ramInstrAt 10 x = x10 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
              runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
              runStepsAt_succ, e7, runStepsAt_succ, e8, runStepsAt_succ, e9]
            exact e10
          have hstores11 : storeAddrsAt ramInstrAt 11 x = [] := by
            apply storeAddrsAt_eq_nil
            intro t ht ca ds
            interval_cases t
            · intro hh
              change ramInstrAt x.pc = .storeD ca ds at hh
              rw [hpcx] at hh
              rw [show ramInstrAt pcCtzHead = .subC rDiff rHi rLo from rfl] at hh
              cases hh
            · rw [q1]
              intro hh
              rw [show ramInstrAt x1.pc = .cmpLTC rCond rOne rDiff from by
                rw [hsx1]; rfl] at hh
              cases hh
            · rw [q2]
              intro hh
              rw [show ramInstrAt x2.pc = .jumpIfC rCond 25 from by
                rw [hsx2]; rfl] at hh
              cases hh
            · rw [q3]
              intro hh
              rw [show ramInstrAt x3.pc = .shrC rTmp rDiff rOne from by
                rw [hsx3]; rfl] at hh
              cases hh
            · rw [q4]
              intro hh
              rw [show ramInstrAt x4.pc = .addC rMid rLo rTmp from by
                rw [hsx4]; rfl] at hh
              cases hh
            · rw [q5]
              intro hh
              rw [show ramInstrAt x5.pc = .shrD dSh1 dX rMid from by
                rw [hsx5]; rfl] at hh
              cases hh
            · rw [q6]
              intro hh
              rw [show ramInstrAt x6.pc = .shlD dSh1 dSh1 rMid from by
                rw [hsx6]; rfl] at hh
              cases hh
            · rw [q7]
              intro hh
              rw [show ramInstrAt x7.pc = .eqD rCond dSh1 dX from by
                rw [hsx7]; rfl] at hh
              cases hh
            · rw [q8]
              intro hh
              rw [show ramInstrAt x8.pc = .jumpIfC rCond 33 from by
                rw [hsx8]; rfl] at hh
              cases hh
            · rw [q9]
              intro hh
              rw [show ramInstrAt x9.pc = .movC rLo rMid from by
                rw [hsx9]; rfl] at hh
              cases hh
            · rw [q10]
              intro hh
              rw [show ramInstrAt x10.pc = .jump 20 from by
                rw [hsx10]; rfl] at hh
              cases hh
          have hstoresIter : storeAddrsAt ramInstrAt (11 + steps) x = [] := by
            rw [storeAddrsAt_add, hfin11, hstores11, hyStoresI]
            rfl
          have hminIter : ∀ t, t < 11 + steps →
              (runStepsAt ramInstrAt t x).st = RamStatus.running := by
            intro t ht
            by_cases ht11 : t < 11
            · interval_cases t
              · exact hrunx
              · rw [q1]
                exact hrunx
              · rw [q2]
                exact hrunx
              · rw [q3]
                exact hrunx
              · rw [q4]
                exact hrunx
              · rw [q5]
                exact hrunx
              · rw [q6]
                exact hrunx
              · rw [q7]
                exact hrunx
              · rw [q8]
                exact hrunx
              · rw [q9]
                exact hrunx
              · rw [q10]
                exact hrunx
            · rw [show t = 11 + (t - 11) by omega, runStepsAt_add, hfin11]
              exact hyMinI (t - 11) (by omega)
          refine ⟨11 + steps, y, by omega, ?_, hypc, hyst, hyE, hyN, hyW,
            hyOne, hyX, hyAccI, hyAddrI, hyOneD, hyZeroD, hyinput, hyout, hybd, ?_, hstoresIter, hminIter⟩
          · rw [show 11 + steps = 11 + steps from rfl, runStepsAt_add, hfin11]
            exact hy1
          · rw [loadAddrsAt_add, hfin11, hloads11, hyloads]
            rfl
        · -- hi := mid path (pc 31, 32)
          set x9 : RamState n w := { x8 with pc := 31 } with hsx9
          set x10 : RamState n w := { x9 with pc := 32, ctrl := Function.update x9.ctrl rHi (x9.ctrl rMid) } with hsx10
          set x11 : RamState n w := { x10 with pc := 20 } with hsx11
          have hrun9 : x9.st = RamStatus.running := hrunx
          have hrun10 : x10.st = RamStatus.running := hrunx
          have hrun11 : x11.st = RamStatus.running := hrunx
          have hvCond8 : x8.ctrl rCond = 0 := by
            rw [hsx8]
            simp only [Function.update_self]
            exact ite_eq_right (by
              rw [hsh1, show x8.data dX = accB from hxX]
              intro hh
              exact hlow ((bitVec_lowBits_eq _ _).mp hh))
          have e9 : stepAt ramInstrAt x8 = x9 := by
            rw [hsx9, stepAt_jumpIfC hrun8 (by rw [hsx8]; rfl),
              ite_eq_right (show ¬ x8.ctrl rCond ≠ 0 by rw [hvCond8]; decide)]
          have e10 : stepAt ramInstrAt x9 = x10 :=
            stepAt_movC hrun9 (by rw [hsx9]; rfl)
          have e11 : stepAt ramInstrAt x10 = x11 :=
            stepAt_jump hrun10 (by rw [hsx10]; rfl)
          have hb9 : CtrlBounded x9 := by
            rw [← e9]
            exact stepAt_ctrlBounded hb8 hrun8
          have hb10 : CtrlBounded x10 := by
            rw [← e10]
            exact stepAt_ctrlBounded hb9 hrun9
          have hb11 : CtrlBounded x11 := by
            rw [← e11]
            exact stepAt_ctrlBounded hb10 hrun10
          have hvMid11 : x11.ctrl rHi = lo + (hi - lo) / 2 := by
            show x10.ctrl rHi = lo + (hi - lo) / 2
            rw [hsx10]
            simp only [Function.update_self]
            exact hvMid
          have hvltmid : accB.toNat.factorization 2 < lo + (hi - lo) / 2 := by
            by_contra hge
            have hle : lo + (hi - lo) / 2 ≤ accB.toNat.factorization 2 := by
              omega
            have hdvd : (2 : ℕ) ^ (lo + (hi - lo) / 2) ∣ accB.toNat :=
              (Nat.prime_two.pow_dvd_iff_le_factorization hxne).mpr hle
            exact hlow ((lowBitsZero_eq_true_iff_dvd _ _).mpr hdvd)
          have hlen' : (lo + (hi - lo) / 2) - lo ≤ 2 ^ k := by
            have h1 : hi - lo ≤ 2 * 2 ^ k := by
              have := hlen
              omega
            omega
          obtain ⟨steps, y, hsteps_le, hy1, hypc, hyst, hyE, hyN, hyW, hyOne,
            hyX, hyAccI, hyAddrI, hyOneD, hyZeroD, hyinput, hyout, hybd, hyloads, hyStoresI, hyMinI⟩ :=
            ih lo (lo + (hi - lo) / 2) (by omega) hlen' (by omega) x11 rfl
              hrun11 (show x11.ctrl rLo = lo from hxLo) hvMid11
              (show x11.ctrl rN = n from hxN) (show x11.ctrl rW = w from hxW)
              (show x11.ctrl rOne = 1 from hxOne)
              (show x11.data dX = accB from hxX)
              (show x11.output = [] from hxout) hb11 hvlo hvltmid
          have hfin11 : runStepsAt ramInstrAt 11 x = x11 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
              runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
              runStepsAt_succ, e7, runStepsAt_succ, e8, runStepsAt_succ, e9,
              runStepsAt_succ, e10, runStepsAt_succ, e11, runStepsAt_zero]
          have hloads11 : loadAddrsAt ramInstrAt 11 x = [] := by
            apply loadAddrsAt_eq_nil
            intro t ht d ca
            have r1 : runStepsAt ramInstrAt 1 x = x1 := e1
            have r2 : runStepsAt ramInstrAt 2 x = x2 := by
              rw [runStepsAt_succ, e1]
              exact e2
            have r3 : runStepsAt ramInstrAt 3 x = x3 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
              exact e3
            have r4 : runStepsAt ramInstrAt 4 x = x4 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
              exact e4
            have r5 : runStepsAt ramInstrAt 5 x = x5 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
                runStepsAt_succ, e4]
              exact e5
            have r6 : runStepsAt ramInstrAt 6 x = x6 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
                runStepsAt_succ, e4, runStepsAt_succ, e5]
              exact e6
            have r7 : runStepsAt ramInstrAt 7 x = x7 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
                runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6]
              exact e7
            have r8 : runStepsAt ramInstrAt 8 x = x8 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
                runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
                runStepsAt_succ, e7]
              exact e8
            have r9 : runStepsAt ramInstrAt 9 x = x9 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
                runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
                runStepsAt_succ, e7, runStepsAt_succ, e8]
              exact e9
            have r10 : runStepsAt ramInstrAt 10 x = x10 := by
              rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
                runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
                runStepsAt_succ, e7, runStepsAt_succ, e8, runStepsAt_succ, e9]
              exact e10
            interval_cases t
            · intro hh
              change ramInstrAt x.pc = .loadD d ca at hh
              rw [hpcx] at hh
              rw [show ramInstrAt pcCtzHead = .subC rDiff rHi rLo from rfl] at hh
              cases hh
            · rw [r1]
              intro hh
              rw [show ramInstrAt x1.pc = .cmpLTC rCond rOne rDiff from by
                rw [hsx1]; rfl] at hh
              cases hh
            · rw [r2]
              intro hh
              rw [show ramInstrAt x2.pc = .jumpIfC rCond 25 from by
                rw [hsx2]; rfl] at hh
              cases hh
            · rw [r3]
              intro hh
              rw [show ramInstrAt x3.pc = .shrC rTmp rDiff rOne from by
                rw [hsx3]; rfl] at hh
              cases hh
            · rw [r4]
              intro hh
              rw [show ramInstrAt x4.pc = .addC rMid rLo rTmp from by
                rw [hsx4]; rfl] at hh
              cases hh
            · rw [r5]
              intro hh
              rw [show ramInstrAt x5.pc = .shrD dSh1 dX rMid from by
                rw [hsx5]; rfl] at hh
              cases hh
            · rw [r6]
              intro hh
              rw [show ramInstrAt x6.pc = .shlD dSh1 dSh1 rMid from by
                rw [hsx6]; rfl] at hh
              cases hh
            · rw [r7]
              intro hh
              rw [show ramInstrAt x7.pc = .eqD rCond dSh1 dX from by
                rw [hsx7]; rfl] at hh
              cases hh
            · rw [r8]
              intro hh
              rw [show ramInstrAt x8.pc = .jumpIfC rCond 33 from by
                rw [hsx8]; rfl] at hh
              cases hh
            · rw [r9]
              intro hh
              rw [show ramInstrAt x9.pc = .movC rHi rMid from by
                rw [hsx9]; rfl] at hh
              cases hh
            · rw [r10]
              intro hh
              rw [show ramInstrAt x10.pc = .jump 20 from by
                rw [hsx10]; rfl] at hh
              cases hh
          have q1 : runStepsAt ramInstrAt 1 x = x1 := e1
          have q2 : runStepsAt ramInstrAt 2 x = x2 := by
            rw [runStepsAt_succ, e1]
            exact e2
          have q3 : runStepsAt ramInstrAt 3 x = x3 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
            exact e3
          have q4 : runStepsAt ramInstrAt 4 x = x4 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
            exact e4
          have q5 : runStepsAt ramInstrAt 5 x = x5 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
              runStepsAt_succ, e4]
            exact e5
          have q6 : runStepsAt ramInstrAt 6 x = x6 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
              runStepsAt_succ, e4, runStepsAt_succ, e5]
            exact e6
          have q7 : runStepsAt ramInstrAt 7 x = x7 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
              runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6]
            exact e7
          have q8 : runStepsAt ramInstrAt 8 x = x8 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
              runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
              runStepsAt_succ, e7]
            exact e8
          have q9 : runStepsAt ramInstrAt 9 x = x9 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
              runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
              runStepsAt_succ, e7, runStepsAt_succ, e8]
            exact e9
          have q10 : runStepsAt ramInstrAt 10 x = x10 := by
            rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
              runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
              runStepsAt_succ, e7, runStepsAt_succ, e8, runStepsAt_succ, e9]
            exact e10
          have hstores11 : storeAddrsAt ramInstrAt 11 x = [] := by
            apply storeAddrsAt_eq_nil
            intro t ht ca ds
            interval_cases t
            · intro hh
              change ramInstrAt x.pc = .storeD ca ds at hh
              rw [hpcx] at hh
              rw [show ramInstrAt pcCtzHead = .subC rDiff rHi rLo from rfl] at hh
              cases hh
            · rw [q1]
              intro hh
              rw [show ramInstrAt x1.pc = .cmpLTC rCond rOne rDiff from by
                rw [hsx1]; rfl] at hh
              cases hh
            · rw [q2]
              intro hh
              rw [show ramInstrAt x2.pc = .jumpIfC rCond 25 from by
                rw [hsx2]; rfl] at hh
              cases hh
            · rw [q3]
              intro hh
              rw [show ramInstrAt x3.pc = .shrC rTmp rDiff rOne from by
                rw [hsx3]; rfl] at hh
              cases hh
            · rw [q4]
              intro hh
              rw [show ramInstrAt x4.pc = .addC rMid rLo rTmp from by
                rw [hsx4]; rfl] at hh
              cases hh
            · rw [q5]
              intro hh
              rw [show ramInstrAt x5.pc = .shrD dSh1 dX rMid from by
                rw [hsx5]; rfl] at hh
              cases hh
            · rw [q6]
              intro hh
              rw [show ramInstrAt x6.pc = .shlD dSh1 dSh1 rMid from by
                rw [hsx6]; rfl] at hh
              cases hh
            · rw [q7]
              intro hh
              rw [show ramInstrAt x7.pc = .eqD rCond dSh1 dX from by
                rw [hsx7]; rfl] at hh
              cases hh
            · rw [q8]
              intro hh
              rw [show ramInstrAt x8.pc = .jumpIfC rCond 33 from by
                rw [hsx8]; rfl] at hh
              cases hh
            · rw [q9]
              intro hh
              rw [show ramInstrAt x9.pc = .movC rHi rMid from by
                rw [hsx9]; rfl] at hh
              cases hh
            · rw [q10]
              intro hh
              rw [show ramInstrAt x10.pc = .jump 20 from by
                rw [hsx10]; rfl] at hh
              cases hh
          have hstoresIter : storeAddrsAt ramInstrAt (11 + steps) x = [] := by
            rw [storeAddrsAt_add, hfin11, hstores11, hyStoresI]
            rfl
          have hminIter : ∀ t, t < 11 + steps →
              (runStepsAt ramInstrAt t x).st = RamStatus.running := by
            intro t ht
            by_cases ht11 : t < 11
            · interval_cases t
              · exact hrunx
              · rw [q1]
                exact hrunx
              · rw [q2]
                exact hrunx
              · rw [q3]
                exact hrunx
              · rw [q4]
                exact hrunx
              · rw [q5]
                exact hrunx
              · rw [q6]
                exact hrunx
              · rw [q7]
                exact hrunx
              · rw [q8]
                exact hrunx
              · rw [q9]
                exact hrunx
              · rw [q10]
                exact hrunx
            · rw [show t = 11 + (t - 11) by omega, runStepsAt_add, hfin11]
              exact hyMinI (t - 11) (by omega)
          refine ⟨11 + steps, y, by omega, ?_, hypc, hyst, hyE, hyN, hyW,
            hyOne, hyX, hyAccI, hyAddrI, hyOneD, hyZeroD, hyinput, hyout, hybd, ?_, hstoresIter, hminIter⟩
          · rw [runStepsAt_add, hfin11]
            exact hy1
          · rw [loadAddrsAt_add, hfin11, hloads11, hyloads]
            rfl




/-- CTZ segment: from `pcCtzInit` to `pcDispatch`, in at most
`10 + 11 * Nat.clog 2 w` steps and no loads, computing
`rE = ctzBounded w accB.toNat` by binary search (no CTZ primitive). -/
theorem ramCTZ_correct {n w : ℕ} (accB : BitVec w) (x : RamState n w)
    (hrun : x.st = RamStatus.running) (hpc : x.pc = pcCtzInit)
    (hxAcc : x.data dAcc = accB) (hxZero : x.data dZero = BitVec.ofNat w 0)
    (hxN : x.ctrl rN = n) (hxW : x.ctrl rW = w) (hxOne : x.ctrl rOne = 1)
    (hxout : x.output = []) (hbd : CtrlBounded x) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 10 + 11 * Nat.clog 2 w ∧ runStepsAt ramInstrAt steps x = y ∧
      y.pc = pcDispatch ∧ y.st = RamStatus.running ∧
      y.ctrl rE = ctzBounded w accB.toNat ∧
      y.ctrl rN = n ∧ y.ctrl rW = w ∧ y.ctrl rOne = 1 ∧
      y.data dAcc = accB ∧ y.data dOne = x.data dOne ∧
      y.data dZero = x.data dZero ∧
      y.ctrl rAddr = x.ctrl rAddr ∧ y.input = x.input ∧
      y.output = [] ∧ CtrlBounded y ∧ loadAddrsAt ramInstrAt steps x = [] ∧
      storeAddrsAt ramInstrAt steps x = [] ∧
      ∀ t, t < steps →
        (runStepsAt ramInstrAt t x).st = RamStatus.running := by
  classical
  set x1 : RamState n w := { x with pc := 16, ctrl := Function.update x.ctrl rCond (if x.data dAcc = x.data dZero then 1 else 0) } with hsx1
  have hrun1 : x1.st = RamStatus.running := hrun
  have e1 : stepAt ramInstrAt x = x1 := by
    rw [hsx1, stepAt_eqD hrun (by rw [hpc]; rfl), hpc]
    rfl
  have hb1 : CtrlBounded x1 := by
    rw [← e1]
    exact stepAt_ctrlBounded hbd hrun
  by_cases hz : accB.toNat = 0
  · -- Zero shortcut: e := w, dispatch. Four steps.
    set x2 : RamState n w := { x1 with pc := 35 } with hsx2
    set x3 : RamState n w := { x2 with pc := 36, ctrl := Function.update x2.ctrl rE (x2.ctrl rW) } with hsx3
    set x4 : RamState n w := { x3 with pc := 37 } with hsx4
    have hrun2 : x2.st = RamStatus.running := hrun
    have hrun3 : x3.st = RamStatus.running := hrun
    have hrun4 : x4.st = RamStatus.running := hrun
    have hc1 : x1.ctrl rCond = 1 := by
      rw [hsx1]
      simp only [Function.update_self]
      exact ite_eq_left (by
        rw [hxAcc, hxZero]
        apply BitVec.eq_of_toNat_eq
        rw [hz]
        simp [BitVec.toNat_ofNat])
    have e2 : stepAt ramInstrAt x1 = x2 := by
      rw [hsx2, stepAt_jumpIfC hrun1 (by rw [hsx1]; rfl),
        ite_eq_left (show x1.ctrl rCond ≠ 0 by rw [hc1]; decide)]
    have e3 : stepAt ramInstrAt x2 = x3 :=
      stepAt_movC hrun2 (by rw [hsx2]; rfl)
    have e4 : stepAt ramInstrAt x3 = x4 :=
      stepAt_jump hrun3 (by rw [hsx3]; rfl)
    have hb2 : CtrlBounded x2 := by
      rw [← e2]
      exact stepAt_ctrlBounded hb1 hrun1
    have hb3 : CtrlBounded x3 := by
      rw [← e3]
      exact stepAt_ctrlBounded hb2 hrun2
    have hb4 : CtrlBounded x4 := by
      rw [← e4]
      exact stepAt_ctrlBounded hb3 hrun3
    have hloads : loadAddrsAt ramInstrAt 4 x = [] := by
      apply loadAddrsAt_eq_nil
      intro t ht d ca
      have r1 : runStepsAt ramInstrAt 1 x = x1 := e1
      have r2 : runStepsAt ramInstrAt 2 x = x2 := by
        rw [runStepsAt_succ, e1]
        exact e2
      have r3 : runStepsAt ramInstrAt 3 x = x3 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
        exact e3
      interval_cases t
      · intro hh
        change ramInstrAt x.pc = .loadD d ca at hh
        rw [hpc] at hh
        rw [show ramInstrAt pcCtzInit = .eqD rCond dAcc dZero from rfl] at hh
        cases hh
      · rw [r1]
        intro hh
        rw [show ramInstrAt x1.pc = .jumpIfC rCond 35 from by
          rw [hsx1]; rfl] at hh
        cases hh
      · rw [r2]
        intro hh
        rw [show ramInstrAt x2.pc = .movC rE rW from by
          rw [hsx2]; rfl] at hh
        cases hh
      · rw [r3]
        intro hh
        rw [show ramInstrAt x3.pc = .jump 37 from by
          rw [hsx3]; rfl] at hh
        cases hh
    have q1 : runStepsAt ramInstrAt 1 x = x1 := e1
    have q2 : runStepsAt ramInstrAt 2 x = x2 := by
      rw [runStepsAt_succ, e1]
      exact e2
    have q3 : runStepsAt ramInstrAt 3 x = x3 := by
      rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
      exact e3
    have hstores4 : storeAddrsAt ramInstrAt 4 x = [] := by
      apply storeAddrsAt_eq_nil
      intro t ht ca ds
      interval_cases t
      · intro hh
        change ramInstrAt x.pc = .storeD ca ds at hh
        rw [hpc] at hh
        rw [show ramInstrAt pcCtzInit = .eqD rCond dAcc dZero from rfl] at hh
        cases hh
      · rw [q1]
        intro hh
        rw [show ramInstrAt x1.pc = .jumpIfC rCond 35 from by
          rw [hsx1]; rfl] at hh
        cases hh
      · rw [q2]
        intro hh
        rw [show ramInstrAt x2.pc = .movC rE rW from by
          rw [hsx2]; rfl] at hh
        cases hh
      · rw [q3]
        intro hh
        rw [show ramInstrAt x3.pc = .jump 37 from by
          rw [hsx3]; rfl] at hh
        cases hh
    have hmin4 : ∀ t, t < 4 → (runStepsAt ramInstrAt t x).st =
        RamStatus.running := by
      intro t ht
      interval_cases t
      · exact hrun
      · rw [q1]
        exact hrun
      · rw [q2]
        exact hrun
      · rw [q3]
        exact hrun
    refine ⟨4, x4, by omega, ?_, rfl, hrun, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, hxout,
      hb4, hloads, hstores4, hmin4⟩
    · rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
        runStepsAt_succ, e4, runStepsAt_zero]
    · show x.ctrl rW = ctzBounded w accB.toNat
      rw [hxW, hz]
      simp [ctzBounded, lowBitsZero]
    · show x.ctrl rN = n
      exact hxN
    · show x.ctrl rW = w
      exact hxW
    · show x.ctrl rOne = 1
      exact hxOne
    · show x.data dAcc = accB
      exact hxAcc
  · -- Nonzero: set up [0, w) and run the binary-search loop.
    have hxne : accB.toNat ≠ 0 := hz
    set x2 : RamState n w := { x1 with pc := 17 } with hsx2
    set x3 : RamState n w := { x2 with pc := 18, ctrl := Function.update x2.ctrl rLo 0 } with hsx3
    set x4 : RamState n w := { x3 with pc := 19, ctrl := Function.update x3.ctrl rHi (x3.ctrl rW) } with hsx4
    set x5 : RamState n w := { x4 with pc := 20, data := Function.update x4.data dX (x4.data dAcc) } with hsx5
    have hrun2 : x2.st = RamStatus.running := hrun
    have hrun3 : x3.st = RamStatus.running := hrun
    have hrun4 : x4.st = RamStatus.running := hrun
    have hrun5 : x5.st = RamStatus.running := hrun
    have hc1 : x1.ctrl rCond = 0 := by
      rw [hsx1]
      simp only [Function.update_self]
      exact ite_eq_right (by
        rw [hxAcc, hxZero]
        intro hh
        exact hz (by rw [hh]; simp [BitVec.toNat_ofNat]))
    have e2 : stepAt ramInstrAt x1 = x2 := by
      rw [hsx2, stepAt_jumpIfC hrun1 (by rw [hsx1]; rfl),
        ite_eq_right (show ¬ x1.ctrl rCond ≠ 0 by rw [hc1]; decide)]
    have e3 : stepAt ramInstrAt x2 = x3 :=
      stepAt_constC hrun2 (by rw [hsx2]; rfl) (ctrlBound_pos n w)
    have e4 : stepAt ramInstrAt x3 = x4 :=
      stepAt_movC hrun3 (by rw [hsx3]; rfl)
    have e5 : stepAt ramInstrAt x4 = x5 :=
      stepAt_movD hrun4 (by rw [hsx4]; rfl)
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
    have hfin5 : runStepsAt ramInstrAt 5 x = x5 := by
      rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
        runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_zero]
    have hinitloads : loadAddrsAt ramInstrAt 5 x = [] := by
      apply loadAddrsAt_eq_nil
      intro t ht d ca
      have r1 : runStepsAt ramInstrAt 1 x = x1 := e1
      have r2 : runStepsAt ramInstrAt 2 x = x2 := by
        rw [runStepsAt_succ, e1]
        exact e2
      have r3 : runStepsAt ramInstrAt 3 x = x3 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
        exact e3
      have r4 : runStepsAt ramInstrAt 4 x = x4 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
        exact e4
      interval_cases t
      · intro hh
        change ramInstrAt x.pc = .loadD d ca at hh
        rw [hpc] at hh
        rw [show ramInstrAt pcCtzInit = .eqD rCond dAcc dZero from rfl] at hh
        cases hh
      · rw [r1]
        intro hh
        rw [show ramInstrAt x1.pc = .jumpIfC rCond 35 from by
          rw [hsx1]; rfl] at hh
        cases hh
      · rw [r2]
        intro hh
        rw [show ramInstrAt x2.pc = .constC rLo 0 from by
          rw [hsx2]; rfl] at hh
        cases hh
      · rw [r3]
        intro hh
        rw [show ramInstrAt x3.pc = .movC rHi rW from by
          rw [hsx3]; rfl] at hh
        cases hh
      · rw [r4]
        intro hh
        rw [show ramInstrAt x4.pc = .movD dX dAcc from by
          rw [hsx4]; rfl] at hh
        cases hh
    have hvhi : accB.toNat.factorization 2 < w := by
      by_contra hge
      have h1 : (2 : ℕ) ^ w ≤ 2 ^ accB.toNat.factorization 2 :=
        pow_le_pow_right₀ (by decide) (by omega)
      have h2 : (2 : ℕ) ^ accB.toNat.factorization 2 ∣ accB.toNat :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hxne).mpr (le_refl _)
      have h3 : (2 : ℕ) ^ accB.toNat.factorization 2 ≤ accB.toNat :=
        Nat.le_of_dvd (by omega) h2
      have h4 := accB.isLt
      omega
    obtain ⟨steps2, y, hle2, hy1, hypc, hyst, hyE, hyN, hyW, hyOne, hyX, hyAccI,
      hyAddrI, hyOneD, hyZeroD, hyinput, hyout, hybd, hyloads, hyStoresI, hyMinI⟩ :=
      ramCTZLoop accB hxne accB.isLt (Nat.clog 2 w) 0 w (Nat.zero_le _)
        (Nat.le_pow_clog (by decide) w) (le_refl w) x5 rfl hrun5
        (by
          show x3.ctrl rLo = 0
          rw [hsx3]
          simp [Function.update_self])
        (by
          show x3.ctrl rW = w
          exact hxW)
        (show x5.ctrl rN = n from hxN) (show x5.ctrl rW = w from hxW)
        (show x5.ctrl rOne = 1 from hxOne)
        (by
          show x.data dAcc = accB
          exact hxAcc)
        (show x5.output = [] from hxout) hb5 (Nat.zero_le _) hvhi
    have q1 : runStepsAt ramInstrAt 1 x = x1 := e1
    have q2 : runStepsAt ramInstrAt 2 x = x2 := by
      rw [runStepsAt_succ, e1]
      exact e2
    have q3 : runStepsAt ramInstrAt 3 x = x3 := by
      rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
      exact e3
    have q4 : runStepsAt ramInstrAt 4 x = x4 := by
      rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
      exact e4
    have hinitStores5 : storeAddrsAt ramInstrAt 5 x = [] := by
      apply storeAddrsAt_eq_nil
      intro t ht ca ds
      interval_cases t
      · intro hh
        change ramInstrAt x.pc = .storeD ca ds at hh
        rw [hpc] at hh
        rw [show ramInstrAt pcCtzInit = .eqD rCond dAcc dZero from rfl] at hh
        cases hh
      · rw [q1]
        intro hh
        rw [show ramInstrAt x1.pc = .jumpIfC rCond 35 from by
          rw [hsx1]; rfl] at hh
        cases hh
      · rw [q2]
        intro hh
        rw [show ramInstrAt x2.pc = .constC rLo 0 from by
          rw [hsx2]; rfl] at hh
        cases hh
      · rw [q3]
        intro hh
        rw [show ramInstrAt x3.pc = .movC rHi rW from by
          rw [hsx3]; rfl] at hh
        cases hh
      · rw [q4]
        intro hh
        rw [show ramInstrAt x4.pc = .movD dX dAcc from by
          rw [hsx4]; rfl] at hh
        cases hh
    have hstoresD : storeAddrsAt ramInstrAt (5 + steps2) x = [] := by
      rw [storeAddrsAt_add, hfin5, hinitStores5, hyStoresI]
      rfl
    have hminD : ∀ t, t < 5 + steps2 →
        (runStepsAt ramInstrAt t x).st = RamStatus.running := by
      intro t ht
      by_cases ht5 : t < 5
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
      · rw [show t = 5 + (t - 5) by omega, runStepsAt_add, hfin5]
        exact hyMinI (t - 5) (by omega)
    refine ⟨5 + steps2, y, by omega, ?_, hypc, hyst, ?_, hyN, hyW, hyOne,
      ?_, hyAddrI, hyOneD, hyZeroD, hyinput, hyout, hybd, ?_, hstoresD, hminD⟩
    · rw [runStepsAt_add, hfin5]
      exact hy1
    · rw [hyE, ctzBounded_eq_truncatedFactorization]
      simp [hxne, min_eq_right hvhi.le]
    · rw [hyAccI]
      exact hxAcc
    · rw [loadAddrsAt_add, hfin5, hinitloads, hyloads]
      rfl


end Dyadic.RamCTZ
