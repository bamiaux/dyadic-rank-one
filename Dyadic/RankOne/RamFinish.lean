module

public import Dyadic.RankOne.RamCTZ
public import Dyadic.RankOne.ParameterSolverExecution
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Dyadic.RamFinish

open Dyadic.RankOne

/-- A coefficient vector entry as a `w`-bit data word. -/
def scalarData {w : ℕ} (x : Rw w) : BitVec w :=
  ⟨x.val, ZMod.val_lt _⟩

theorem scalarData_toNat {w : ℕ} (x : Rw w) :
    (scalarData x).toNat = x.val := rfl

theorem scalarData_zero {w : ℕ} : scalarData (0 : Rw w) = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [scalarData, BitVec.toNat_ofNat]

theorem scalarData_one {w : ℕ} (hw : 1 ≤ w) :
    scalarData (1 : Rw w) = BitVec.ofNat w 1 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : ℕ) < 2 ^ w := by
    calc (1 : ℕ) < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hval : ((1 : Rw w).val) = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt h1
  simp only [scalarData_toNat, BitVec.toNat_ofNat, hval, Nat.mod_eq_of_lt h1]

/-- Flattened scalar output prefix for the first `k` canonical zero pairs. -/
def zeroOutPrefix (n w : ℕ) (k : ℕ) (hk : k ≤ n) : List (BitVec w) :=
  (orderedPairsPrefix (canonicalFirstBasis n w) 0 k hk).flatMap
    (fun p => [scalarData p.1, scalarData p.2])

/-- The full zero-form scalar output: `2n` stores in order. -/
def zeroScalarPairs (n w : ℕ) : List (BitVec w) :=
  (orderedPairs (canonicalFirstBasis n w) 0).flatMap
    (fun p => [scalarData p.1, scalarData p.2])

theorem zeroOutPrefix_length (n w : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), (zeroOutPrefix n w k hk).length = 2 * k := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      simp only [zeroOutPrefix, orderedPairsPrefix, List.flatMap_append,
        List.flatMap_singleton, List.length_append, List.length_cons,
        List.length_nil] at h1 ⊢
      omega

theorem zeroOutPrefix_full (n w : ℕ) :
    zeroOutPrefix n w n (Nat.le_refl n) = zeroScalarPairs n w := rfl

theorem zeroScalarPairs_length (n w : ℕ) :
    (zeroScalarPairs n w).length = 2 * n := by
  rw [← zeroOutPrefix_full]
  exact zeroOutPrefix_length n w n (Nat.le_refl n)

theorem zeroOutPrefix_succ_append {n w k : ℕ} (hk : k < n) :
    zeroOutPrefix n w (k + 1) (by omega) =
      zeroOutPrefix n w k (by omega) ++
        [scalarData ((canonicalFirstBasis n w) ⟨k, hk⟩),
         scalarData ((0 : CoeffVector n w) ⟨k, hk⟩)] := by
  simp only [zeroOutPrefix, orderedPairsPrefix, List.flatMap_append,
    List.flatMap_singleton]

/-- Zero-emission loop: from `pcZeroHead` with output address `2k`, emit the
remaining canonical zero pairs by indexed stores (no loads, no reads of the
output), reaching `pcZeroDone` halted with the zero exit status. -/
theorem ramZeroLoop {n w : ℕ} (hw : 1 ≤ w) :
    ∀ (r k : ℕ) (hk : k + r = n) (x : RamState n w),
      x.pc = pcZeroHead → x.st = RamStatus.running →
      x.ctrl rAddr = 2 * k → x.ctrl rTmp = 2 * n → x.ctrl rN = n →
      x.ctrl rW = w → x.ctrl rOne = 1 →
      x.data dOut = (if k = 0 then BitVec.ofNat w 1 else BitVec.ofNat w 0) →
      x.data dZero = BitVec.ofNat w 0 →
      x.output = zeroOutPrefix n w k (by omega) → CtrlBounded x →
      ∃ (steps : ℕ) (y : RamState n w),
        steps ≤ 9 * r + 3 ∧ runStepsAt ramInstrAt steps x = y ∧
        y.pc = pcZeroDone ∧ y.st = RamStatus.exitZero ∧
        y.output = zeroScalarPairs n w ∧
        y.ctrl rE = x.ctrl rE ∧ y.ctrl rN = x.ctrl rN ∧
        y.ctrl rW = x.ctrl rW ∧ y.input = x.input ∧ CtrlBounded y ∧
        loadAddrsAt ramInstrAt steps x = [] ∧
        storeAddrsAt ramInstrAt steps x = List.range' (2 * k) (2 * r) ∧
        ∀ t, t < steps →
          (runStepsAt ramInstrAt t x).st = RamStatus.running := by
  classical
  intro r
  induction r with
  | zero =>
      intro k hk x hpcx hrunx hxAddr hxTmp hxN hxW hxOne hxOut hxZero hxout hbd
      have hk_eq : n = k := by omega
      subst hk_eq
      set x1 : RamState n w := { x with pc := 44, ctrl := Function.update x.ctrl rCond (if x.ctrl rAddr = x.ctrl rTmp then 1 else 0) } with hsx1
      set x2 : RamState n w := { x1 with pc := 53 } with hsx2
      set x3 : RamState n w := { x2 with st := RamStatus.exitZero } with hsx3
      have hrun1 : x1.st = RamStatus.running := hrunx
      have hrun2 : x2.st = RamStatus.running := hrunx
      have e1 : stepAt ramInstrAt x = x1 := by
        rw [hsx1, stepAt_cmpEQC hrunx (by rw [hpcx]; rfl), hpcx]
        rfl
      have hc1 : x1.ctrl rCond = 1 := by
        rw [hsx1]
        simp only [Function.update_self]
        exact ite_eq_left (by rw [hxAddr, hxTmp])
      have e2 : stepAt ramInstrAt x1 = x2 := by
        rw [hsx2, stepAt_jumpIfC hrun1 (by rw [hsx1]; rfl),
          ite_eq_left (show x1.ctrl rCond ≠ 0 by omega)]
      have e3 : stepAt ramInstrAt x2 = x3 := by
        rw [hsx3, stepAt_haltZ hrun2 (by rw [hsx2]; rfl)]
      have hb1 : CtrlBounded x1 := by
        rw [← e1]
        exact stepAt_ctrlBounded hbd hrunx
      have hb2 : CtrlBounded x2 := by
        rw [← e2]
        exact stepAt_ctrlBounded hb1 hrun1
      have hb3 : CtrlBounded x3 := by
        rw [← e3]
        exact stepAt_ctrlBounded hb2 hrun2
      have hloads : loadAddrsAt ramInstrAt 3 x = [] := by
        apply loadAddrsAt_eq_nil
        intro t ht d ca
        have r1 : runStepsAt ramInstrAt 1 x = x1 := e1
        have r2 : runStepsAt ramInstrAt 2 x = x2 := by
          rw [runStepsAt_succ, e1]
          exact e2
        interval_cases t
        · intro hh
          change ramInstrAt x.pc = .loadD d ca at hh
          rw [hpcx] at hh
          rw [show ramInstrAt pcZeroHead = .cmpEQC rCond rAddr rTmp
            from rfl] at hh
          cases hh
        · rw [r1]
          intro hh
          rw [show ramInstrAt x1.pc = .jumpIfC rCond 53 from by
            rw [hsx1]; rfl] at hh
          cases hh
        · rw [r2]
          intro hh
          rw [show ramInstrAt x2.pc = .haltZ from by
            rw [hsx2]; rfl] at hh
          cases hh
      have r1 : runStepsAt ramInstrAt 1 x = x1 := e1
      have r2 : runStepsAt ramInstrAt 2 x = x2 := by
        rw [runStepsAt_succ, e1]
        exact e2
      have hstores3 : storeAddrsAt ramInstrAt 3 x =
          List.range' (2 * n) (2 * 0) := by
        have hnil : storeAddrsAt ramInstrAt 3 x = [] := by
          apply storeAddrsAt_eq_nil
          intro t ht ca ds
          interval_cases t
          · intro hh
            change ramInstrAt x.pc = .storeD ca ds at hh
            rw [hpcx] at hh
            rw [show ramInstrAt pcZeroHead = .cmpEQC rCond rAddr rTmp
              from rfl] at hh
            cases hh
          · rw [r1]
            intro hh
            rw [show ramInstrAt x1.pc = .jumpIfC rCond 53 from by
              rw [hsx1]; rfl] at hh
            cases hh
          · rw [r2]
            intro hh
            rw [show ramInstrAt x2.pc = .haltZ from by
              rw [hsx2]; rfl] at hh
            cases hh
        exact hnil
      have hmin3 : ∀ t, t < 3 →
          (runStepsAt ramInstrAt t x).st = RamStatus.running := by
        intro t ht
        interval_cases t
        · exact hrunx
        · rw [r1]
          exact hrunx
        · rw [r2]
          exact hrunx
      refine ⟨3, x3, by simp, ?_, rfl, rfl, ?_, rfl, ?_, ?_, rfl, hb3,
        hloads, hstores3, hmin3⟩
      · rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_zero]
      · exact hxout
      · show x.ctrl rN = x.ctrl rN
        rfl
      · show x.ctrl rW = x.ctrl rW
        rfl
  | succ r ih =>
      intro k hk x hpcx hrunx hxAddr hxTmp hxN hxW hxOne hxOut hxZero hxout hbd
      have hklt : k < n := by omega
      set x1 : RamState n w := { x with pc := 44, ctrl := Function.update x.ctrl rCond (if x.ctrl rAddr = x.ctrl rTmp then 1 else 0) } with hsx1
      set x2 : RamState n w := { x1 with pc := 45 } with hsx2
      set x3 : RamState n w := { x2 with pc := 46, output := x2.output ++ [x2.data dOut] } with hsx3
      set x4 : RamState n w := { x3 with pc := 47, ctrl := Function.update x3.ctrl rDiff (x3.ctrl rAddr + x3.ctrl rOne) } with hsx4
      set x5 : RamState n w := { x4 with pc := 48, output := x4.output ++ [x4.data dZero] } with hsx5
      set x6 : RamState n w := { x5 with pc := 49, data := Function.update x5.data dOut (BitVec.ofNat w 0) } with hsx6
      set x7 : RamState n w := { x6 with pc := 50, ctrl := Function.update x6.ctrl rAddr (x6.ctrl rAddr + x6.ctrl rOne) } with hsx7
      set x8 : RamState n w := { x7 with pc := 51, ctrl := Function.update x7.ctrl rAddr (x7.ctrl rAddr + x7.ctrl rOne) } with hsx8
      set x9 : RamState n w := { x8 with pc := 43 } with hsx9
      have hrun1 : x1.st = RamStatus.running := hrunx
      have hrun2 : x2.st = RamStatus.running := hrunx
      have hrun3 : x3.st = RamStatus.running := hrunx
      have hrun4 : x4.st = RamStatus.running := hrunx
      have hrun5 : x5.st = RamStatus.running := hrunx
      have hrun6 : x6.st = RamStatus.running := hrunx
      have hrun7 : x7.st = RamStatus.running := hrunx
      have hrun8 : x8.st = RamStatus.running := hrunx
      have hrun9 : x9.st = RamStatus.running := hrunx
      have hx1Addr : x1.ctrl rAddr = 2 * k := by
        show x.ctrl rAddr = 2 * k
        exact hxAddr
      have hx1Tmp : x1.ctrl rTmp = 2 * n := by
        show x.ctrl rTmp = 2 * n
        exact hxTmp
      have e1 : stepAt ramInstrAt x = x1 := by
        rw [hsx1, stepAt_cmpEQC hrunx (by rw [hpcx]; rfl), hpcx]
        rfl
      have hc1 : x1.ctrl rCond = 0 := by
        rw [hsx1]
        simp only [Function.update_self]
        exact ite_eq_right (by
          show ¬ (x.ctrl rAddr = x.ctrl rTmp)
          rw [hxAddr, hxTmp]
          omega)
      have e2 : stepAt ramInstrAt x1 = x2 := by
        rw [hsx2, stepAt_jumpIfC hrun1 (by rw [hsx1]; rfl),
          ite_eq_right (show ¬ x1.ctrl rCond ≠ 0 by omega)]
      have hx1One : x1.ctrl rOne = x.ctrl rOne := rfl
      have hside3 : x2.ctrl rAddr = x2.output.length := by
        show x.ctrl rAddr = x.output.length
        rw [hxAddr, hxout, zeroOutPrefix_length]
      have e3 : stepAt ramInstrAt x2 = x3 :=
        stepAt_storeD_append hrun2 (by rw [hsx2]; rfl) hside3
      have hvOut1 : x2.data dOut =
          scalarData ((canonicalFirstBasis n w) ⟨k, hklt⟩) := by
        have hx2Out : x2.data dOut = x.data dOut := rfl
        rw [hx2Out, hxOut]
        by_cases hk0 : k = 0
        · subst hk0
          simp [scalarData_one hw, canonicalFirstBasis]
        · rw [ite_eq_right hk0]
          simp [canonicalFirstBasis, hk0, scalarData_zero]
      have hx3out : x3.output = zeroOutPrefix n w k (by omega) ++
          [scalarData ((canonicalFirstBasis n w) ⟨k, hklt⟩)] := by
        show x.output ++ [x2.data dOut] = _
        rw [hxout, hvOut1]
      have hx4Diff : x4.ctrl rDiff = 2 * k + 1 := by
        rw [hsx4]
        simp only [Function.update_self]
        show x.ctrl rAddr + x.ctrl rOne = 2 * k + 1
        rw [hxAddr, hxOne]
      have e4 : stepAt ramInstrAt x3 = x4 := by
        rw [hsx4, stepAt_addC hrun3 (by rw [hsx3]; rfl) (by
          show x.ctrl rAddr + x.ctrl rOne < ctrlBound n w
          rw [hxAddr, hxOne]
          exact lt_ctrlBound_of_le_two_mul (by omega))]
      have e5 : stepAt ramInstrAt x4 = x5 := by
        rw [hsx5, stepAt_storeD_append hrun4 (by rw [hsx4]; rfl) (by
          rw [hx4Diff]
          show 2 * k + 1 = x3.output.length
          rw [hx3out, List.length_append, zeroOutPrefix_length]
          simp)]
      have hx5out : x5.output = zeroOutPrefix n w (k + 1) (by omega) := by
        show x3.output ++ [x4.data dZero] = zeroOutPrefix n w (k + 1) (by omega)
        rw [hx3out]
        have hz5 : x4.data dZero =
            scalarData ((0 : CoeffVector n w) ⟨k, hklt⟩) := by
          show x.data dZero = scalarData ((0 : CoeffVector n w) ⟨k, hklt⟩)
          rw [hxZero]
          simp [scalarData_zero]
        rw [hz5, zeroOutPrefix_succ_append hklt]
        simp [List.append_assoc]
      have e6 : stepAt ramInstrAt x5 = x6 :=
        stepAt_constD hrun5 (by rw [hsx5]; rfl)
      have hv7 : x7.ctrl rAddr = 2 * k + 1 := by
        rw [hsx7]
        simp only [Function.update_self]
        show x.ctrl rAddr + x.ctrl rOne = 2 * k + 1
        rw [hxAddr, hxOne]
      have e7 : stepAt ramInstrAt x6 = x7 := by
        rw [hsx7, stepAt_addC hrun6 (by rw [hsx6]; rfl) (by
          show x.ctrl rAddr + x.ctrl rOne < ctrlBound n w
          rw [hxAddr, hxOne]
          exact lt_ctrlBound_of_le_two_mul (by omega))]
      have hv8 : x8.ctrl rAddr = 2 * (k + 1) := by
        rw [hsx8]
        simp only [Function.update_self]
        rw [hv7, show x7.ctrl rOne = 1 from hxOne]
        omega
      have e8 : stepAt ramInstrAt x7 = x8 := by
        rw [hsx8, stepAt_addC hrun7 (by rw [hsx7]; rfl) (by
          rw [hv7, show x7.ctrl rOne = 1 from hxOne]
          exact lt_ctrlBound_of_le_two_mul (by omega))]
      have e9 : stepAt ramInstrAt x8 = x9 :=
        stepAt_jump hrun8 (by rw [hsx8]; rfl)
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
      have hb9 : CtrlBounded x9 := by
        rw [← e9]
        exact stepAt_ctrlBounded hb8 hrun8
      have hfin9 : runStepsAt ramInstrAt 9 x = x9 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
          runStepsAt_succ, e7, runStepsAt_succ, e8, runStepsAt_succ, e9,
          runStepsAt_zero]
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
      have hstores9 : storeAddrsAt ramInstrAt 9 x = [2 * k, 2 * k + 1] := by
        have hf0 : ramInstrAt x.pc = .cmpEQC rCond rAddr rTmp := by
          rw [hpcx]; rfl
        have hf1 : ramInstrAt x1.pc = .jumpIfC rCond 53 := by
          rw [hsx1]; rfl
        have hf2 : ramInstrAt x2.pc = .storeD rAddr dOut := by
          rw [hsx2]; rfl
        have hf3 : ramInstrAt x3.pc = .addC rDiff rAddr rOne := by
          rw [hsx3]; rfl
        have hf4 : ramInstrAt x4.pc = .storeD rDiff dZero := by
          rw [hsx4]; rfl
        have hf5 : ramInstrAt x5.pc = .constD dOut 0 := by
          rw [hsx5]; rfl
        have hf6 : ramInstrAt x6.pc = .addC rAddr rAddr rOne := by
          rw [hsx6]; rfl
        have hf7 : ramInstrAt x7.pc = .addC rAddr rAddr rOne := by
          rw [hsx7]; rfl
        have hf8 : ramInstrAt x8.pc = .jump 43 := by
          rw [hsx8]; rfl
        have hx2Addr : x2.ctrl rAddr = 2 * k := hxAddr
        rw [storeAddrsAt_succ, e1, storeAddrsAt_succ, e2, storeAddrsAt_succ, e3,
          storeAddrsAt_succ, e4, storeAddrsAt_succ, e5, storeAddrsAt_succ, e6,
          storeAddrsAt_succ, e7, storeAddrsAt_succ, e8, storeAddrsAt_succ, e9]
        simp only [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hrunx, hrun1,
          hrun2, hrun3, hrun4, hrun5, hrun6, hrun7, hrun8]
        simp [storeAddrsAt, hx2Addr, hx4Diff]
      have hloads9 : loadAddrsAt ramInstrAt 9 x = [] := by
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
        interval_cases t
        · intro hh
          change ramInstrAt x.pc = .loadD d ca at hh
          rw [hpcx] at hh
          rw [show ramInstrAt pcZeroHead = .cmpEQC rCond rAddr rTmp
            from rfl] at hh
          cases hh
        · rw [r1]
          intro hh
          rw [show ramInstrAt x1.pc = .jumpIfC rCond 53 from by
            rw [hsx1]; rfl] at hh
          cases hh
        · rw [r2]
          intro hh
          rw [show ramInstrAt x2.pc = .storeD rAddr dOut from by
            rw [hsx2]; rfl] at hh
          cases hh
        · rw [r3]
          intro hh
          rw [show ramInstrAt x3.pc = .addC rDiff rAddr rOne from by
            rw [hsx3]; rfl] at hh
          cases hh
        · rw [r4]
          intro hh
          rw [show ramInstrAt x4.pc = .storeD rDiff dZero from by
            rw [hsx4]; rfl] at hh
          cases hh
        · rw [r5]
          intro hh
          rw [show ramInstrAt x5.pc = .constD dOut 0 from by
            rw [hsx5]; rfl] at hh
          cases hh
        · rw [r6]
          intro hh
          rw [show ramInstrAt x6.pc = .addC rAddr rAddr rOne from by
            rw [hsx6]; rfl] at hh
          cases hh
        · rw [r7]
          intro hh
          rw [show ramInstrAt x7.pc = .addC rAddr rAddr rOne from by
            rw [hsx7]; rfl] at hh
          cases hh
        · rw [r8]
          intro hh
          rw [show ramInstrAt x8.pc = .jump 43 from by
            rw [hsx8]; rfl] at hh
          cases hh
      obtain ⟨steps2, y, hle2, hy1, hypc, hyst, hyout, hyE, hyN, hyW,
        hyinput, hybd, hyloads, hyStoresL, hyMinL⟩ :=
        ih (k + 1) (by omega) x9 rfl hrun9 hv8
          (show x9.ctrl rTmp = 2 * n from hxTmp)
          (show x9.ctrl rN = n from hxN) (show x9.ctrl rW = w from hxW)
          (show x9.ctrl rOne = 1 from hxOne)
          (by
            rw [show x9.data dOut = BitVec.ofNat w 0 from by
              show x6.data dOut = BitVec.ofNat w 0
              rw [hsx6]
              simp [Function.update_self], ite_eq_right (by omega)])
          (show x9.data dZero = BitVec.ofNat w 0 from hxZero)
          (show x9.output = zeroOutPrefix n w (k + 1) (by omega) from hx5out)
          hb9
      have hstoresSucc : storeAddrsAt ramInstrAt (9 + steps2) x =
          List.range' (2 * k) (2 * (r + 1)) := by
        rw [storeAddrsAt_add, hfin9, hstores9, hyStoresL,
          show 2 * (r + 1) = (2 * r + 1) + 1 by omega, List.range'_succ,
          List.range'_succ]
        rfl
      have hminSucc : ∀ t, t < 9 + steps2 →
          (runStepsAt ramInstrAt t x).st = RamStatus.running := by
        intro t ht
        by_cases ht9 : t < 9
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
        · rw [show t = 9 + (t - 9) by omega, runStepsAt_add, hfin9]
          exact hyMinL (t - 9) (by omega)
      refine ⟨9 + steps2, y, by omega, ?_, hypc, hyst, hyout, hyE, hyN, hyW,
        hyinput, hybd, ?_, hstoresSucc, hminSucc⟩
      · rw [runStepsAt_add, hfin9]
        exact hy1
      · rw [loadAddrsAt_add, hfin9, hloads9, hyloads]
        rfl




/-- Dispatch at `pcDispatch`: compares `rE` with `w`. The zero exit emits
the canonical zero-form pairs and halts; the active exit returns
`rM = w - rE` with the input untouched and no writes. At most `9n + 7`
steps, no loads. -/
theorem ramDispatch_correct {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (x : RamState n w)
    (hrun : x.st = RamStatus.running) (hpc : x.pc = pcDispatch)
    (hxE_le : x.ctrl rE ≤ x.ctrl rW) (hxW : x.ctrl rW = w)
    (hxN : x.ctrl rN = n) (hxOne : x.ctrl rOne = 1)
    (hxAddr : x.ctrl rAddr = 0)
    (hxDOne : x.data dOne = BitVec.ofNat w 1)
    (hxDZero : x.data dZero = BitVec.ofNat w 0)
    (hxout : x.output = []) (hbd : CtrlBounded x) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 9 * n + 7 ∧ runStepsAt ramInstrAt steps x = y ∧
      ((x.ctrl rE = w → y.st = RamStatus.exitZero ∧
        y.output = zeroScalarPairs n w ∧ y.ctrl rE = w ∧ y.pc = pcZeroDone ∧
        storeAddrsAt ramInstrAt steps x = List.range (2 * n)) ∧
       (x.ctrl rE ≠ w → y.st = RamStatus.exitActive ∧
        y.ctrl rM = w - x.ctrl rE ∧ y.ctrl rE = x.ctrl rE ∧
        y.ctrl rOne = x.ctrl rOne ∧ y.data dZero = x.data dZero ∧
        y.data dOne = x.data dOne ∧
        y.output = [] ∧ y.pc = pcActiveHalt ∧
        storeAddrsAt ramInstrAt steps x = [])) ∧
      y.ctrl rN = n ∧ y.ctrl rW = w ∧ y.input = x.input ∧
      CtrlBounded y ∧ loadAddrsAt ramInstrAt steps x = [] ∧
      ∀ t, t < steps → (runStepsAt ramInstrAt t x).st = RamStatus.running := by
  classical
  set x1 : RamState n w := { x with pc := 38, ctrl := Function.update x.ctrl rCond (if x.ctrl rE = x.ctrl rW then 1 else 0) } with hsx1
  have hrun1 : x1.st = RamStatus.running := hrun
  have e1 : stepAt ramInstrAt x = x1 := by
    rw [hsx1, stepAt_cmpEQC hrun (by rw [hpc]; rfl), hpc]
    rfl
  have hb1 : CtrlBounded x1 := by
    rw [← e1]
    exact stepAt_ctrlBounded hbd hrun
  by_cases he : x.ctrl rE = w
  · -- Zero exit: jump to 41, entry segment, zero loop.
    set x2 : RamState n w := { x1 with pc := 41 } with hsx2
    set x3 : RamState n w := { x2 with pc := 42, data := Function.update x2.data dOut (x2.data dOne) } with hsx3
    set x4 : RamState n w := { x3 with pc := 43, ctrl := Function.update x3.ctrl rTmp (x3.ctrl rN + x3.ctrl rN) } with hsx4
    have hrun2 : x2.st = RamStatus.running := hrun
    have hrun3 : x3.st = RamStatus.running := hrun
    have hrun4 : x4.st = RamStatus.running := hrun
    have hc1 : x1.ctrl rCond = 1 := by
      rw [hsx1]
      simp only [Function.update_self]
      exact ite_eq_left (by rw [he, hxW])
    have e2 : stepAt ramInstrAt x1 = x2 := by
      rw [hsx2, stepAt_jumpIfC hrun1 (by rw [hsx1]; rfl),
        ite_eq_left (show x1.ctrl rCond ≠ 0 by omega)]
    have e3 : stepAt ramInstrAt x2 = x3 :=
      stepAt_movD hrun2 (by rw [hsx2]; rfl)
    have e4 : stepAt ramInstrAt x3 = x4 := by
      rw [hsx4, stepAt_addC hrun3 (by rw [hsx3]; rfl) (by
        show x.ctrl rN + x.ctrl rN < ctrlBound n w
        rw [hxN]
        exact lt_ctrlBound_of_le_two_mul (by omega))]
    have hb2 : CtrlBounded x2 := by
      rw [← e2]
      exact stepAt_ctrlBounded hb1 hrun1
    have hb3 : CtrlBounded x3 := by
      rw [← e3]
      exact stepAt_ctrlBounded hb2 hrun2
    have hb4 : CtrlBounded x4 := by
      rw [← e4]
      exact stepAt_ctrlBounded hb3 hrun3
    have hfin4 : runStepsAt ramInstrAt 4 x = x4 := by
      rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
        runStepsAt_succ, e4, runStepsAt_zero]
    have hinitloads : loadAddrsAt ramInstrAt 4 x = [] := by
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
        rw [show ramInstrAt pcDispatch = .cmpEQC rCond rE rW from rfl] at hh
        cases hh
      · rw [r1]
        intro hh
        rw [show ramInstrAt x1.pc = .jumpIfC rCond 41 from by
          rw [hsx1]; rfl] at hh
        cases hh
      · rw [r2]
        intro hh
        rw [show ramInstrAt x2.pc = .movD dOut dOne from by
          rw [hsx2]; rfl] at hh
        cases hh
      · rw [r3]
        intro hh
        rw [show ramInstrAt x3.pc = .addC rTmp rN rN from by
          rw [hsx3]; rfl] at hh
        cases hh
    obtain ⟨steps2, y, hle2, hy1, hypc, hyst, hyout, hyE, hyN, hyW,
      hyinput, hybd, hyloads, hyStoresL, hyMinL⟩ :=
      ramZeroLoop hw n 0 (by omega) x4 rfl hrun4
        (show x4.ctrl rAddr = 2 * 0 from hxAddr)
        (by
          rw [hsx4]
          simp only [Function.update_self]
          show x.ctrl rN + x.ctrl rN = 2 * n
          rw [hxN]
          omega)
        (show x4.ctrl rN = n from hxN) (show x4.ctrl rW = w from hxW)
        (show x4.ctrl rOne = 1 from hxOne)
        (by
          show x3.data dOut = BitVec.ofNat w 1
          rw [hsx3]
          simp only [Function.update_self]
          show x.data dOne = BitVec.ofNat w 1
          exact hxDOne)
        (show x4.data dZero = BitVec.ofNat w 0 from hxDZero)
        (show x4.output = zeroOutPrefix n w 0 (by omega) from hxout) hb4
    have q1 : runStepsAt ramInstrAt 1 x = x1 := e1
    have q2 : runStepsAt ramInstrAt 2 x = x2 := by
      rw [runStepsAt_succ, e1]
      exact e2
    have q3 : runStepsAt ramInstrAt 3 x = x3 := by
      rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
      exact e3
    have hinitStores4 : storeAddrsAt ramInstrAt 4 x = [] := by
      apply storeAddrsAt_eq_nil
      intro t ht ca ds
      interval_cases t
      · intro hh
        change ramInstrAt x.pc = .storeD ca ds at hh
        rw [hpc] at hh
        rw [show ramInstrAt pcDispatch = .cmpEQC rCond rE rW from rfl] at hh
        cases hh
      · rw [q1]
        intro hh
        rw [show ramInstrAt x1.pc = .jumpIfC rCond 41 from by
          rw [hsx1]; rfl] at hh
        cases hh
      · rw [q2]
        intro hh
        rw [show ramInstrAt x2.pc = .movD dOut dOne from by
          rw [hsx2]; rfl] at hh
        cases hh
      · rw [q3]
        intro hh
        rw [show ramInstrAt x3.pc = .addC rTmp rN rN from by
          rw [hsx3]; rfl] at hh
        cases hh
    have hstoresZ : storeAddrsAt ramInstrAt (4 + steps2) x =
        List.range (2 * n) := by
      rw [storeAddrsAt_add, hfin4, hinitStores4, hyStoresL,
        List.range_eq_range']
      rfl
    have hminZ : ∀ t, t < 4 + steps2 →
        (runStepsAt ramInstrAt t x).st = RamStatus.running := by
      intro t ht
      by_cases ht4 : t < 4
      · interval_cases t
        · exact hrun
        · rw [q1]
          exact hrun
        · rw [q2]
          exact hrun
        · rw [q3]
          exact hrun
      · rw [show t = 4 + (t - 4) by omega, runStepsAt_add, hfin4]
        exact hyMinL (t - 4) (by omega)
    refine ⟨4 + steps2, y, by omega, ?_,
      ⟨fun _ => ⟨hyst, hyout, ?_, hypc, ?_⟩, fun hne => absurd he hne⟩,
      hyN.trans (show x4.ctrl rN = n from hxN),
      hyW.trans (show x4.ctrl rW = w from hxW), hyinput, hybd, ?_, hminZ⟩
    · rw [runStepsAt_add, hfin4]
      exact hy1
    · rw [hyE]
      show x.ctrl rE = w
      exact he
    · exact hstoresZ
    · rw [loadAddrsAt_add, hfin4, hinitloads, hyloads]
      rfl
  · -- Active exit: m := w - e, halt. Four steps.
    set x2 : RamState n w := { x1 with pc := 39 } with hsx2
    set x3 : RamState n w := { x2 with pc := 40, ctrl := Function.update x2.ctrl rM (x2.ctrl rW - x2.ctrl rE) } with hsx3
    set x4 : RamState n w := { x3 with st := RamStatus.exitActive } with hsx4
    have hrun2 : x2.st = RamStatus.running := hrun
    have hrun3 : x3.st = RamStatus.running := hrun
    have hrun4 : x4.st = RamStatus.exitActive := rfl
    have hc1 : x1.ctrl rCond = 0 := by
      rw [hsx1]
      simp only [Function.update_self]
      exact ite_eq_right (by rw [hxW]; exact he)
    have e2 : stepAt ramInstrAt x1 = x2 := by
      rw [hsx2, stepAt_jumpIfC hrun1 (by rw [hsx1]; rfl),
        ite_eq_right (show ¬ x1.ctrl rCond ≠ 0 by omega)]
    have e3 : stepAt ramInstrAt x2 = x3 :=
      stepAt_subC hrun2 (by rw [hsx2]; rfl) (by
        show x.ctrl rE ≤ x.ctrl rW
        exact hxE_le)
    have e4 : stepAt ramInstrAt x3 = x4 := by
      rw [hsx4, stepAt_haltA hrun3 (by rw [hsx3]; rfl)]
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
        rw [show ramInstrAt pcDispatch = .cmpEQC rCond rE rW from rfl] at hh
        cases hh
      · rw [r1]
        intro hh
        rw [show ramInstrAt x1.pc = .jumpIfC rCond 41 from by
          rw [hsx1]; rfl] at hh
        cases hh
      · rw [r2]
        intro hh
        rw [show ramInstrAt x2.pc = .subC rM rW rE from by
          rw [hsx2]; rfl] at hh
        cases hh
      · rw [r3]
        intro hh
        rw [show ramInstrAt x3.pc = .haltA from by
          rw [hsx3]; rfl] at hh
        cases hh
    have q1 : runStepsAt ramInstrAt 1 x = x1 := e1
    have q2 : runStepsAt ramInstrAt 2 x = x2 := by
      rw [runStepsAt_succ, e1]
      exact e2
    have q3 : runStepsAt ramInstrAt 3 x = x3 := by
      rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
      exact e3
    have hstores4a : storeAddrsAt ramInstrAt 4 x = [] := by
      apply storeAddrsAt_eq_nil
      intro t ht ca ds
      interval_cases t
      · intro hh
        change ramInstrAt x.pc = .storeD ca ds at hh
        rw [hpc] at hh
        rw [show ramInstrAt pcDispatch = .cmpEQC rCond rE rW from rfl] at hh
        cases hh
      · rw [q1]
        intro hh
        rw [show ramInstrAt x1.pc = .jumpIfC rCond 41 from by
          rw [hsx1]; rfl] at hh
        cases hh
      · rw [q2]
        intro hh
        rw [show ramInstrAt x2.pc = .subC rM rW rE from by
          rw [hsx2]; rfl] at hh
        cases hh
      · rw [q3]
        intro hh
        rw [show ramInstrAt x3.pc = .haltA from by
          rw [hsx3]; rfl] at hh
        cases hh
    have hmin4a : ∀ t, t < 4 →
        (runStepsAt ramInstrAt t x).st = RamStatus.running := by
      intro t ht
      interval_cases t
      · exact hrun
      · rw [q1]
        exact hrun
      · rw [q2]
        exact hrun
      · rw [q3]
        exact hrun
    refine ⟨4, x4, by omega, ?_,
      ⟨fun heq => absurd heq he,
        fun _ => ⟨rfl, ?_, rfl, rfl, rfl, rfl, hxout, rfl, ?_⟩⟩, ?_, ?_,
      ?_, hb4, hloads, hmin4a⟩
    · rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
        runStepsAt_succ, e4, runStepsAt_zero]
    · show x.ctrl rW - x.ctrl rE = w - x.ctrl rE
      rw [hxW]
    · exact hstores4a
    · show x.ctrl rN = n
      exact hxN
    · show x.ctrl rW = w
      exact hxW
    · show x.input = x.input
      rfl


end Dyadic.RamFinish
