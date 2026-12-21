module

public import Dyadic.RankOne.RamAddressing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Dyadic.RamScan

open Dyadic.RankOne

/-- One OR step of the row fold, as a total function on column indices. -/
def rowStepFn {n w : ℕ} (Q : FormalQuadraticForm n w) (i : Fin n) (acc : ℕ)
    (t : ℕ) : ℕ :=
  if h : t < n then acc ||| (Q s(i, ⟨t, h⟩)).val else acc

theorem rowStepFn_eq {n w : ℕ} (Q : FormalQuadraticForm n w) (i : Fin n)
    (acc : ℕ) {t : ℕ} (ht : t < n) :
    rowStepFn Q i acc t = acc ||| (Q s(i, ⟨t, ht⟩)).val := by
  unfold rowStepFn
  rw [dite_eq_left ht]

theorem triangular_lt_ctrlBound (n w : ℕ) :
    triangular n < ctrlBound n w := by
  apply lt_ctrlBound_of_le_sq
  exact le_trans (triangular_le_sq n)
    (by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))

/-- The row loop is the fold of `rowStepFn` over the remaining columns. -/
theorem triangleRowLoop_foldl_range' {n w : ℕ} (Q : FormalQuadraticForm n w)
    (i : Fin n) :
    ∀ (d j : ℕ) (h : j + d = n) (acc : ℕ),
      (List.range' j d).foldl (rowStepFn Q i) acc =
        triangleRowLoop (fun a i' j' => a ||| (Q s(i', j')).val) i d j h acc := by
  intro d
  induction d with
  | zero => intro j h acc; simp [triangleRowLoop]
  | succ d ih =>
      intro j h acc
      have hj : j < n := by omega
      rw [List.range'_succ, List.foldl_cons, rowStepFn_eq Q i acc hj]
      have hstep : triangleRowLoop (fun a i' j' => a ||| (Q s(i', j')).val)
            i (d + 1) j h acc =
          triangleRowLoop (fun a i' j' => a ||| (Q s(i', j')).val)
            i d (j + 1) (by omega) (acc ||| (Q s(i, ⟨j, hj⟩)).val) := by
        simp [triangleRowLoop]
      rw [hstep]
      exact ih (j + 1) (by omega) (acc ||| (Q s(i, ⟨j, hj⟩)).val)

/-- Front fold of `k` triangular rows starting at row `start`, allowing
`start + k ≤ n` (unlike `triangleRowsLoop`, whose proof forces equality). -/
def rowsFoldFrom {n : ℕ} {α : Type} (f : α → Fin n → Fin n → α) :
    (k i : ℕ) → i + k ≤ n → α → α
  | 0, _, _, acc => acc
  | k + 1, i, h, acc =>
      rowsFoldFrom f k (i + 1) (by omega) (triangleRow f ⟨i, by omega⟩ acc)

theorem rowsFoldFrom_eq_triangleRowsLoop {n : ℕ} {α : Type}
    (f : α → Fin n → Fin n → α) :
    ∀ (k i : ℕ) (h : i + k = n) (acc : α),
      rowsFoldFrom f k i (by omega) acc = triangleRowsLoop f k i h acc := by
  intro k
  induction k with
  | zero => intro i h acc; simp [rowsFoldFrom, triangleRowsLoop]
  | succ k ih =>
      intro i h acc
      simp only [rowsFoldFrom, triangleRowsLoop]
      exact ih (i + 1) (by omega) (triangleRow f ⟨i, by omega⟩ acc)

/-- Last-row decomposition of `rowsFoldFrom`. -/
theorem rowsFoldFrom_succ_last {n : ℕ} {α : Type}
    (f : α → Fin n → Fin n → α) :
    ∀ (k start : ℕ) (h : start + (k + 1) ≤ n) (acc : α),
      rowsFoldFrom f (k + 1) start h acc =
        triangleRow f ⟨start + k, by omega⟩
          (rowsFoldFrom f k start (by omega) acc) := by
  intro k
  induction k with
  | zero => intro start h acc; rfl
  | succ k ih =>
      intro start h acc
      show rowsFoldFrom f (k + 1) (start + 1) (by omega)
          (triangleRow f ⟨start, by omega⟩ acc) =
        triangleRow f ⟨start + (k + 1), by omega⟩
          (rowsFoldFrom f k (start + 1) (by omega)
            (triangleRow f ⟨start, by omega⟩ acc))
      rw [ih (start + 1) (by omega) (triangleRow f ⟨start, by omega⟩ acc)]
      congr 1
      exact Fin.ext (show (start + 1) + k = start + (k + 1) by omega)



/-- Inner triangular OR loop: from `pcInner` with cursor at column `j` of
row `i`, run `6 * (n - j) + 2` steps to `pcRowDone`, OR-ing exactly the
row's remaining packed cells in order. -/
theorem ramInnerLoop {n w : ℕ} (Q : FormalQuadraticForm n w) (_hn : 1 ≤ n)
    (_hw : 1 ≤ w) :
    ∀ (d i j : ℕ) (hi : i < n) (_hj : j ≤ n) (_hd : d = n - j) (acc0 : ℕ)
      (accB : BitVec w) (x : RamState n w),
      x.pc = pcInner → x.st = RamStatus.running → x.ctrl rI = i →
      x.ctrl rN = n → x.ctrl rW = w → x.ctrl rOne = 1 →
      x.ctrl rCursor = baseAddr n i + (j - i) →
      x.ctrl rRowEnd = baseAddr n (i + 1) →
      x.data dAcc = accB →
      accB.toNat = (List.range' i (j - i)).foldl (rowStepFn Q ⟨i, hi⟩) acc0 →
      x.input = packedInput Q → x.output = [] → CtrlBounded x → i ≤ j →
      ∃ (y : RamState n w) (accB' : BitVec w),
        runStepsAt ramInstrAt (6 * d + 2) x = y ∧ y.pc = pcRowDone ∧
        y.st = RamStatus.running ∧
        y.ctrl rCursor = baseAddr n (i + 1) ∧
        y.ctrl rRowEnd = baseAddr n (i + 1) ∧
        y.ctrl rI = i ∧ y.ctrl rN = n ∧ y.ctrl rW = w ∧ y.ctrl rOne = 1 ∧
        y.data dAcc = accB' ∧
        accB'.toNat = triangleRow (fun a i' j' => a ||| (Q s(i', j')).val)
          ⟨i, hi⟩ acc0 ∧
        y.data dZero = x.data dZero ∧ y.data dOne = x.data dOne ∧
        y.ctrl rAddr = x.ctrl rAddr ∧
        y.input = x.input ∧ y.output = [] ∧ CtrlBounded y ∧
        loadAddrsAt ramInstrAt (6 * d + 2) x =
          List.range' (baseAddr n i + (j - i)) d ∧
        storeAddrsAt ramInstrAt (6 * d + 2) x = [] ∧
        ∀ t, t < 6 * d + 2 →
          (runStepsAt ramInstrAt t x).st = RamStatus.running := by
  intro d i j hi
  induction d generalizing j with
  | zero =>
      intro hj hd acc0 accB x hpcx hrunx hxI hxN hxW hxOne hxCursor hxRowEnd
        hxAcc hAccB hxinput hxout hbd hij
      have hj_eq : n = j := by omega
      subst hj_eq
      have hrowEnd : baseAddr n (i + 1) = baseAddr n i + (n - i) :=
        baseAddr_succ hi
      set x1 : RamState n w := { x with pc := 8, ctrl := Function.update x.ctrl rCond (if x.ctrl rCursor = x.ctrl rRowEnd then 1 else 0) } with hsx1
      set x2 : RamState n w := { x1 with pc := 13 } with hsx2
      have hrun1 : x1.st = RamStatus.running := hrunx
      have hrun2 : x2.st = RamStatus.running := hrunx
      have e1 : stepAt ramInstrAt x = x1 := by
        rw [hsx1, stepAt_cmpEQC hrunx (by rw [hpcx]; rfl), hpcx]
        rfl
      have hc1 : x1.ctrl rCond = 1 := by
        have hcond : x.ctrl rCursor = x.ctrl rRowEnd := by
          rw [hxCursor, hxRowEnd, hrowEnd]
        rw [hsx1]
        simp only [Function.update_self, ite_eq_left hcond]
      have e2 : stepAt ramInstrAt x1 = x2 := by
        rw [hsx2, stepAt_jumpIfC hrun1 (by rw [hsx1]; rfl),
          ite_eq_left (show x1.ctrl rCond ≠ 0 by rw [hc1]; decide)]
      have hb1 : CtrlBounded x1 := by
        rw [← e1]
        exact stepAt_ctrlBounded hbd hrunx
      have hb2 : CtrlBounded x2 := by
        rw [← e2]
        exact stepAt_ctrlBounded hb1 hrun1
      have hloads : loadAddrsAt ramInstrAt (6 * 0 + 2) x =
          List.range' (baseAddr n i + (n - i)) 0 := by
        have hnil : loadAddrsAt ramInstrAt 2 x = [] := by
          apply loadAddrsAt_eq_nil
          intro t ht d ca
          interval_cases t
          · intro hh
            change ramInstrAt x.pc = .loadD d ca at hh
            rw [hpcx] at hh
            rw [show ramInstrAt pcInner = .cmpEQC rCond rCursor rRowEnd
              from rfl] at hh
            cases hh
          · intro hh
            rw [show runStepsAt ramInstrAt 1 x = x1 from e1] at hh
            rw [show ramInstrAt x1.pc = .jumpIfC rCond 13 from by
              rw [hsx1]; rfl] at hh
            cases hh
        exact hnil
      have hstores2 : storeAddrsAt ramInstrAt (6 * 0 + 2) x = [] := by
        have hnil : storeAddrsAt ramInstrAt 2 x = [] := by
          apply storeAddrsAt_eq_nil
          intro t ht ca ds
          interval_cases t
          · intro hh
            change ramInstrAt x.pc = .storeD ca ds at hh
            rw [hpcx] at hh
            rw [show ramInstrAt pcInner = .cmpEQC rCond rCursor rRowEnd
              from rfl] at hh
            cases hh
          · intro hh
            rw [show runStepsAt ramInstrAt 1 x = x1 from e1] at hh
            rw [show ramInstrAt x1.pc = .jumpIfC rCond 13 from by
              rw [hsx1]; rfl] at hh
            cases hh
        exact hnil
      have hmin2 : ∀ t, t < 6 * 0 + 2 →
          (runStepsAt ramInstrAt t x).st = RamStatus.running := by
        intro t ht
        interval_cases t
        · exact hrunx
        · rw [show runStepsAt ramInstrAt 1 x = x1 from e1]
          exact hrunx
      refine ⟨x2, accB, ?_, rfl, hrunx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl,
        hxout, hb2, hloads, hstores2, hmin2⟩
      · rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_zero]
      · rw [hsx2, hsx1]
        simp [Function.update_of_ne (show rCursor ≠ rCond by decide), hxCursor,
          hrowEnd]
      · rw [hsx2, hsx1]
        simp [Function.update_of_ne (show rRowEnd ≠ rCond by decide), hxRowEnd]
      · rw [hsx2, hsx1]
        simp [Function.update_of_ne (show rI ≠ rCond by decide), hxI]
      · rw [hsx2, hsx1]
        simp [Function.update_of_ne (show rN ≠ rCond by decide), hxN]
      · rw [hsx2, hsx1]
        simp [Function.update_of_ne (show rW ≠ rCond by decide), hxW]
      · rw [hsx2, hsx1]
        simp [Function.update_of_ne (show rOne ≠ rCond by decide), hxOne]
      · exact hxAcc
      · calc accB.toNat = (List.range' i (n - i)).foldl (rowStepFn Q ⟨i, hi⟩) acc0 :=
            hAccB
          _ = triangleRowLoop (fun a i' j' => a ||| (Q s(i', j')).val)
              ⟨i, hi⟩ (n - i) i (by omega) acc0 :=
            triangleRowLoop_foldl_range' Q ⟨i, hi⟩ (n - i) i (by omega) acc0
          _ = triangleRow (fun a i' j' => a ||| (Q s(i', j')).val) ⟨i, hi⟩ acc0 :=
            rfl
  | succ d ih =>
      intro hj hd acc0 accB x hpcx hrunx hxI hxN hxW hxOne hxCursor hxRowEnd
        hxAcc hAccB hxinput hxout hbd hij
      have hjlt : j < n := by omega
      have hrowEndEq : baseAddr n (i + 1) = baseAddr n i + (n - i) :=
        baseAddr_succ hi
      have hlt : x.ctrl rCursor < x.ctrl rRowEnd := by
        rw [hxCursor, hxRowEnd, hrowEndEq]
        omega
      set x1 : RamState n w := { x with pc := 8, ctrl := Function.update x.ctrl rCond (if x.ctrl rCursor = x.ctrl rRowEnd then 1 else 0) } with hsx1
      set x2 : RamState n w := { x1 with pc := 9 } with hsx2
      have hrun1 : x1.st = RamStatus.running := hrunx
      have hrun2 : x2.st = RamStatus.running := hrunx
      have e1 : stepAt ramInstrAt x = x1 := by
        rw [hsx1, stepAt_cmpEQC hrunx (by rw [hpcx]; rfl), hpcx]
        rfl
      have hc1 : x1.ctrl rCond = 0 := by
        rw [hsx1]
        simp only [Function.update_self]
        exact ite_eq_right (by omega)
      have e2 : stepAt ramInstrAt x1 = x2 := by
        rw [hsx2, stepAt_jumpIfC hrun1 (by rw [hsx1]; rfl),
          ite_eq_right (show ¬ x1.ctrl rCond ≠ 0 by rw [hc1]; decide)]
      have haddr : x2.ctrl rCursor < x2.input.length := by
        show x.ctrl rCursor < x.input.length
        rw [hxinput, hxCursor, packedInput_length]
        exact triAddrOfLe_lt hij hjlt
      set x3 : RamState n w := { x2 with pc := 10, data := Function.update x2.data dCell (x2.input[x2.ctrl rCursor]'haddr) } with hsx3
      have hrun3 : x3.st = RamStatus.running := hrunx
      have e3 : stepAt ramInstrAt x2 = x3 :=
        stepAt_loadD hrun2 (by rw [hsx2]; rfl) haddr
      set x4 : RamState n w := { x3 with pc := 11, data := Function.update x3.data dAcc (x3.data dAcc ||| x3.data dCell) } with hsx4
      have hrun4 : x4.st = RamStatus.running := hrunx
      have e4 : stepAt ramInstrAt x3 = x4 :=
        stepAt_orD hrun3 (by rw [hsx3]; rfl)
      have hx4Cursor : x4.ctrl rCursor = baseAddr n i + (j - i) := by
        show x1.ctrl rCursor = baseAddr n i + (j - i)
        rw [hsx1]
        simp only [Function.update_of_ne (show rCursor ≠ rCond by decide)]
        exact hxCursor
      have hx4One : x4.ctrl rOne = 1 := by
        show x1.ctrl rOne = 1
        rw [hsx1]
        simp only [Function.update_of_ne (show rOne ≠ rCond by decide)]
        exact hxOne
      have hbound : x4.ctrl rCursor + x4.ctrl rOne < ctrlBound n w := by
        rw [hx4Cursor, hx4One]
        have hle : baseAddr n i + (j - i) + 1 ≤ triangular n := by
          have h1 : baseAddr n i + (j - i) < baseAddr n (i + 1) := by
            rw [hrowEndEq]
            omega
          have h2 : baseAddr n (i + 1) ≤ triangular n := by
            have := baseAddr_mono (n := n) (i := i + 1) (i' := n) (by omega)
            rwa [baseAddr_self] at this
          omega
        exact lt_of_le_of_lt hle (triangular_lt_ctrlBound n w)
      set x5 : RamState n w := { x4 with pc := 12, ctrl := Function.update x4.ctrl rCursor (x4.ctrl rCursor + x4.ctrl rOne) } with hsx5
      have hrun5 : x5.st = RamStatus.running := hrunx
      have e5 : stepAt ramInstrAt x4 = x5 :=
        stepAt_addC hrun4 (by rw [hsx4]; rfl) hbound
      set x6 : RamState n w := { x5 with pc := 7 } with hsx6
      have hrun6 : x6.st = RamStatus.running := hrunx
      have e6 : stepAt ramInstrAt x5 = x6 :=
        stepAt_jump hrun5 (by rw [hsx5]; rfl)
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
      have hcell : x3.data dCell = coeffData Q s(⟨i, hi⟩, ⟨j, hjlt⟩) := by
        have hget : x2.input[x2.ctrl rCursor]? =
            some (coeffData Q s(⟨i, hi⟩, ⟨j, hjlt⟩)) := by
          rw [show x2.input = packedInput Q from hxinput,
          show x2.ctrl rCursor = triAddrOfLe n i j from hxCursor,
          List.getElem?_eq_getElem (by
            rw [packedInput_length]
            exact triAddrOfLe_lt hij hjlt),
          packedInput_get Q hij hjlt]
        rw [hsx3]
        simp only [Function.update_self]
        exact Option.some.inj (by
          rw [← List.getElem?_eq_getElem haddr, hget])
      have hx3Acc : x3.data dAcc = accB := by
        rw [hsx3]
        simp only [Function.update_of_ne (show dAcc ≠ dCell by decide)]
        exact hxAcc
      have hacc' : (x4.data dAcc).toNat =
          (List.range' i ((j + 1) - i)).foldl (rowStepFn Q ⟨i, hi⟩) acc0 := by
        rw [hsx4]
        simp only [Function.update_self, BitVec.toNat_or, hx3Acc, hcell,
          coeffData_toNat]
        rw [show j + 1 - i = (j - i) + 1 by omega, List.range'_1_concat,
          List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [show i + (j - i) = j by omega, rowStepFn_eq Q ⟨i, hi⟩ _ hjlt, hAccB]
      have hx6Cursor : x6.ctrl rCursor = baseAddr n i + ((j + 1) - i) := by
        show x5.ctrl rCursor = baseAddr n i + ((j + 1) - i)
        rw [hsx5]
        simp only [Function.update_self]
        rw [hx4Cursor, hx4One]
        omega
      have hx6I : x6.ctrl rI = i := by
        show x1.ctrl rI = i
        rw [hsx1]
        simp only [Function.update_of_ne (show rI ≠ rCond by decide)]
        exact hxI
      have hx6N : x6.ctrl rN = n := by
        show x1.ctrl rN = n
        rw [hsx1]
        simp only [Function.update_of_ne (show rN ≠ rCond by decide)]
        exact hxN
      have hx6W : x6.ctrl rW = w := by
        show x1.ctrl rW = w
        rw [hsx1]
        simp only [Function.update_of_ne (show rW ≠ rCond by decide)]
        exact hxW
      have hx6One : x6.ctrl rOne = 1 := by
        show x1.ctrl rOne = 1
        rw [hsx1]
        simp only [Function.update_of_ne (show rOne ≠ rCond by decide)]
        exact hxOne
      have hx6RowEnd : x6.ctrl rRowEnd = baseAddr n (i + 1) := by
        show x1.ctrl rRowEnd = baseAddr n (i + 1)
        rw [hsx1]
        simp only [Function.update_of_ne (show rRowEnd ≠ rCond by decide)]
        exact hxRowEnd
      have hfin6 : runStepsAt ramInstrAt 6 x = x6 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
          runStepsAt_zero]
      have hcell6 : loadAddrsAt ramInstrAt 6 x = [baseAddr n i + (j - i)] := by
        have hf0 : ramInstrAt x.pc = .cmpEQC rCond rCursor rRowEnd := by
          rw [hpcx]; rfl
        have hf1 : ramInstrAt x1.pc = .jumpIfC rCond 13 := by
          rw [hsx1]; rfl
        have hf2 : ramInstrAt x2.pc = .loadD dCell rCursor := by
          rw [hsx2]; rfl
        have hf3 : ramInstrAt x3.pc = .orD dAcc dCell := by
          rw [hsx3]; rfl
        have hf4 : ramInstrAt x4.pc = .addC rCursor rCursor rOne := by
          rw [hsx4]; rfl
        have hf5 : ramInstrAt x5.pc = .jump 7 := by
          rw [hsx5]; rfl
        rw [loadAddrsAt_succ, e1, loadAddrsAt_succ, e2, loadAddrsAt_succ, e3,
          loadAddrsAt_succ, e4, loadAddrsAt_succ, e5, loadAddrsAt_succ, e6]
        simp only [hf0, hf1, hf2, hf3, hf4, hf5, hrunx, hrun1, hrun2, hrun3,
          hrun4, hrun5]
        simp [loadAddrsAt, hxCursor, hsx2, hsx1,
          Function.update_of_ne (show rCursor ≠ rCond by decide)]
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
      have hcell6Stores : storeAddrsAt ramInstrAt 6 x = [] := by
        apply storeAddrsAt_eq_nil
        intro t ht ca ds
        have hf0 : ramInstrAt x.pc = .cmpEQC rCond rCursor rRowEnd := by
          rw [hpcx]; rfl
        have hf1 : ramInstrAt x1.pc = .jumpIfC rCond 13 := by
          rw [hsx1]; rfl
        have hf2 : ramInstrAt x2.pc = .loadD dCell rCursor := by
          rw [hsx2]; rfl
        have hf3 : ramInstrAt x3.pc = .orD dAcc dCell := by
          rw [hsx3]; rfl
        have hf4 : ramInstrAt x4.pc = .addC rCursor rCursor rOne := by
          rw [hsx4]; rfl
        have hf5 : ramInstrAt x5.pc = .jump 7 := by
          rw [hsx5]; rfl
        interval_cases t
        · intro hh
          change ramInstrAt x.pc = .storeD ca ds at hh
          rw [hf0] at hh
          cases hh
        · rw [r1]
          intro hh
          rw [hf1] at hh
          cases hh
        · rw [r2]
          intro hh
          rw [hf2] at hh
          cases hh
        · rw [r3]
          intro hh
          rw [hf3] at hh
          cases hh
        · rw [r4]
          intro hh
          rw [hf4] at hh
          cases hh
        · rw [r5]
          intro hh
          rw [hf5] at hh
          cases hh
      obtain ⟨y, accBf, hy1, hypc, hyst, hycursor, hyrow, hyI, hyN, hyW, hyOne,
        hyAcc, hyAccVal, hyZeroD, hyOneD, hyAddrI, hyinput, hyout, hybd, hyloads, hyStoresI, hyMinI⟩ :=
        ih (j + 1) (by omega) (by omega) acc0 (x4.data dAcc) x6 rfl hrun6
          hx6I hx6N hx6W hx6One hx6Cursor hx6RowEnd rfl hacc' hxinput hxout
          hb6 (by omega)
      have hstoresSucc : storeAddrsAt ramInstrAt (6 * (d + 1) + 2) x = [] := by
        rw [show 6 * (d + 1) + 2 = 6 + (6 * d + 2) by ring, storeAddrsAt_add,
          hfin6, hcell6Stores, hyStoresI]
        rfl
      have hminSucc : ∀ t, t < 6 * (d + 1) + 2 →
          (runStepsAt ramInstrAt t x).st = RamStatus.running := by
        intro t ht
        by_cases ht6 : t < 6
        · interval_cases t
          · exact hrunx
          · rw [r1]
            exact hrunx
          · rw [r2]
            exact hrunx
          · rw [r3]
            exact hrunx
          · rw [r4]
            exact hrunx
          · rw [r5]
            exact hrunx
        · rw [show t = 6 + (t - 6) by omega, runStepsAt_add, hfin6]
          exact hyMinI (t - 6) (by omega)
      refine ⟨y, accBf, ?_, hypc, hyst, hycursor, hyrow, hyI, hyN, hyW, hyOne,
        hyAcc, hyAccVal, hyZeroD, hyOneD, hyAddrI, hyinput, hyout, hybd, ?_,
        hstoresSucc, hminSucc⟩
      · rw [show 6 * (d + 1) + 2 = 6 + (6 * d + 2) by ring, runStepsAt_add,
          hfin6]
        exact hy1
      · rw [show 6 * (d + 1) + 2 = 6 + (6 * d + 2) by ring, loadAddrsAt_add,
          hfin6, hcell6, hyloads, List.range'_succ,
          show baseAddr n i + ((j + 1) - i) = baseAddr n i + (j - i) + 1 by omega]
        rfl




/-- Outer triangular OR loop: from `pcOuter` at row `i`, run the remaining
rows to `pcCtzInit`, OR-ing every packed cell exactly once in order. -/
theorem ramOuterLoop {n w : ℕ} (Q : FormalQuadraticForm n w) (_hn : 1 ≤ n)
    (_hw : 1 ≤ w) :
    ∀ (k i : ℕ) (h : i + k = n) (accB : BitVec w) (x : RamState n w),
      x.pc = pcOuter → x.st = RamStatus.running → x.ctrl rI = i →
      x.ctrl rN = n → x.ctrl rW = w → x.ctrl rOne = 1 →
      x.ctrl rCursor = baseAddr n i → x.data dAcc = accB →
      accB.toNat = rowsFoldFrom
        (fun a i' j' => a ||| (Q s(i', j')).val) i 0 (by omega) 0 →
      x.input = packedInput Q → x.output = [] → CtrlBounded x →
      ∃ (y : RamState n w) (accB' : BitVec w),
        runStepsAt ramInstrAt (9 * k + 6 * triangular k + 2) x = y ∧
        y.pc = pcCtzInit ∧ y.st = RamStatus.running ∧
        y.ctrl rI = n ∧ y.ctrl rCursor = triangular n ∧
        y.ctrl rN = n ∧ y.ctrl rW = w ∧ y.ctrl rOne = 1 ∧
        y.data dAcc = accB' ∧ accB'.toNat = aggregateFormBits Q ∧
        y.data dZero = x.data dZero ∧ y.data dOne = x.data dOne ∧
        y.ctrl rAddr = x.ctrl rAddr ∧
        y.input = x.input ∧ y.output = [] ∧ CtrlBounded y ∧
        loadAddrsAt ramInstrAt (9 * k + 6 * triangular k + 2) x =
          List.range' (baseAddr n i) (triangular k) ∧
        storeAddrsAt ramInstrAt (9 * k + 6 * triangular k + 2) x = [] ∧
        ∀ t, t < 9 * k + 6 * triangular k + 2 →
          (runStepsAt ramInstrAt t x).st = RamStatus.running := by
  intro k
  induction k with
  | zero =>
      intro i h accB x hpcx hrunx hxI hxN hxW hxOne hxCursor hxAcc hAccB
        hxinput hxout hbd
      have hi_eq : n = i := by omega
      subst hi_eq
      set x1 : RamState n w := { x with pc := 3, ctrl := Function.update x.ctrl rCond (if x.ctrl rI = x.ctrl rN then 1 else 0) } with hsx1
      set x2 : RamState n w := { x1 with pc := 15 } with hsx2
      have hrun1 : x1.st = RamStatus.running := hrunx
      have hrun2 : x2.st = RamStatus.running := hrunx
      have e1 : stepAt ramInstrAt x = x1 := by
        rw [hsx1, stepAt_cmpEQC hrunx (by rw [hpcx]; rfl), hpcx]
        rfl
      have hc1 : x1.ctrl rCond = 1 := by
        rw [hsx1]
        simp only [Function.update_self]
        exact ite_eq_left (by rw [hxI, hxN])
      have e2 : stepAt ramInstrAt x1 = x2 := by
        rw [hsx2, stepAt_jumpIfC hrun1 (by rw [hsx1]; rfl),
          ite_eq_left (show x1.ctrl rCond ≠ 0 by rw [hc1]; decide)]
      have hb1 : CtrlBounded x1 := by
        rw [← e1]
        exact stepAt_ctrlBounded hbd hrunx
      have hb2 : CtrlBounded x2 := by
        rw [← e2]
        exact stepAt_ctrlBounded hb1 hrun1
      have hloads : loadAddrsAt ramInstrAt (9 * 0 + 6 * triangular 0 + 2) x =
          List.range' (baseAddr n n) (triangular 0) := by
        have hnil : loadAddrsAt ramInstrAt 2 x = [] := by
          apply loadAddrsAt_eq_nil
          intro t ht d ca
          interval_cases t
          · intro hh
            change ramInstrAt x.pc = .loadD d ca at hh
            rw [hpcx] at hh
            rw [show ramInstrAt pcOuter = .cmpEQC rCond rI rN from rfl] at hh
            cases hh
          · intro hh
            rw [show runStepsAt ramInstrAt 1 x = x1 from e1] at hh
            rw [show ramInstrAt x1.pc = .jumpIfC rCond 15 from by
              rw [hsx1]; rfl] at hh
            cases hh
        exact hnil
      have hstores2 : storeAddrsAt ramInstrAt (9 * 0 + 6 * triangular 0 + 2) x = [] := by
        have hnil : storeAddrsAt ramInstrAt 2 x = [] := by
          apply storeAddrsAt_eq_nil
          intro t ht ca ds
          interval_cases t
          · intro hh
            change ramInstrAt x.pc = .storeD ca ds at hh
            rw [hpcx] at hh
            rw [show ramInstrAt pcOuter = .cmpEQC rCond rI rN from rfl] at hh
            cases hh
          · intro hh
            rw [show runStepsAt ramInstrAt 1 x = x1 from e1] at hh
            rw [show ramInstrAt x1.pc = .jumpIfC rCond 15 from by
              rw [hsx1]; rfl] at hh
            cases hh
        exact hnil
      have hmin2 : ∀ t, t < 9 * 0 + 6 * triangular 0 + 2 →
          (runStepsAt ramInstrAt t x).st = RamStatus.running := by
        intro t ht
        have ht2 : t < 2 := by simpa [triangular] using ht
        interval_cases t
        · exact hrunx
        · rw [show runStepsAt ramInstrAt 1 x = x1 from e1]
          exact hrunx
      refine ⟨x2, accB, ?_, rfl, hrunx, ?_, ?_, ?_, ?_, ?_, hxAcc, ?_, rfl, rfl, rfl,
        rfl, hxout, hb2, hloads, hstores2, hmin2⟩
      · rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
        rfl
      · rw [hsx2, hsx1]
        simp [Function.update_of_ne (show rI ≠ rCond by decide), hxI]
      · rw [hsx2, hsx1]
        simp [Function.update_of_ne (show rCursor ≠ rCond by decide), hxCursor,
          baseAddr_self]
      · rw [hsx2, hsx1]
        simp [Function.update_of_ne (show rN ≠ rCond by decide), hxN]
      · rw [hsx2, hsx1]
        simp [Function.update_of_ne (show rW ≠ rCond by decide), hxW]
      · rw [hsx2, hsx1]
        simp [Function.update_of_ne (show rOne ≠ rCond by decide), hxOne]
      · calc accB.toNat = rowsFoldFrom
              (fun a i' j' => a ||| (Q s(i', j')).val) n 0 (by omega) 0 := hAccB
          _ = triangleRowsLoop (fun a i' j' => a ||| (Q s(i', j')).val)
              n 0 (by omega) 0 :=
            rowsFoldFrom_eq_triangleRowsLoop _ n 0 (by omega) 0
          _ = aggregateFormBits Q := rfl
  | succ k ih =>
      intro i h accB x hpcx hrunx hxI hxN hxW hxOne hxCursor hxAcc hAccB
        hxinput hxout hbd
      have hi : i < n := by omega
      set x1 : RamState n w := { x with pc := 3, ctrl := Function.update x.ctrl rCond (if x.ctrl rI = x.ctrl rN then 1 else 0) } with hsx1
      set x2 : RamState n w := { x1 with pc := 4 } with hsx2
      set x3 : RamState n w := { x2 with pc := 5, ctrl := Function.update x2.ctrl rRowEnd (x2.ctrl rCursor) } with hsx3
      set x4 : RamState n w := { x3 with pc := 6, ctrl := Function.update x3.ctrl rTmp (x3.ctrl rN - x3.ctrl rI) } with hsx4
      set x5 : RamState n w := { x4 with pc := 7, ctrl := Function.update x4.ctrl rRowEnd (x4.ctrl rRowEnd + x4.ctrl rTmp) } with hsx5
      have hrun1 : x1.st = RamStatus.running := hrunx
      have hrun2 : x2.st = RamStatus.running := hrunx
      have hrun3 : x3.st = RamStatus.running := hrunx
      have hrun4 : x4.st = RamStatus.running := hrunx
      have hrun5 : x5.st = RamStatus.running := hrunx
      have e1 : stepAt ramInstrAt x = x1 := by
        rw [hsx1, stepAt_cmpEQC hrunx (by rw [hpcx]; rfl), hpcx]
        rfl
      have hc1 : x1.ctrl rCond = 0 := by
        rw [hsx1]
        simp only [Function.update_self]
        exact ite_eq_right (by rw [hxI, hxN]; omega)
      have e2 : stepAt ramInstrAt x1 = x2 := by
        rw [hsx2, stepAt_jumpIfC hrun1 (by rw [hsx1]; rfl),
          ite_eq_right (show ¬ x1.ctrl rCond ≠ 0 by rw [hc1]; decide)]
      have e3 : stepAt ramInstrAt x2 = x3 :=
        stepAt_movC hrun2 (by rw [hsx2]; rfl)
      have e4 : stepAt ramInstrAt x3 = x4 :=
        stepAt_subC hrun3 (by rw [hsx3]; rfl) (by
          show x.ctrl rI ≤ x.ctrl rN
          rw [hxI, hxN]
          omega)
      have hx4Row : x4.ctrl rRowEnd = baseAddr n i := by
        show x3.ctrl rRowEnd = baseAddr n i
        rw [hsx3]
        simp only [Function.update_self]
        show x.ctrl rCursor = baseAddr n i
        exact hxCursor
      have hx4Tmp : x4.ctrl rTmp = n - i := by
        rw [hsx4]
        simp only [Function.update_self]
        show x.ctrl rN - x.ctrl rI = n - i
        rw [hxN, hxI]
      have e5 : stepAt ramInstrAt x4 = x5 := by
        rw [hsx5, stepAt_addC hrun4 (by rw [hsx4]; rfl) (by
          rw [hx4Row, hx4Tmp, ← baseAddr_succ hi]
          have hle : baseAddr n (i + 1) ≤ triangular n := by
            have := baseAddr_mono (n := n) (i := i + 1) (i' := n) (by omega)
            rwa [baseAddr_self] at this
          exact lt_of_le_of_lt hle (triangular_lt_ctrlBound n w))]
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
      have hx5Row : x5.ctrl rRowEnd = baseAddr n (i + 1) := by
        rw [hsx5]
        simp only [Function.update_self]
        rw [hx4Row, hx4Tmp, baseAddr_succ hi]
      have hx5Cursor : x5.ctrl rCursor = baseAddr n i + (i - i) := by
        show x.ctrl rCursor = baseAddr n i + (i - i)
        rw [hxCursor]
        simp
      obtain ⟨y1, accB1, hy1, hypc, hyst, hycursor, hyrow, hyI, hyN, hyW,
        hyOne, hyAcc, hyAccVal, hyZeroD, hyOneD, hyAddrI, hyinput, hyout, hybd, hyloads, hyStoresI, hyMinI⟩ :=
        ramInnerLoop Q _hn _hw (n - i) i i hi (by omega) rfl accB.toNat
          (x5.data dAcc) x5 rfl hrun5
          (show x5.ctrl rI = i from hxI) (show x5.ctrl rN = n from hxN)
          (show x5.ctrl rW = w from hxW) (show x5.ctrl rOne = 1 from hxOne)
          hx5Cursor hx5Row (show x5.data dAcc = x5.data dAcc from rfl)
          (by
            show (x5.data dAcc).toNat =
              (List.range' i (i - i)).foldl (rowStepFn Q ⟨i, hi⟩) accB.toNat
            simp [show x5.data dAcc = accB from hxAcc])
          hxinput hxout hb5 (le_refl i)
      set x6 : RamState n w := { y1 with pc := 14, ctrl := Function.update y1.ctrl rI (y1.ctrl rI + y1.ctrl rOne) } with hsx6
      set x7 : RamState n w := { x6 with pc := 2 } with hsx7
      have hrun6 : x6.st = RamStatus.running := hyst
      have hrun7 : x7.st = RamStatus.running := hyst
      have e6 : stepAt ramInstrAt y1 = x6 := by
        rw [hsx6, stepAt_addC hyst (by rw [hypc]; rfl) (by
          rw [hyI, hyOne]
          exact lt_of_le_of_lt (by omega) (n_lt_ctrlBound n w)), hypc]
        rfl
      have e7 : stepAt ramInstrAt x6 = x7 :=
        stepAt_jump hrun6 (by rw [hsx6]; rfl)
      have hb6 : CtrlBounded x6 := by
        rw [← e6]
        exact stepAt_ctrlBounded hybd hyst
      have hb7 : CtrlBounded x7 := by
        rw [← e7]
        exact stepAt_ctrlBounded hb6 hrun6
      have hx7Acc : accB1.toNat = rowsFoldFrom
          (fun a i' j' => a ||| (Q s(i', j')).val) (i + 1) 0 (by omega) 0 := by
        rw [hyAccVal, hAccB]
        exact (congrArg (fun t : Fin n => triangleRow
            (fun a i' j' => a ||| (Q s(i', j')).val) t
            (rowsFoldFrom (fun a i' j' => a ||| (Q s(i', j')).val)
              i 0 (by omega) 0))
          (Fin.ext (Nat.zero_add i).symm)).trans
          (rowsFoldFrom_succ_last _ i 0 (by omega) 0).symm
      obtain ⟨z, accBz, hz1, hzpc, hzst, hzI, hzcursor, hzN, hzW, hzOne,
        hzAcc, hzAccVal, hzZeroD, hzOneD, hzAddrI, hzinput, hzout, hzbd, hzloads,
        hzStoresI, hzMinI⟩ :=
        ih (i + 1) (by omega) accB1 x7 rfl hrun7
          (by
            show y1.ctrl rI + y1.ctrl rOne = i + 1
            rw [hyI, hyOne])
          (show x7.ctrl rN = n from hyN) (show x7.ctrl rW = w from hyW)
          (show x7.ctrl rOne = 1 from hyOne)
          (show x7.ctrl rCursor = baseAddr n (i + 1) from hycursor)
          (show x7.data dAcc = accB1 from hyAcc) hx7Acc
          (show x7.input = packedInput Q from
            hyinput.trans (show x5.input = packedInput Q from hxinput))
          (show x7.output = [] from hyout) hb7
      have hhead5 : runStepsAt ramInstrAt 5 x = x5 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_zero]
      have hrow2 : runStepsAt ramInstrAt 2 y1 = x7 := by
        rw [runStepsAt_succ, e6, runStepsAt_succ, e7, runStepsAt_zero]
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
      have hheadStores : storeAddrsAt ramInstrAt 5 x = [] := by
        apply storeAddrsAt_eq_nil
        intro t ht ca ds
        interval_cases t
        · intro hh
          change ramInstrAt x.pc = .storeD ca ds at hh
          rw [hpcx] at hh
          rw [show ramInstrAt pcOuter = .cmpEQC rCond rI rN from rfl] at hh
          cases hh
        · rw [r1]
          intro hh
          rw [show ramInstrAt x1.pc = .jumpIfC rCond 15 from by
            rw [hsx1]; rfl] at hh
          cases hh
        · rw [r2]
          intro hh
          rw [show ramInstrAt x2.pc = .movC rRowEnd rCursor from by
            rw [hsx2]; rfl] at hh
          cases hh
        · rw [r3]
          intro hh
          rw [show ramInstrAt x3.pc = .subC rTmp rN rI from by
            rw [hsx3]; rfl] at hh
          cases hh
        · rw [r4]
          intro hh
          rw [show ramInstrAt x4.pc = .addC rRowEnd rRowEnd rTmp from by
            rw [hsx4]; rfl] at hh
          cases hh
      have hrowStores : storeAddrsAt ramInstrAt 2 y1 = [] := by
        apply storeAddrsAt_eq_nil
        intro t ht ca ds
        interval_cases t
        · intro hh
          change ramInstrAt y1.pc = .storeD ca ds at hh
          rw [hypc] at hh
          rw [show ramInstrAt pcRowDone = .addC rI rI rOne from rfl] at hh
          cases hh
        · intro hh
          rw [show runStepsAt ramInstrAt 1 y1 = x6 from e6] at hh
          rw [show ramInstrAt x6.pc = .jump 2 from by
            rw [hsx6]; rfl] at hh
          cases hh
      have hheadloads : loadAddrsAt ramInstrAt 5 x = [] := by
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
          rw [show ramInstrAt pcOuter = .cmpEQC rCond rI rN from rfl] at hh
          cases hh
        · rw [r1]
          intro hh
          rw [show ramInstrAt x1.pc = .jumpIfC rCond 15 from by
            rw [hsx1]; rfl] at hh
          cases hh
        · rw [r2]
          intro hh
          rw [show ramInstrAt x2.pc = .movC rRowEnd rCursor from by
            rw [hsx2]; rfl] at hh
          cases hh
        · rw [r3]
          intro hh
          rw [show ramInstrAt x3.pc = .subC rTmp rN rI from by
            rw [hsx3]; rfl] at hh
          cases hh
        · rw [r4]
          intro hh
          rw [show ramInstrAt x4.pc = .addC rRowEnd rRowEnd rTmp from by
            rw [hsx4]; rfl] at hh
          cases hh
      have hrowloads : loadAddrsAt ramInstrAt 2 y1 = [] := by
        apply loadAddrsAt_eq_nil
        intro t ht d ca
        interval_cases t
        · intro hh
          change ramInstrAt y1.pc = .loadD d ca at hh
          rw [hypc] at hh
          rw [show ramInstrAt pcRowDone = .addC rI rI rOne from rfl] at hh
          cases hh
        · intro hh
          rw [show runStepsAt ramInstrAt 1 y1 = x6 from e6] at hh
          rw [show ramInstrAt x6.pc = .jump 2 from by
            rw [hsx6]; rfl] at hh
          cases hh
      have hiloads : loadAddrsAt ramInstrAt (6 * (n - i) + 2) x5 =
          List.range' (baseAddr n i) (n - i) := by
        have h := hyloads
        rw [Nat.sub_self] at h
        exact h
      have hstepsEq : 9 * (k + 1) + 6 * triangular (k + 1) + 2 =
          5 + (6 * (n - i) + 2) + 2 + (9 * k + 6 * triangular k + 2) := by
        rw [triangular_succ]
        have hni : n - i = k + 1 := by omega
        omega
      have hsteps : runStepsAt ramInstrAt
            (9 * (k + 1) + 6 * triangular (k + 1) + 2) x = z := by
        rw [hstepsEq,
          runStepsAt_add ramInstrAt (5 + (6 * (n - i) + 2) + 2)
            (9 * k + 6 * triangular k + 2) x,
          runStepsAt_add ramInstrAt (5 + (6 * (n - i) + 2)) 2 x,
          runStepsAt_add ramInstrAt 5 (6 * (n - i) + 2) x,
          hhead5, hy1, hrow2]
        exact hz1
      have hstoresSucc : storeAddrsAt ramInstrAt
          (9 * (k + 1) + 6 * triangular (k + 1) + 2) x = [] := by
        rw [hstepsEq,
          storeAddrsAt_add ramInstrAt (5 + (6 * (n - i) + 2) + 2)
            (9 * k + 6 * triangular k + 2) x,
          storeAddrsAt_add ramInstrAt (5 + (6 * (n - i) + 2)) 2 x,
          storeAddrsAt_add ramInstrAt 5 (6 * (n - i) + 2) x,
          runStepsAt_add ramInstrAt (5 + (6 * (n - i) + 2)) 2 x,
          runStepsAt_add ramInstrAt 5 (6 * (n - i) + 2) x,
          hhead5, hy1, hrow2, hheadStores, hyStoresI, hrowStores, hzStoresI]
        simp
      have hminSucc : ∀ t, t < 9 * (k + 1) + 6 * triangular (k + 1) + 2 →
          (runStepsAt ramInstrAt t x).st = RamStatus.running := by
        intro t ht
        by_cases ht5 : t < 5
        · interval_cases t
          · exact hrunx
          · rw [r1]
            exact hrunx
          · rw [r2]
            exact hrunx
          · rw [r3]
            exact hrunx
          · rw [r4]
            exact hrunx
        · by_cases htI : t < 5 + (6 * (n - i) + 2)
          · rw [show t = 5 + (t - 5) by omega, runStepsAt_add, hhead5]
            exact hyMinI (t - 5) (by omega)
          · by_cases ht9 : t < 5 + (6 * (n - i) + 2) + 2
            · rw [show t = (5 + (6 * (n - i) + 2)) +
                  (t - (5 + (6 * (n - i) + 2))) by omega,
                runStepsAt_add, runStepsAt_add, hhead5, hy1]
              have ht' : t - (5 + (6 * (n - i) + 2)) < 2 := by omega
              have e0 : t - (5 + (6 * (n - i) + 2)) = 0 ∨
                  t - (5 + (6 * (n - i) + 2)) = 1 := by omega
              rcases e0 with h0 | h1
              · rw [h0]
                exact hyst
              · rw [h1, show runStepsAt ramInstrAt 1 y1 = x6 from e6]
                exact hyst
            · rw [show t = (5 + (6 * (n - i) + 2) + 2) +
                  (t - (5 + (6 * (n - i) + 2) + 2)) by omega,
                runStepsAt_add, runStepsAt_add, runStepsAt_add, hhead5, hy1, hrow2]
              exact hzMinI (t - (5 + (6 * (n - i) + 2) + 2)) (by omega)
      refine ⟨z, accBz, hsteps, hzpc, hzst, hzI, hzcursor, hzN, hzW, hzOne,
        hzAcc, hzAccVal, hzZeroD.trans hyZeroD, hzOneD.trans hyOneD,
        hzAddrI.trans hyAddrI, by
          rw [hzinput]
          show y1.input = x.input
          exact hyinput, hzout, hzbd, ?_, hstoresSucc, hminSucc⟩
      · rw [hstepsEq,
          loadAddrsAt_add ramInstrAt (5 + (6 * (n - i) + 2) + 2)
            (9 * k + 6 * triangular k + 2) x,
          loadAddrsAt_add ramInstrAt (5 + (6 * (n - i) + 2)) 2 x,
          loadAddrsAt_add ramInstrAt 5 (6 * (n - i) + 2) x,
          runStepsAt_add ramInstrAt (5 + (6 * (n - i) + 2)) 2 x,
          runStepsAt_add ramInstrAt 5 (6 * (n - i) + 2) x,
          hhead5, hy1, hrow2, hheadloads, hiloads, hrowloads, hzloads,
          triangular_succ, baseAddr_succ hi, show n - i = k + 1 by omega]
        simp only [List.nil_append, List.append_nil, List.range'_append_1]
        rw [Nat.add_comm (k + 1) (triangular k)]

/-- End-to-end OR scan: from the specified initial state, exactly
`4 + 9n + 6·triangular n` steps reach `pcCtzInit` with the accumulator
equal to `aggregateFormBits Q`, loading each packed cell exactly once in
order and writing nothing. -/
theorem ramScan_correct {n w : ℕ} (Q : FormalQuadraticForm n w)
    (hn : 1 ≤ n) (hw : 1 ≤ w) :
    ∃ (y : RamState n w) (accB : BitVec w),
      runStepsAt ramInstrAt (4 + 9 * n + 6 * triangular n)
          (ramInitState n w (packedInput Q)) = y ∧
        y.pc = pcCtzInit ∧ y.st = RamStatus.running ∧
        y.data dAcc = accB ∧ accB.toNat = aggregateFormBits Q ∧
        y.data dZero = BitVec.ofNat w 0 ∧ y.data dOne = BitVec.ofNat w 1 ∧
        y.ctrl rAddr = 0 ∧
        y.ctrl rI = n ∧ y.ctrl rCursor = triangular n ∧
        y.ctrl rN = n ∧ y.ctrl rW = w ∧ y.ctrl rOne = 1 ∧
        y.input = packedInput Q ∧ y.output = [] ∧ CtrlBounded y ∧
        loadAddrsAt ramInstrAt (4 + 9 * n + 6 * triangular n)
            (ramInitState n w (packedInput Q)) = List.range (triangular n) ∧
        storeAddrsAt ramInstrAt (4 + 9 * n + 6 * triangular n)
            (ramInitState n w (packedInput Q)) = [] ∧
        ∀ t, t < 4 + 9 * n + 6 * triangular n →
          (runStepsAt ramInstrAt t (ramInitState n w (packedInput Q))).st =
            RamStatus.running := by
  classical
  set s0 : RamState n w := ramInitState n w (packedInput Q) with hs0
  set s1 : RamState n w := { s0 with pc := 1, data := Function.update s0.data dOne (BitVec.ofNat w 1) } with hs1
  set s2 : RamState n w := { s1 with pc := 2, ctrl := Function.update s1.ctrl rOne 1 } with hs2
  have hrun0 : s0.st = RamStatus.running := rfl
  have hrun1 : s1.st = RamStatus.running := hrun0
  have hrun2 : s2.st = RamStatus.running := hrun0
  have e1 : stepAt ramInstrAt s0 = s1 :=
    stepAt_constD hrun0 (by rw [hs0]; rfl)
  have e2 : stepAt ramInstrAt s1 = s2 :=
    stepAt_constC hrun1 (by rw [hs1]; rfl) (one_lt_ctrlBound n w)
  have hb0 : CtrlBounded s0 := ramInitState_ctrlBounded n w _
  have hb1 : CtrlBounded s1 := by
    rw [← e1]
    exact stepAt_ctrlBounded hb0 hrun0
  have hb2 : CtrlBounded s2 := by
    rw [← e2]
    exact stepAt_ctrlBounded hb1 hrun1
  have hinitloads : loadAddrsAt ramInstrAt 2 s0 = [] := by
    apply loadAddrsAt_eq_nil
    intro t ht d ca
    interval_cases t
    · intro hh
      change ramInstrAt s0.pc = .loadD d ca at hh
      rw [show ramInstrAt s0.pc = .constD dOne 1 from by
        rw [hs0]; rfl] at hh
      cases hh
    · intro hh
      rw [show runStepsAt ramInstrAt 1 s0 = s1 from e1] at hh
      rw [show ramInstrAt s1.pc = .constC rOne 1 from by
        rw [hs1]; rfl] at hh
      cases hh
  have hs2I : s2.ctrl rI = 0 := by
    show s0.ctrl rI = 0
    simp [hs0, ramInitState, rI, rN, rW]
  have hs2N : s2.ctrl rN = n := by
    show s0.ctrl rN = n
    exact ramInitState_rN n w _
  have hs2W : s2.ctrl rW = w := by
    show s0.ctrl rW = w
    exact ramInitState_rW n w _
  have hs2One : s2.ctrl rOne = 1 := by
    rw [hs2]
    simp [Function.update_self]
  have hs2Acc : s2.data dAcc = BitVec.ofNat w 0 := by
    show s0.data dAcc = BitVec.ofNat w 0
    exact ramInitState_data_zero n w _ dAcc
  have hs2AccToNat : (BitVec.ofNat w 0).toNat =
      rowsFoldFrom (fun a i' j' => a ||| (Q s(i', j')).val) 0 0 (by omega) 0 := by
    simp [BitVec.toNat_ofNat, rowsFoldFrom]
  obtain ⟨y, accB, hy1, hypc, hyst, hyI, hycursor, hyN, hyW, hyOne, hyAcc,
    hyAccVal, hyZeroD, hyOneD, hyAddrI, hyinput, hyout, hybd, hyloads, hyStoresI, hyMinI⟩ :=
    ramOuterLoop Q hn hw n 0 (by omega) (BitVec.ofNat w 0) s2 rfl hrun2
      hs2I hs2N hs2W hs2One (by
        show s0.ctrl rCursor = baseAddr n 0
        rw [baseAddr_zero]
        simp [hs0, ramInitState, rCursor, rN, rW]) hs2Acc hs2AccToNat
      (show s2.input = packedInput Q from rfl)
      (show s2.output = [] from rfl) hb2
  have hinit2 : runStepsAt ramInstrAt 2 s0 = s2 := by
    rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_zero]
  have hinitStores : storeAddrsAt ramInstrAt 2 s0 = [] := by
    apply storeAddrsAt_eq_nil
    intro t ht ca ds
    interval_cases t
    · intro hh
      change ramInstrAt s0.pc = .storeD ca ds at hh
      rw [show ramInstrAt s0.pc = .constD dOne 1 from by
        rw [hs0]; rfl] at hh
      cases hh
    · intro hh
      rw [show runStepsAt ramInstrAt 1 s0 = s1 from e1] at hh
      rw [show ramInstrAt s1.pc = .constC rOne 1 from by
        rw [hs1]; rfl] at hh
      cases hh
  have hstoresScan : storeAddrsAt ramInstrAt (4 + 9 * n + 6 * triangular n) s0 =
      [] := by
    rw [show 4 + 9 * n + 6 * triangular n =
        2 + (9 * n + 6 * triangular n + 2) by ring, storeAddrsAt_add, hinit2,
      hinitStores, hyStoresI]
    rfl
  have hminScan : ∀ t, t < 4 + 9 * n + 6 * triangular n →
      (runStepsAt ramInstrAt t s0).st = RamStatus.running := by
    intro t ht
    by_cases ht2 : t < 2
    · interval_cases t
      · exact hrun0
      · rw [show runStepsAt ramInstrAt 1 s0 = s1 from e1]
        exact hrun0
    · rw [show t = 2 + (t - 2) by omega, runStepsAt_add, hinit2]
      exact hyMinI (t - 2) (by omega)
  refine ⟨y, accB, ?_, hypc, hyst, hyAcc, hyAccVal, ?_, ?_, ?_, hyI, hycursor, hyN, hyW,
    hyOne, hyinput, hyout, hybd, ?_, hstoresScan, hminScan⟩
  · rw [show 4 + 9 * n + 6 * triangular n =
        2 + (9 * n + 6 * triangular n + 2) by ring, runStepsAt_add, hinit2]
    exact hy1
  · rw [hyZeroD]
    exact ramInitState_data_zero n w (packedInput Q) dZero
  · rw [hyOneD]
    rfl
  · rw [hyAddrI]
    simp [hs2, hs1, hs0, ramInitState, rAddr, rN, rW, rOne]
  · rw [show 4 + 9 * n + 6 * triangular n =
        2 + (9 * n + 6 * triangular n + 2) by ring, loadAddrsAt_add, hinit2,
      hinitloads, hyloads, baseAddr_zero]
    exact List.range_eq_range'.symm


end Dyadic.RamScan
