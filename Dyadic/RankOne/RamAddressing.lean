module

public import Dyadic.RankOne.RamProgram
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Dyadic.RankOne

/-!
# Packed triangular addressing

Row-major upper-triangular layout matching `triangleFold`: for `i ≤ j < n`,
`base(i) = triangular n - triangular (n - i)` and
`addr(i, j) = base(i) + (j - i)`. Rows map bijectively to half-open
intervals `[base(i), base(i+1))`, the address map is injective on ordered
indices and covers `[0, triangular n)`. The packed encoding of a form is
built row by row; packing is a precondition on the input representation,
not runtime work.
-/

/-- Start address of row `i` in the packed layout. -/
def baseAddr (n i : ℕ) : ℕ :=
  triangular n - triangular (n - i)

/-- Packed address of the ordered pair `(i, j)`, `i ≤ j`. -/
def triAddrOfLe (n i j : ℕ) : ℕ :=
  baseAddr n i + (j - i)

/-- Packed address for an unordered pair, by min/max first. -/
def triAddr (n i j : ℕ) : ℕ :=
  baseAddr n (min i j) + (max i j - min i j)

theorem triangular_succ (k : ℕ) : triangular (k + 1) = triangular k + (k + 1) :=
  rfl

theorem triangular_mono {a b : ℕ} (h : a ≤ b) : triangular a ≤ triangular b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show a + (d + 1) = (a + d) + 1 from by omega, triangular_succ]
      omega

theorem le_triangular {m : ℕ} (hm : 1 ≤ m) : m ≤ triangular m := by
  induction m with
  | zero => omega
  | succ k ih =>
      rw [triangular_succ]
      cases k with
      | zero => omega
      | succ k =>
          have := ih (by omega)
          omega

theorem baseAddr_zero (n : ℕ) : baseAddr n 0 = 0 := by
  unfold baseAddr
  simp

theorem baseAddr_self (n : ℕ) : baseAddr n n = triangular n := by
  unfold baseAddr
  simp [triangular]

theorem baseAddr_succ {n i : ℕ} (hi : i < n) :
    baseAddr n (i + 1) = baseAddr n i + (n - i) := by
  unfold baseAddr
  have h1 : triangular n - triangular (n - (i + 1)) =
      (triangular n - triangular (n - i)) + (n - i) := by
    have hmono : triangular (n - (i + 1)) ≤ triangular (n - i) := by
      apply triangular_mono
      omega
    have hsucc : triangular (n - i) =
        triangular (n - (i + 1)) + (n - i) := by
      have heq : n - i = (n - (i + 1)) + 1 := by omega
      rw [heq, triangular_succ]
    have hTn : triangular (n - i) ≤ triangular n :=
      triangular_mono (by omega)
    omega
  exact h1

theorem baseAddr_mono {n i i' : ℕ} (h : i ≤ i') :
    baseAddr n i ≤ baseAddr n i' := by
  unfold baseAddr
  have hmono : triangular (n - i') ≤ triangular (n - i) :=
    triangular_mono (by omega)
  omega

theorem triAddrOfLe_mem_row {n i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    baseAddr n i ≤ triAddrOfLe n i j ∧ triAddrOfLe n i j < baseAddr n (i + 1) := by
  unfold triAddrOfLe
  constructor
  · omega
  · rw [baseAddr_succ (by omega)]
    omega

theorem triAddrOfLe_lt {n i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    triAddrOfLe n i j < triangular n := by
  have h := (triAddrOfLe_mem_row hij hj).2
  have h2 : baseAddr n (i + 1) ≤ triangular n := by
    have := baseAddr_mono (n := n) (i := i + 1) (i' := n) (by omega)
    rwa [baseAddr_self] at this
  omega

theorem triAddrOfLe_injective {n i j i' j' : ℕ}
    (hij : i ≤ j) (hj : j < n) (hi'j' : i' ≤ j') (hj' : j' < n)
    (h : triAddrOfLe n i j = triAddrOfLe n i' j') : i = i' ∧ j = j' := by
  have hrow : i = i' := by
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · exfalso
      have h1 := (triAddrOfLe_mem_row hij hj).2
      have h2 := (triAddrOfLe_mem_row hi'j' hj').1
      have h3 : baseAddr n (i + 1) ≤ baseAddr n i' :=
        baseAddr_mono (by omega)
      omega
    · exact heq
    · exfalso
      have h1 := (triAddrOfLe_mem_row hi'j' hj').2
      have h2 := (triAddrOfLe_mem_row hij hj).1
      have h3 : baseAddr n (i' + 1) ≤ baseAddr n i :=
        baseAddr_mono (by omega)
      omega
  subst hrow
  unfold triAddrOfLe at h
  omega

theorem triAddrOfLe_eq_of_mem {n i a : ℕ} (hi : i < n)
    (h1 : baseAddr n i ≤ a) (h2 : a < baseAddr n (i + 1)) :
    a = triAddrOfLe n i (i + (a - baseAddr n i)) ∧
      i + (a - baseAddr n i) < n := by
  rw [baseAddr_succ hi] at h2
  constructor
  · unfold triAddrOfLe
    omega
  · omega

theorem triAddr_eq_of_le {n i j : ℕ} (h : i ≤ j) :
    triAddr n i j = triAddrOfLe n i j ∧ triAddr n j i = triAddrOfLe n i j := by
  unfold triAddr
  simp [triAddrOfLe, min_eq_left h, max_eq_right h, min_eq_right h, max_eq_left h]

theorem addr_succ_shift {n i j : ℕ} (hij : i ≤ j) :
    triAddrOfLe (n + 1) (i + 1) (j + 1) = (n + 1) + triAddrOfLe n i j := by
  unfold triAddrOfLe baseAddr
  have h1 : triangular (n + 1) = triangular n + (n + 1) := triangular_succ n
  have h2 : n + 1 - (i + 1) = n - i := by omega
  rw [h2]
  have hmono : triangular (n - i) ≤ triangular n := triangular_mono (by omega)
  omega

theorem triAddrOfLe_cover : ∀ (n a : ℕ), a < triangular n →
    ∃ i j, i ≤ j ∧ j < n ∧ triAddrOfLe n i j = a := by
  intro n
  induction n with
  | zero =>
      intro a ha
      simp [triangular] at ha
  | succ n ih =>
      intro a ha
      rw [triangular_succ] at ha
      by_cases hlt : a < n + 1
      · refine ⟨0, a, Nat.zero_le _, hlt, ?_⟩
        unfold triAddrOfLe
        rw [baseAddr_zero]
        simp
      · have ha' : a - (n + 1) < triangular n := by omega
        obtain ⟨i, j, hij, hj, haddr⟩ := ih (a - (n + 1)) ha'
        refine ⟨i + 1, j + 1, by omega, by omega, ?_⟩
        rw [addr_succ_shift hij, haddr]
        omega

/-- Multiplication form of the row base: `base(i) = i * (2n - i + 1) / 2`. -/
theorem baseAddr_eq_div {n i : ℕ} (hi : i ≤ n) :
    baseAddr n i = i * (2 * n - i + 1) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + i := ⟨n - i, by omega⟩
  unfold baseAddr
  have hm : m + i - i = m := by omega
  rw [hm]
  have h1 := twice_triangular (m + i)
  have h2 := twice_triangular m
  have hform : 2 * (m + i) - i + 1 = m + (m + 1) + i := by omega
  have hexp : (m + i) * (m + i + 1) =
      m * (m + 1) + i * (m + (m + 1) + i) := by ring
  have hmono : triangular m ≤ triangular (m + i) :=
    triangular_mono (by omega)
  have htwice : 2 * (triangular (m + i) - triangular m) =
      i * (m + (m + 1) + i) := by omega
  rw [hform]
  omega

/-- The coefficient of `Q` at `p` as a `w`-bit data word. -/
def coeffData {n w : ℕ} (Q : FormalQuadraticForm n w) (p : CoefficientIndex n) :
    BitVec w :=
  ⟨(Q p).val, ZMod.val_lt _⟩

theorem coeffData_toNat {n w : ℕ} (Q : FormalQuadraticForm n w)
    (p : CoefficientIndex n) : (coeffData Q p).toNat = (Q p).val := rfl

/-- One packed row: coefficients `Q s(i, i+t)` for `t < n - i`. -/
def packedRow {n w : ℕ} (Q : FormalQuadraticForm n w) (i : ℕ) (hi : i < n) :
    List (BitVec w) :=
  (List.finRange (n - i)).map fun t =>
    coeffData Q s(⟨i, hi⟩, ⟨i + t.val, by have ht := t.isLt; omega⟩)

theorem packedRow_length {n w : ℕ} (Q : FormalQuadraticForm n w) (i : ℕ)
    (hi : i < n) : (packedRow Q i hi).length = n - i := by
  unfold packedRow
  simp

theorem packedRow_get {n w : ℕ} (Q : FormalQuadraticForm n w) (i : ℕ)
    (hi : i < n) (t : ℕ) (ht : t < n - i) :
    (packedRow Q i hi)[t]'(by
      simp [packedRow_length, ht]) =
      coeffData Q s(⟨i, hi⟩, ⟨i + t, by omega⟩) := by
  simp only [packedRow, List.getElem_map, List.getElem_finRange]
  congr 1

/-- Remaining packed rows starting at row `i`. -/
def packedRows {n w : ℕ} (Q : FormalQuadraticForm n w) :
    (k i : ℕ) → i + k = n → List (BitVec w)
  | 0, _, _ => []
  | k + 1, i, h => packedRow Q i (by omega) ++ packedRows Q k (i + 1) (by omega)

theorem packedRows_length {n w : ℕ} (Q : FormalQuadraticForm n w) :
    ∀ (k i : ℕ) (h : i + k = n),
      (packedRows Q k i h).length = triangular k := by
  intro k
  induction k with
  | zero => intro i h; rfl
  | succ k ih =>
      intro i h
      have hrow : (packedRow Q i (by omega)).length = n - i :=
        packedRow_length Q i _
      have htail : (packedRows Q k (i + 1) (by omega)).length = triangular k :=
        ih (i + 1) (by omega)
      show (packedRow Q i (by omega) ++ packedRows Q k (i + 1) (by omega)).length = _
      rw [List.length_append, hrow, htail, triangular_succ]
      have : n - i = k + 1 := by omega
      omega

theorem packedRows_get? {n w : ℕ} (Q : FormalQuadraticForm n w) :
    ∀ (k i0 : ℕ) (h : i0 + k = n) (i j : ℕ)
      (_hi0 : i0 ≤ i) (hij : i ≤ j) (hj : j < n),
      (packedRows Q k i0 h)[triangular k - triangular (n - i) + (j - i)]? =
        some (coeffData Q s(⟨i, by omega⟩, ⟨j, by omega⟩)) := by
  intro k
  induction k with
  | zero =>
      intro i0 h i j hi0 hij hj
      omega
  | succ k ih =>
      intro i0 h i j hi0 hij hj
      have hdef : packedRows Q (k + 1) i0 h =
          packedRow Q i0 (by omega) ++ packedRows Q k (i0 + 1) (by omega) := rfl
      rw [hdef, List.getElem?_append, packedRow_length]
      by_cases hhead : i = i0
      · have hhead' : i0 = i := hhead.symm
        subst hhead'
        have hoff : triangular (k + 1) - triangular (n - i0) + (j - i0) = j - i0 := by
          have heq : n - i0 = k + 1 := by omega
          rw [heq]
          simp
        rw [hoff]
        have hlt : j - i0 < n - i0 := by omega
        rw [ite_eq_left hlt]
        have hget2 : (packedRow Q i0 (by omega))[j - i0]? =
            some (coeffData Q s(⟨i0, by omega⟩, ⟨i0 + (j - i0), by omega⟩)) := by
          rw [List.getElem?_eq_getElem (by rw [packedRow_length]; exact hlt)]
          congr 1
          exact packedRow_get Q i0 (by omega) (j - i0) hlt
        rw [hget2]
        exact congrArg some (congrArg (coeffData Q) (Sym2.eq.mpr (Sym2.rel_iff.mpr
          (Or.inl ⟨rfl, Fin.ext (Nat.add_sub_cancel' hij)⟩))))
      · have hi1 : i0 + 1 ≤ i := by omega
        have hoff : triangular (k + 1) - triangular (n - i) + (j - i) =
            (n - i0) + (triangular k - triangular (n - i) + (j - i)) := by
          have h1 : triangular (k + 1) = triangular k + (k + 1) :=
            triangular_succ k
          have h2 : n - i0 = k + 1 := by omega
          have hle : triangular (n - i) ≤ triangular k := by
            apply triangular_mono
            omega
          omega
        rw [hoff]
        have hge : ¬ (n - i0) + (triangular k - triangular (n - i) + (j - i)) < n - i0 := by
          omega
        rw [ite_eq_right hge]
        have hsub : (n - i0) + (triangular k - triangular (n - i) + (j - i)) - (n - i0) =
            triangular k - triangular (n - i) + (j - i) := by omega
        rw [hsub]
        have hget := ih (i0 + 1) (by omega) i j hi1 hij hj
        rw [hget]

theorem packedRows_get {n w : ℕ} (Q : FormalQuadraticForm n w)
    (k i0 : ℕ) (h : i0 + k = n) (i j : ℕ)
    (hi0 : i0 ≤ i) (hij : i ≤ j) (hj : j < n)
    (hidx : triangular k - triangular (n - i) + (j - i) <
      (packedRows Q k i0 h).length) :
    (packedRows Q k i0 h)[triangular k - triangular (n - i) + (j - i)]'hidx =
      coeffData Q s(⟨i, by omega⟩, ⟨j, by omega⟩) := by
  have hget := packedRows_get? Q k i0 h i j hi0 hij hj
  rw [List.getElem?_eq_getElem hidx] at hget
  exact Option.some.inj hget

/-- The packed encoding of `Q`: row-major upper triangle, length
`triangular n`, matching `triangleFold` order. -/
def packedInput {n w : ℕ} (Q : FormalQuadraticForm n w) : List (BitVec w) :=
  packedRows Q n 0 (by omega)

theorem packedInput_length {n w : ℕ} (Q : FormalQuadraticForm n w) :
    (packedInput Q).length = triangular n :=
  packedRows_length Q n 0 _

theorem packedInput_get {n w : ℕ} (Q : FormalQuadraticForm n w)
    {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    (packedInput Q)[triAddrOfLe n i j]'(by
      rw [packedInput_length]
      exact triAddrOfLe_lt hij hj) =
      coeffData Q s(⟨i, by omega⟩, ⟨j, by omega⟩) := by
  unfold packedInput
  exact packedRows_get Q n 0 (by omega) i j (Nat.zero_le _) hij hj (by
    rw [packedRows_length]
    exact triAddrOfLe_lt hij hj)

theorem lt_ctrlBound_of_le_two_mul {n w x : ℕ} (h : x ≤ 2 * (n + w + 2)) :
    x < ctrlBound n w := by
  apply lt_ctrlBound_of_le_sq
  have hbase : 2 ≤ n + w + 2 := by omega
  have hmul : 2 * (n + w + 2) ≤ (n + w + 2) * (n + w + 2) :=
    Nat.mul_le_mul_right _ hbase
  rw [pow_two]
  omega

theorem mul_lt_ctrlBound_aux {n w lo t : ℕ} (hn : 1 ≤ n)
    (hlo : lo ≤ n) (ht : t ≤ 2 * n + 1) :
    lo * t < ctrlBound n w := by
  have step1 : lo * t ≤ n * (2 * n + 1) := Nat.mul_le_mul hlo ht
  have step2 : n * (2 * n + 1) < (2 * (n + w + 2)) * (2 * (n + w + 2)) :=
    Nat.mul_lt_mul_of_le_of_lt (by omega) (by omega) (by omega)
  have step3 : (2 * (n + w + 2)) * (2 * (n + w + 2)) ≤ ctrlBound n w := by
    have hle2 := four_sq_le_ctrlBound n w
    have hle : n + w + 2 ≤ 2 ^ Nat.clog 2 (n + w + 2) :=
      le_two_pow_clog_add_two n w
    have hmul : (2 * (n + w + 2)) * (2 * (n + w + 2)) ≤
        (2 * 2 ^ Nat.clog 2 (n + w + 2)) * (2 * 2 ^ Nat.clog 2 (n + w + 2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hle) (Nat.mul_le_mul_left 2 hle)
    have heq : (2 * 2 ^ Nat.clog 2 (n + w + 2)) *
        (2 * 2 ^ Nat.clog 2 (n + w + 2)) =
        4 * (2 ^ Nat.clog 2 (n + w + 2)) ^ 2 := by ring
    omega
  omega

/-- The random-access block (pc 54–69): entries `rI = i`, `rRowEnd = j`,
`rN = n`, `rOne = 1`; computes `triAddr n i j` in `rAddr` by one bounded
multiply and loads `Q s(i, j)` into `dCell` in exactly 13 steps, reaching
`pcRandEnd` still running. -/
theorem ramRand_correct {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) {i j : Fin n} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = pcRand)
    (hi : s.ctrl rI = i.val) (hj : s.ctrl rRowEnd = j.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    (runStepsAt ramInstrAt 13 s).pc = pcRandEnd ∧
      (runStepsAt ramInstrAt 13 s).st = RamStatus.running ∧
      (runStepsAt ramInstrAt 13 s).data dCell = coeffData Q s(i, j) ∧
      (runStepsAt ramInstrAt 13 s).ctrl rAddr = triAddr n i.val j.val ∧
      loadAddrsAt ramInstrAt 13 s = [triAddr n i.val j.val] ∧
      (runStepsAt ramInstrAt 13 s).input = s.input ∧
      CtrlBounded (runStepsAt ramInstrAt 13 s) ∧
      (∀ d : Fin 8, d ≠ dCell →
        (runStepsAt ramInstrAt 13 s).data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        (runStepsAt ramInstrAt 13 s).ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt 13 s = [] ∧
      (runStepsAt ramInstrAt 13 s).output = s.output := by
  classical
  have loadNil : ∀ (k : ℕ) (x : RamState n w),
      (∀ t, t < k → ∀ d ca, ramInstrAt (runStepsAt ramInstrAt t x).pc ≠
        .loadD d ca) →
      loadAddrsAt ramInstrAt k x = [] := by
    intro k
    induction k with
    | zero => intro x h; rfl
    | succ k ih =>
        intro x h
        rw [loadAddrsAt_succ]
        have htail : loadAddrsAt ramInstrAt k (stepAt ramInstrAt x) = [] := by
          apply ih
          intro t ht d ca
          have ht1 := h (t + 1) (by omega) d ca
          rwa [runStepsAt_succ] at ht1
        cases hh : ramInstrAt x.pc with
        | loadD d ca => exact absurd hh (h 0 (by omega) d ca)
        | _ =>
            by_cases hrunx : x.st = RamStatus.running
            · rw [ite_eq_left hrunx, htail]
              rfl
            · rw [ite_eq_right hrunx, htail]
              rfl
  -- Prefix: five steps to pcRandCalc with rLo/rHi set to min/max.
  obtain ⟨u, hpre5, hupc, hrunu, hulo, huhi, huN, huOne, huI, huRow,
    huinput, hubd, hudata, huframe, hpreloads, hprestores⟩ :
      ∃ u : RamState n w, runStepsAt ramInstrAt 5 s = u ∧ u.pc = pcRandCalc ∧
        u.st = RamStatus.running ∧ u.ctrl rLo = min i.val j.val ∧
        u.ctrl rHi = max i.val j.val ∧ u.ctrl rN = n ∧ u.ctrl rOne = 1 ∧
        u.ctrl rI = i.val ∧ u.ctrl rRowEnd = j.val ∧
        u.input = s.input ∧ CtrlBounded u ∧
        (∀ d : Fin 8, u.data d = s.data d) ∧
        (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rCond → u.ctrl c = s.ctrl c) ∧
        loadAddrsAt ramInstrAt 5 s = [] ∧
        storeAddrsAt ramInstrAt 5 s = [] := by
    set s1 : RamState n w := { s with pc := 55, ctrl := Function.update s.ctrl rCond (if i.val < j.val then 1 else 0) } with hs1
    have hrun1 : s1.st = RamStatus.running := hrun
    have e1 : stepAt ramInstrAt s = s1 := by
      rw [hs1, stepAt_cmpLTC hrun (by rw [hpc]; rfl), hi, hj, hpc]
      rfl
    have hb1 : CtrlBounded s1 := by
      rw [← e1]
      exact stepAt_ctrlBounded hbd hrun
    by_cases hlt : i.val < j.val
    · set s2 : RamState n w := { s1 with pc := 59 } with hs2
      set s3 : RamState n w := { s2 with pc := 60, ctrl := Function.update s2.ctrl rLo (s2.ctrl rI) } with hs3
      set s4 : RamState n w := { s3 with pc := 61, ctrl := Function.update s3.ctrl rHi (s3.ctrl rRowEnd) } with hs4
      set s5 : RamState n w := { s4 with pc := 62 } with hs5
      have hrun2 : s2.st = RamStatus.running := hrun
      have hrun3 : s3.st = RamStatus.running := hrun
      have hrun4 : s4.st = RamStatus.running := hrun
      have hc1 : s1.ctrl rCond = 1 := by
        rw [hs1]
        simp only [Function.update_self]
        exact ite_eq_left hlt
      have e2 : stepAt ramInstrAt s1 = s2 := by
        rw [hs2, stepAt_jumpIfC hrun1 (by rw [hs1]; rfl),
          ite_eq_left (show s1.ctrl rCond ≠ 0 by rw [hc1]; decide)]
      have e3 : stepAt ramInstrAt s2 = s3 :=
        stepAt_movC hrun2 (by rw [hs2]; rfl)
      have e4 : stepAt ramInstrAt s3 = s4 :=
        stepAt_movC hrun3 (by rw [hs3]; rfl)
      have e5 : stepAt ramInstrAt s4 = s5 :=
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
        have r2 : runStepsAt ramInstrAt 2 s = s2 := by
          rw [runStepsAt_succ, e1]
          exact e2
        have r3 : runStepsAt ramInstrAt 3 s = s3 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
          exact e3
        have r4 : runStepsAt ramInstrAt 4 s = s4 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
          exact e4
        interval_cases t
        · show ramInstrAt s.pc ≠ .loadD d ca
          rw [hpc]
          intro hh; cases hh
        · show ramInstrAt (stepAt ramInstrAt s).pc ≠ .loadD d ca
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
        have r2 : runStepsAt ramInstrAt 2 s = s2 := by
          rw [runStepsAt_succ, e1]
          exact e2
        have r3 : runStepsAt ramInstrAt 3 s = s3 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
          exact e3
        have r4 : runStepsAt ramInstrAt 4 s = s4 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
          exact e4
        interval_cases t
        · show ramInstrAt s.pc ≠ .storeD ca ds
          rw [hpc]
          intro hh; cases hh
        · show ramInstrAt (stepAt ramInstrAt s).pc ≠ .storeD ca ds
          rw [e1]
          intro hh; cases hh
        · rw [r2]
          intro hh; cases hh
        · rw [r3]
          intro hh; cases hh
        · rw [r4]
          intro hh; cases hh
    · set s2 : RamState n w := { s1 with pc := 56 } with hs2
      set s3 : RamState n w := { s2 with pc := 57, ctrl := Function.update s2.ctrl rLo (s2.ctrl rRowEnd) } with hs3
      set s4 : RamState n w := { s3 with pc := 58, ctrl := Function.update s3.ctrl rHi (s3.ctrl rI) } with hs4
      set s5 : RamState n w := { s4 with pc := 62 } with hs5
      have hrun2 : s2.st = RamStatus.running := hrun
      have hrun3 : s3.st = RamStatus.running := hrun
      have hrun4 : s4.st = RamStatus.running := hrun
      have hc1 : s1.ctrl rCond = 0 := by
        rw [hs1]
        simp only [Function.update_self]
        exact ite_eq_right hlt
      have e2 : stepAt ramInstrAt s1 = s2 := by
        rw [hs2, stepAt_jumpIfC hrun1 (by rw [hs1]; rfl),
          ite_eq_right (show ¬ s1.ctrl rCond ≠ 0 by rw [hc1]; decide)]
      have e3 : stepAt ramInstrAt s2 = s3 :=
        stepAt_movC hrun2 (by rw [hs2]; rfl)
      have e4 : stepAt ramInstrAt s3 = s4 :=
        stepAt_movC hrun3 (by rw [hs3]; rfl)
      have e5 : stepAt ramInstrAt s4 = s5 :=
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
        have r2 : runStepsAt ramInstrAt 2 s = s2 := by
          rw [runStepsAt_succ, e1]
          exact e2
        have r3 : runStepsAt ramInstrAt 3 s = s3 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
          exact e3
        have r4 : runStepsAt ramInstrAt 4 s = s4 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
          exact e4
        interval_cases t
        · show ramInstrAt s.pc ≠ .loadD d ca
          rw [hpc]
          intro hh; cases hh
        · show ramInstrAt (stepAt ramInstrAt s).pc ≠ .loadD d ca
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
        have r2 : runStepsAt ramInstrAt 2 s = s2 := by
          rw [runStepsAt_succ, e1]
          exact e2
        have r3 : runStepsAt ramInstrAt 3 s = s3 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
          exact e3
        have r4 : runStepsAt ramInstrAt 4 s = s4 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
          exact e4
        interval_cases t
        · show ramInstrAt s.pc ≠ .storeD ca ds
          rw [hpc]
          intro hh; cases hh
        · show ramInstrAt (stepAt ramInstrAt s).pc ≠ .storeD ca ds
          rw [e1]
          intro hh; cases hh
        · rw [r2]
          intro hh; cases hh
        · rw [r3]
          intro hh; cases hh
        · rw [r4]
          intro hh; cases hh
  -- Continuation: eight steps from pcRandCalc to pcRandEnd.
  have hlo_n : min i.val j.val ≤ n := by
    have := i.isLt
    omega
  have hhi_n : max i.val j.val < n := by
    have h1 := i.isLt
    have h2 := j.isLt
    omega
  have hminmax : min i.val j.val ≤ max i.val j.val := by omega
  set u1 : RamState n w := { u with pc := 63, ctrl := Function.update u.ctrl rDiff (u.ctrl rHi - u.ctrl rLo) } with hu1
  set u2 : RamState n w := { u1 with pc := 64, ctrl := Function.update u1.ctrl rTmp (u1.ctrl rN + u1.ctrl rN) } with hu2
  set u3 : RamState n w := { u2 with pc := 65, ctrl := Function.update u2.ctrl rTmp (u2.ctrl rTmp + u2.ctrl rOne) } with hu3
  set u4 : RamState n w := { u3 with pc := 66, ctrl := Function.update u3.ctrl rTmp2 (u3.ctrl rTmp - u3.ctrl rLo) } with hu4
  set u5 : RamState n w := { u4 with pc := 67, ctrl := Function.update u4.ctrl rMid (u4.ctrl rLo * u4.ctrl rTmp2) } with hu5
  set u6 : RamState n w := { u5 with pc := 68, ctrl := Function.update u5.ctrl rMid (u5.ctrl rMid >>> u5.ctrl rOne) } with hu6
  set u7 : RamState n w := { u6 with pc := 69, ctrl := Function.update u6.ctrl rAddr (u6.ctrl rMid + u6.ctrl rDiff) } with hu7
  have hrun1 : u1.st = RamStatus.running := hrunu
  have hrun2 : u2.st = RamStatus.running := hrunu
  have hrun3 : u3.st = RamStatus.running := hrunu
  have hrun4 : u4.st = RamStatus.running := hrunu
  have hrun5 : u5.st = RamStatus.running := hrunu
  have hrun6 : u6.st = RamStatus.running := hrunu
  have hrun7 : u7.st = RamStatus.running := hrunu
  have f1 : stepAt ramInstrAt u = u1 := by
    rw [hu1, stepAt_subC hrunu (by rw [hupc]; rfl) (by rw [hulo, huhi]; omega), hupc]
    rfl
  have hv1N : u1.ctrl rN = n := by
    rw [hu1]
    simp [Function.update_of_ne (show rN ≠ rDiff by decide), huN]
  have hv1Diff : u1.ctrl rDiff = max i.val j.val - min i.val j.val := by
    rw [hu1]
    simp [Function.update_self, hulo, huhi]
  have f2 : stepAt ramInstrAt u1 = u2 := by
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
  have f3 : stepAt ramInstrAt u2 = u3 := by
    rw [hu3, stepAt_addC hrun2 (by rw [hu2]; rfl) (by
      rw [hv2Tmp, hv2One]
      exact lt_ctrlBound_of_le_two_mul (by omega))]
  have hv3Tmp : u3.ctrl rTmp = n + n + 1 := by
    rw [hu3]
    simp [Function.update_self, hv2Tmp, hv2One]
  have hv3Lo : u3.ctrl rLo = min i.val j.val := by
    rw [hu3, hu2, hu1]
    simp [Function.update_of_ne (show rLo ≠ rTmp by decide), Function.update_of_ne (show rLo ≠ rDiff by decide), hulo]
  have f4 : stepAt ramInstrAt u3 = u4 := by
    rw [hu4, stepAt_subC hrun3 (by rw [hu3]; rfl) (by
      rw [hv3Tmp, hv3Lo]
      omega)]
  have hv4Tmp2 : u4.ctrl rTmp2 = n + n + 1 - min i.val j.val := by
    rw [hu4]
    simp [Function.update_self, hv3Tmp, hv3Lo]
  have hv4Lo : u4.ctrl rLo = min i.val j.val := by
    rw [hu4]
    simp [Function.update_of_ne (show rLo ≠ rTmp2 by decide), hv3Lo]
  have f5 : stepAt ramInstrAt u4 = u5 := by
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
  have f6 : stepAt ramInstrAt u5 = u6 := by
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
  have f7 : stepAt ramInstrAt u6 = u7 := by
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
  set u8 : RamState n w := { u7 with pc := 70, data := Function.update u7.data dCell (coeffData Q s(i, j)) } with hu8
  have hrun8 : u8.st = RamStatus.running := hrunu
  have f8 : stepAt ramInstrAt u7 = u8 := by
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
  have hfin : runStepsAt ramInstrAt 8 u = u8 := by
    rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3,
      runStepsAt_succ, f4, runStepsAt_succ, f5, runStepsAt_succ, f6,
      runStepsAt_succ, f7, runStepsAt_succ, f8, runStepsAt_zero]
  have h13 : runStepsAt ramInstrAt 13 s = u8 := by
    have hadd := runStepsAt_add ramInstrAt 5 8 s
    rw [hpre5, hfin] at hadd
    exact hadd
  have hcontloads : loadAddrsAt ramInstrAt 8 u =
      [triAddr n i.val j.val] := by
    have hnil7 : loadAddrsAt ramInstrAt 7 u = [] := by
      apply loadNil
      intro t ht d ca
      have r1 : runStepsAt ramInstrAt 1 u = u1 := f1
      have r2 : runStepsAt ramInstrAt 2 u = u2 := by
        rw [runStepsAt_succ, f1]
        exact f2
      have r3 : runStepsAt ramInstrAt 3 u = u3 := by
        rw [runStepsAt_succ, f1, runStepsAt_succ, f2]
        exact f3
      have r4 : runStepsAt ramInstrAt 4 u = u4 := by
        rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3]
        exact f4
      have r5 : runStepsAt ramInstrAt 5 u = u5 := by
        rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3,
          runStepsAt_succ, f4]
        exact f5
      have r6 : runStepsAt ramInstrAt 6 u = u6 := by
        rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3,
          runStepsAt_succ, f4, runStepsAt_succ, f5]
        exact f6
      interval_cases t
      · show ramInstrAt u.pc ≠ .loadD d ca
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
    have h7 : runStepsAt ramInstrAt 7 u = u7 := by
      rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3,
        runStepsAt_succ, f4, runStepsAt_succ, f5, runStepsAt_succ, f6,
        runStepsAt_succ, f7, runStepsAt_zero]
    have h1load : loadAddrsAt ramInstrAt 1 u7 = [triAddr n i.val j.val] := by
      have hf7 : ramInstrAt u7.pc = .loadD dCell rAddr := rfl
      rw [loadAddrsAt_succ, ite_eq_left hrun7]
      simp only [hf7]
      simp [loadAddrsAt, hv7Addr]
    rw [show (8 : ℕ) = 7 + 1 from rfl, loadAddrsAt_add, hnil7, h7, h1load]
    rfl
  have hcontstores : storeAddrsAt ramInstrAt 8 u = [] := by
    apply storeAddrsAt_eq_nil
    intro t ht ca ds
    have r1 : runStepsAt ramInstrAt 1 u = u1 := f1
    have r2 : runStepsAt ramInstrAt 2 u = u2 := by
      rw [runStepsAt_succ, f1]
      exact f2
    have r3 : runStepsAt ramInstrAt 3 u = u3 := by
      rw [runStepsAt_succ, f1, runStepsAt_succ, f2]
      exact f3
    have r4 : runStepsAt ramInstrAt 4 u = u4 := by
      rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3]
      exact f4
    have r5 : runStepsAt ramInstrAt 5 u = u5 := by
      rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3,
        runStepsAt_succ, f4]
      exact f5
    have r6 : runStepsAt ramInstrAt 6 u = u6 := by
      rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3,
        runStepsAt_succ, f4, runStepsAt_succ, f5]
      exact f6
    have r7 : runStepsAt ramInstrAt 7 u = u7 := by
      rw [runStepsAt_succ, f1, runStepsAt_succ, f2, runStepsAt_succ, f3,
        runStepsAt_succ, f4, runStepsAt_succ, f5, runStepsAt_succ, f6]
      exact f7
    interval_cases t
    · show ramInstrAt u.pc ≠ .storeD ca ds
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
  have hstores13 : storeAddrsAt ramInstrAt 13 s = [] := by
    rw [show (13 : ℕ) = 5 + 8 from rfl, storeAddrsAt_add, hpre5, hprestores,
      hcontstores]
    rfl
  have houtput13 : (runStepsAt ramInstrAt 13 s).output = s.output :=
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
  refine ⟨by rw [h13]; rfl, by rw [h13]; exact hrunu, by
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


end Dyadic.RankOne
