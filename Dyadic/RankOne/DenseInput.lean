module

public import Dyadic.RankOne.Foundation
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# Dense input traversal primitives

These executable loops scan an immutable dense form without constructing a
coordinate list. Their correctness and resource accounting are developed
alongside the rank-one RAM certificate.
-/

namespace Dyadic.RankOne

def triangleRowLoop {n : ℕ} {α : Type} (f : α → Fin n → Fin n → α)
    (i : Fin n) : (remaining j : ℕ) → j + remaining = n → α → α
  | 0, _, _, acc => acc
  | remaining + 1, j, h, acc =>
      triangleRowLoop f i remaining (j + 1) (by omega)
        (f acc i ⟨j, by omega⟩)
termination_by remaining j _h _acc => remaining

def triangleRow {n : ℕ} {α : Type} (f : α → Fin n → Fin n → α)
    (i : Fin n) (init : α) : α :=
  triangleRowLoop f i (n - i.val) i.val (by omega) init

def triangleRowsLoop {n : ℕ} {α : Type} (f : α → Fin n → Fin n → α) :
    (remaining i : ℕ) → i + remaining = n → α → α
  | 0, _, _, acc => acc
  | remaining + 1, i, h, acc =>
      let rowAcc := triangleRow f ⟨i, by omega⟩ acc
      triangleRowsLoop f remaining (i + 1) (by omega) rowAcc
termination_by remaining i _h _acc => remaining

/-- Fold over each unordered coefficient exactly once, in row-major upper
triangular order. The recursive state is only the row, column, and accumulator.
-/
def triangleFold {n : ℕ} {α : Type} (f : α → Fin n → Fin n → α)
    (init : α) : α :=
  triangleRowsLoop f n 0 (by omega) init

private theorem triangleRowLoop_updateCount {n : ℕ} (i : Fin n) :
    ∀ (remaining j : ℕ) (h : j + remaining = n) (count : ℕ),
      triangleRowLoop (fun k _ _ => k + 1) i remaining j h count =
        count + remaining := by
  intro remaining
  induction remaining with
  | zero =>
      intro j h count
      simp [triangleRowLoop]
  | succ remaining ih =>
      intro j h count
      have hj : j < n := by omega
      rw [triangleRowLoop, ih (j + 1) (by omega)]
      omega

/-- Number of entries in a triangle with `k` rows. -/
def triangular : ℕ → ℕ
  | 0 => 0
  | k + 1 => triangular k + (k + 1)

theorem twice_triangular (k : ℕ) : 2 * triangular k = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [triangular, Nat.mul_add, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.two_mul]
    simp only [Nat.mul_add, Nat.mul_one]
    omega

theorem triangular_eq (k : ℕ) : triangular k = k * (k + 1) / 2 := by
  have h := twice_triangular k
  omega

private theorem triangleRowsLoop_updateCount {n : ℕ} (remaining i : ℕ)
    (h : i + remaining = n) (count : ℕ) :
    triangleRowsLoop (fun k _ _ => k + 1) remaining i h count =
      count + triangular remaining := by
  induction remaining generalizing i count with
  | zero => simp [triangleRowsLoop, triangular]
  | succ k ih =>
    simp only [triangleRowsLoop, triangleRow, triangleRowLoop_updateCount]
    rw [ih]
    simp only [triangular]
    omega

theorem triangleFold_updateCount {n : ℕ} :
    triangleFold (fun (k : ℕ) (_ _ : Fin n) => k + 1) 0 = n * (n + 1) / 2 := by
  simp [triangleFold, triangleRowsLoop_updateCount, triangular_eq]

theorem triangular_le_sq (n : ℕ) : triangular n ≤ n * n := by
  cases n with
  | zero => decide
  | succ n =>
    have h := Nat.mul_le_mul_left (n + 1) (show n + 1 + 1 ≤ 2 * (n + 1) by omega)
    rw [← twice_triangular] at h
    calc
      triangular (n + 1) ≤ (n + 1) * (n + 1) := by
        have h' : 2 * triangular (n + 1) ≤ 2 * ((n + 1) * (n + 1)) :=
          h.trans_eq (by ac_rfl)
        omega

theorem triangleFold_updateCount_le_sq {n : ℕ} :
    triangleFold (fun (k : ℕ) (_ _ : Fin n) => k + 1) 0 ≤ n * n := by
  rw [triangleFold_updateCount, ← triangular_eq]
  exact triangular_le_sq n

private theorem forallFinRange_succ {n : ℕ} (p : Fin n → Bool)
    {j : ℕ} (hj : j < n) :
    (∀ (k : ℕ) (hkn : k < n), j ≤ k → p ⟨k, hkn⟩ = true) ↔
      p ⟨j, hj⟩ = true ∧
        ∀ (k : ℕ) (hkn : k < n), j + 1 ≤ k → p ⟨k, hkn⟩ = true := by
  constructor
  · intro hall
    refine ⟨hall j hj le_rfl, ?_⟩
    intro k hkn hjk
    exact hall k hkn (by omega)
  · rintro ⟨hfirst, htail⟩ k hkn hjk
    by_cases hkj : k = j
    · subst k
      simpa using hfirst
    · exact htail k hkn (by omega)

private theorem forallFinRange_succ_prop {n : ℕ} (p : Fin n → Prop)
    {j : ℕ} (hj : j < n) :
    (∀ (k : ℕ) (hkn : k < n), j ≤ k → p ⟨k, hkn⟩) ↔
      p ⟨j, hj⟩ ∧
        ∀ (k : ℕ) (hkn : k < n), j + 1 ≤ k → p ⟨k, hkn⟩ := by
  constructor
  · intro hall
    refine ⟨hall j hj le_rfl, ?_⟩
    intro k hkn hjk
    exact hall k hkn (by omega)
  · rintro ⟨hfirst, htail⟩ k hkn hjk
    by_cases hkj : k = j
    · subst k
      exact hfirst
    · exact htail k hkn (by omega)

private theorem triangleRowLoop_all {n : ℕ} (p : Fin n → Fin n → Bool)
    (i : Fin n) :
    ∀ (remaining j : ℕ) (h : j + remaining = n) (acc : Bool),
      (triangleRowLoop (fun a i' j' => a && p i' j') i remaining j h acc = true) ↔
        (acc = true ∧ ∀ (k : ℕ) (hkn : k < n), j ≤ k →
          p i ⟨k, hkn⟩ = true) := by
  intro remaining
  induction remaining with
  | zero =>
      intro j h acc
      rw [triangleRowLoop]
      constructor
      · intro ha
        refine ⟨ha, ?_⟩
        intro k hkn hjk
        omega
      · rintro ⟨ha, _⟩
        exact ha
  | succ remaining ih =>
      intro j h acc
      have hj : j < n := by omega
      rw [triangleRowLoop]
      rw [ih (j + 1) (by omega) (acc && p i ⟨j, hj⟩)]
      simp only [Bool.and_eq_true]
      have hsplit := forallFinRange_succ (fun k => p i k) hj
      constructor
      · rintro ⟨⟨ha, hfirst⟩, htail⟩
        exact ⟨ha, hsplit.mpr ⟨hfirst, htail⟩⟩
      · rintro ⟨ha, hall⟩
        rcases hsplit.mp hall with ⟨hfirst, htail⟩
        exact ⟨⟨ha, hfirst⟩, htail⟩

private theorem forallRowsFromSucc {n : ℕ} (p : Fin n → Prop)
    {i : ℕ} (hi : i < n) :
    (∀ (r : ℕ) (hr : r < n), i ≤ r → p ⟨r, hr⟩) ↔
      p ⟨i, hi⟩ ∧ ∀ (r : ℕ) (hr : r < n), i + 1 ≤ r → p ⟨r, hr⟩ := by
  constructor
  · intro hall
    refine ⟨hall i hi le_rfl, ?_⟩
    intro r hr hir
    exact hall r hr (by omega)
  · rintro ⟨hfirst, htail⟩ r hr hir
    by_cases hri : r = i
    · subst r
      simpa using hfirst
    · exact htail r hr (by omega)

private theorem triangleRowsLoop_all {n : ℕ} (p : Fin n → Fin n → Bool) :
    ∀ (remaining i : ℕ) (h : i + remaining = n) (acc : Bool),
      (triangleRowsLoop (fun b i' j' => b && p i' j') remaining i h acc = true) ↔
        (acc = true ∧ ∀ (r : ℕ) (hr : r < n), i ≤ r →
          ∀ (c : ℕ) (hc : c < n), r ≤ c →
            p ⟨r, hr⟩ ⟨c, hc⟩ = true) := by
  intro remaining
  induction remaining with
  | zero =>
      intro i h acc
      rw [triangleRowsLoop]
      constructor
      · intro ha
        refine ⟨ha, ?_⟩
        intro r hr hir c hc hrc
        omega
      · rintro ⟨ha, _⟩
        exact ha
  | succ remaining ih =>
      intro i h acc
      have hi : i < n := by omega
      rw [triangleRowsLoop]
      simp only [triangleRow]
      change (triangleRowsLoop (fun b i' j' => b && p i' j') remaining
        (i + 1) (by omega)
        (triangleRowLoop (fun b i' j' => b && p i' j') ⟨i, hi⟩
          (n - i) i (by omega) acc) = true) ↔ _
      rw [ih]
      have hrow := triangleRowLoop_all p ⟨i, hi⟩ (n - i) i (by omega) acc
      have hsplit := forallRowsFromSucc
        (fun r : Fin n => ∀ (c : ℕ) (hc : c < n), r.val ≤ c →
          p r ⟨c, hc⟩ = true) hi
      constructor
      · rintro ⟨hrowTrue, htail⟩
        rcases hrow.mp hrowTrue with ⟨ha, hrowSpec⟩
        refine ⟨ha, ?_⟩
        apply hsplit.mpr
        constructor
        · exact hrowSpec
        · exact htail
      · rintro ⟨ha, hall⟩
        have hall' : ∀ (r : ℕ) (hr : r < n), i ≤ r →
            (∀ (c : ℕ) (hc : c < n), r ≤ c → p ⟨r, hr⟩ ⟨c, hc⟩ = true) := by
          intro r hr hir
          exact hall r hr hir
        rcases hsplit.mp hall' with ⟨hrowSpec, htail⟩
        exact ⟨hrow.mpr ⟨ha, hrowSpec⟩, htail⟩

theorem triangleFold_all_iff {n : ℕ} (p : Fin n → Fin n → Bool) :
    triangleFold (fun b i j => b && p i j) true = true ↔
      ∀ i j, i.val ≤ j.val → p i j = true := by
  change triangleRowsLoop (fun b i j => b && p i j)
    n 0 (by omega) true = true ↔ _
  rw [triangleRowsLoop_all]
  constructor
  · rintro ⟨_, h⟩ i j hij
    exact h i.val i.isLt (by omega) j.val j.isLt hij
  · intro h
    refine ⟨rfl, ?_⟩
    intro r hr _ c hc hrc
    exact h ⟨r, hr⟩ ⟨c, hc⟩ (by omega)

private theorem triangleRowLoop_invariant {n : ℕ} {α : Type}
    (f : α → Fin n → Fin n → α) (P : α → Prop)
    (hstep : ∀ a i j, P a → P (f a i j)) (i : Fin n) :
    ∀ (remaining j : ℕ) (h : j + remaining = n) (acc : α),
      P acc → P (triangleRowLoop f i remaining j h acc) := by
  intro remaining
  induction remaining with
  | zero =>
      intro j h acc hacc
      simpa [triangleRowLoop] using hacc
  | succ remaining ih =>
      intro j h acc hacc
      have hj : j < n := by omega
      rw [triangleRowLoop]
      exact ih (j + 1) (by omega) (f acc i ⟨j, hj⟩)
        (hstep acc i ⟨j, hj⟩ hacc)

private theorem triangleRowsLoop_invariant {n : ℕ} {α : Type}
    (f : α → Fin n → Fin n → α) (P : α → Prop)
    (hstep : ∀ a i j, P a → P (f a i j)) :
    ∀ (remaining i : ℕ) (h : i + remaining = n) (acc : α),
      P acc → P (triangleRowsLoop f remaining i h acc) := by
  intro remaining
  induction remaining with
  | zero =>
      intro i h acc hacc
      simpa [triangleRowsLoop] using hacc
  | succ remaining ih =>
      intro i h acc hacc
      have hi : i < n := by omega
      rw [triangleRowsLoop]
      apply ih (i + 1) (by omega) (triangleRow f ⟨i, hi⟩ acc)
      exact triangleRowLoop_invariant f P hstep ⟨i, hi⟩
        (n - i) i (by omega) acc hacc

theorem triangleFold_invariant {n : ℕ} {α : Type}
    (f : α → Fin n → Fin n → α) (P : α → Prop) (init : α)
    (hinit : P init) (hstep : ∀ a i j, P a → P (f a i j)) :
    P (triangleFold f init) := by
  change P (triangleRowsLoop f n 0 (by omega) init)
  exact triangleRowsLoop_invariant f P hstep n 0 (by omega) init hinit

private theorem triangleRowLoop_hom {n : ℕ} {α β : Type}
    (f : α → Fin n → Fin n → α) (g : α → β)
    (h : β → Fin n → Fin n → β)
    (hstep : ∀ a i j, g (f a i j) = h (g a) i j) (i : Fin n) :
    ∀ (remaining j : ℕ) (hj : j + remaining = n) (acc : α),
      g (triangleRowLoop f i remaining j hj acc) =
        triangleRowLoop h i remaining j hj (g acc) := by
  intro remaining
  induction remaining with
  | zero =>
      intro j hj acc
      simp [triangleRowLoop]
  | succ remaining ih =>
      intro j hj acc
      have hjn : j < n := by omega
      simp only [triangleRowLoop]
      rw [ih (j + 1) (by omega), hstep]

private theorem triangleRowsLoop_hom {n : ℕ} {α β : Type}
    (f : α → Fin n → Fin n → α) (g : α → β)
    (h : β → Fin n → Fin n → β)
    (hstep : ∀ a i j, g (f a i j) = h (g a) i j) :
    ∀ (remaining i : ℕ) (hi : i + remaining = n) (acc : α),
      g (triangleRowsLoop f remaining i hi acc) =
        triangleRowsLoop h remaining i hi (g acc) := by
  intro remaining
  induction remaining with
  | zero =>
      intro i hi acc
      simp [triangleRowsLoop]
  | succ remaining ih =>
      intro i hi acc
      have hin : i < n := by omega
      simp only [triangleRowsLoop]
      rw [ih (i + 1) (by omega)]
      have hrow := triangleRowLoop_hom f g h hstep ⟨i, hin⟩
        (n - i) i (by omega) acc
      simpa [triangleRow] using congrArg
        (fun x => triangleRowsLoop h remaining (i + 1) (by omega) x) hrow

theorem triangleFold_hom {n : ℕ} {α β : Type}
    (f : α → Fin n → Fin n → α) (g : α → β)
    (h : β → Fin n → Fin n → β) (init : α)
    (hstep : ∀ a i j, g (f a i j) = h (g a) i j) :
    g (triangleFold f init) = triangleFold h (g init) := by
  change g (triangleRowsLoop f n 0 (by omega) init) = _
  exact triangleRowsLoop_hom f g h hstep n 0 (by omega) init

def triangleFindStep {n : ℕ} (p : Fin n → Fin n → Bool)
    (acc : Option (Fin n × Fin n)) (i j : Fin n) :
    Option (Fin n × Fin n) :=
  match acc with
  | some ij => some ij
  | none => if decide (i.val ≤ j.val) && p i j then some (i, j) else none

/-- Find a matching coordinate pair in the upper triangle with a single
constant-size optional witness as the accumulator. -/
def triangleFind? {n : ℕ} (p : Fin n → Fin n → Bool) :
    Option (Fin n × Fin n) :=
  triangleFold (triangleFindStep p) none

private def triangleFindValid {n : ℕ} (p : Fin n → Fin n → Bool)
    (acc : Option (Fin n × Fin n)) : Prop :=
  ∀ i j, acc = some (i, j) → i.val ≤ j.val ∧ p i j = true

theorem triangleFind?_some_spec {n : ℕ} (p : Fin n → Fin n → Bool)
    {i j : Fin n} (hfind : triangleFind? p = some (i, j)) :
    i.val ≤ j.val ∧ p i j = true := by
  have hinv := triangleFold_invariant (triangleFindStep p)
    (triangleFindValid p) none (by intro i j h; cases h) (by
      intro acc i j hacc
      cases acc with
      | none =>
          intro i' j' h
          simp [triangleFindStep] at h
          rcases h with ⟨hprop, hii, hjj⟩
          exact ⟨by simpa [hii, hjj] using hprop.1,
            by simpa [hii, hjj] using hprop.2⟩
      | some ij =>
          intro i' j' h
          have h' : some ij = some (i', j') := by simpa [triangleFindStep] using h
          exact hacc i' j' h')
  exact hinv i j (by simpa [triangleFind?] using hfind)

private theorem triangleFold_or_eq_false_iff {n : ℕ}
    (p : Fin n → Fin n → Bool) :
    triangleFold (fun b i j => b || p i j) false = false ↔
      ∀ i j, i.val ≤ j.val → p i j = false := by
  have hnot := triangleFold_hom (fun b i j => b || p i j) Bool.not
    (fun b i j => b && !p i j) false (by intro b i j; simp [Bool.not_or])
  simp only [Bool.not_false] at hnot
  constructor
  · intro h i j hij
    have hall : triangleFold (fun b i j => b && !p i j) true = true := by
      calc
        triangleFold (fun b i j => b && !p i j) true =
            !(triangleFold (fun b i j => b || p i j) false) := hnot.symm
        _ = true := by simp [h]
    have hnotp := (triangleFold_all_iff (fun i j => !p i j)).mp hall i j hij
    simpa using hnotp
  · intro h
    have hall : triangleFold (fun b i j => b && !p i j) true = true :=
      (triangleFold_all_iff (fun i j => !p i j)).mpr (by
        intro i j hij
        simp [h i j hij])
    cases hfold : triangleFold (fun b i j => b || p i j) false with
    | false => rfl
    | true =>
        rw [hfold, Bool.not_true] at hnot
        rw [hall] at hnot
        contradiction

theorem triangleFind?_eq_none_iff {n : ℕ} (p : Fin n → Fin n → Bool) :
    triangleFind? p = none ↔
      ∀ i j, i.val ≤ j.val → p i j = false := by
  have hmap := triangleFold_hom (triangleFindStep p) Option.isSome
    (fun b i j => b || (decide (i.val ≤ j.val) && p i j)) none (by
      intro acc i j
      cases acc with
      | some ij => rfl
      | none =>
          by_cases hij : i.val ≤ j.val
          · cases hp : p i j <;> simp [triangleFindStep, hij, hp]
          · simp [triangleFindStep, hij])
  constructor
  · intro h
    have hsome : (triangleFind? p).isSome = false := by simp [h]
    have hfold : triangleFold
        (fun b i j => b || (decide (i.val ≤ j.val) && p i j)) false = false := by
      rw [triangleFind?, hmap] at hsome
      exact hsome
    intro i j hij
    have hfalse := (triangleFold_or_eq_false_iff
      (fun i j => decide (i.val ≤ j.val) && p i j)).mp hfold i j hij
    simpa [hij] using hfalse
  · intro h
    have hfold : triangleFold
        (fun b i j => b || (decide (i.val ≤ j.val) && p i j)) false = false :=
      (triangleFold_or_eq_false_iff
        (fun i j => decide (i.val ≤ j.val) && p i j)).mpr (by
          intro i j hij
          simp [h i j hij])
    have hsome : (triangleFind? p).isSome = false := by
      rw [triangleFind?, hmap]
      exact hfold
    cases hfind : triangleFind? p with
    | none => rfl
    | some ij => simp [hfind] at hsome

def triangleFindDiagonal? {n : ℕ} (p : Fin n → Bool) : Option (Fin n) :=
  (triangleFind? (fun i j => decide (i = j) && p i)).map Prod.fst

theorem triangleFindDiagonal?_some_spec {n : ℕ} (p : Fin n → Bool)
    {i : Fin n} (hfind : triangleFindDiagonal? p = some i) : p i = true := by
  let q := fun i j : Fin n => decide (i = j) && p i
  cases hscan : triangleFind? q with
  | none => simp [triangleFindDiagonal?, q, hscan] at hfind
  | some ij =>
      have hfst : ij.1 = i := by
        simpa [triangleFindDiagonal?, q, hscan] using hfind
      have hvalid := triangleFind?_some_spec q hscan
      have hparts : decide (ij.1 = ij.2) = true ∧ p ij.1 = true := by
        simpa [q, Bool.and_eq_true] using hvalid.2
      simpa [hfst] using hparts.2

theorem triangleFindDiagonal?_eq_none_iff {n : ℕ} (p : Fin n → Bool) :
    triangleFindDiagonal? p = none ↔ ∀ i, p i = false := by
  let q := fun i j : Fin n => decide (i = j) && p i
  constructor
  · intro h i
    have hscan : triangleFind? q = none := by
      cases h' : triangleFind? q with
      | none => rfl
      | some ij => simp [triangleFindDiagonal?, q, h'] at h
    have hfalse := (triangleFind?_eq_none_iff q).mp hscan i i le_rfl
    simpa [q] using hfalse
  · intro h
    have hscan : triangleFind? q = none :=
      (triangleFind?_eq_none_iff q).mpr (by
        intro i j hij
        simp [q, h i])
    simp [triangleFindDiagonal?, q, hscan]

/-- Bitwise OR of the coefficient values in one dense form. -/
def aggregateFormBits {n w : ℕ} (Q : FormalQuadraticForm n w) : ℕ :=
  triangleFold (fun bits i j => bits ||| (Q s(i, j)).val) 0

/-- Test whether the lowest `e` bits of a word are all zero, using two
bounded shifts instead of constructing a power-of-two mask. -/
def lowBitsZero (x e : ℕ) : Bool := decide ((x >>> e) <<< e = x)

@[simp] theorem lowBitsZero_zero (x : ℕ) : lowBitsZero x 0 = true := by
  simp [lowBitsZero]

private theorem lowBitsZeroProp_iff_dvd (x e : ℕ) :
    (x >>> e) <<< e = x ↔ 2 ^ e ∣ x := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  constructor
  · intro h
    refine ⟨x / 2 ^ e, ?_⟩
    calc
      x = (x / 2 ^ e) * 2 ^ e := h.symm
      _ = 2 ^ e * (x / 2 ^ e) := Nat.mul_comm _ _
  · rintro ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q (pow_pos (by decide) e)]
    exact Nat.mul_comm _ _

theorem lowBitsZero_eq_true_iff_dvd (x e : ℕ) :
    lowBitsZero x e = true ↔ 2 ^ e ∣ x := by
  change decide ((x >>> e) <<< e = x) = true ↔ _
  rw [decide_eq_true_eq, lowBitsZeroProp_iff_dvd]

def ctzSearch (x lo hi : ℕ) : ℕ :=
  if h : hi ≤ lo + 1 then lo
  else
    let mid := lo + (hi - lo) / 2
    if lowBitsZero x mid then ctzSearch x mid hi else ctzSearch x lo mid
termination_by hi - lo
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Bounded count-trailing-zeros. A zero low `w`-bit window returns `w`;
otherwise binary search locates its first set bit. -/
def ctzBounded (w x : ℕ) : ℕ :=
  if lowBitsZero x w then w else ctzSearch x 0 w

theorem lor_eq_zero_iff (a b : ℕ) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha : a = 0 := Nat.zero_of_testBit_eq_false fun i => by
      have hbit := congrArg (fun x : ℕ => x.testBit i) h
      rw [Nat.testBit_lor] at hbit
      have hz : (0 : ℕ).testBit i = false := by simp [Nat.testBit]
      rw [hz] at hbit
      exact (Bool.or_eq_false_iff.mp hbit).1
    have hb : b = 0 := Nat.zero_of_testBit_eq_false fun i => by
      have hbit := congrArg (fun x : ℕ => x.testBit i) h
      rw [Nat.testBit_lor] at hbit
      have hz : (0 : ℕ).testBit i = false := by simp [Nat.testBit]
      rw [hz] at hbit
      exact (Bool.or_eq_false_iff.mp hbit).2
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem lor_mod_two_pow (a b e : ℕ) :
    (a ||| b) % 2 ^ e = (a % 2 ^ e) ||| (b % 2 ^ e) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_lor]
  by_cases hie : i < e <;> simp [hie]

theorem lor_mod_two_pow_eq_zero_iff (a b e : ℕ) :
    (a ||| b) % 2 ^ e = 0 ↔ a % 2 ^ e = 0 ∧ b % 2 ^ e = 0 := by
  rw [lor_mod_two_pow, lor_eq_zero_iff]

private theorem triangleRowLoop_or_mod_zero {n : ℕ}
    (g : Fin n → Fin n → ℕ) (e : ℕ) (i : Fin n) :
    ∀ (remaining j : ℕ) (h : j + remaining = n) (acc : ℕ),
      triangleRowLoop (fun b i' j' => b ||| g i' j') i
        remaining j h acc % 2 ^ e = 0 ↔
      (acc % 2 ^ e = 0 ∧ ∀ (k : ℕ) (hkn : k < n), j ≤ k →
        g i ⟨k, hkn⟩ % 2 ^ e = 0) := by
  intro remaining
  induction remaining with
  | zero =>
      intro j h acc
      rw [triangleRowLoop]
      constructor
      · intro hacc
        refine ⟨hacc, ?_⟩
        intro k hkn hjk
        omega
      · rintro ⟨hacc, _⟩
        exact hacc
  | succ remaining ih =>
      intro j h acc
      have hj : j < n := by omega
      rw [triangleRowLoop]
      rw [ih (j + 1) (by omega) (acc ||| g i ⟨j, hj⟩)]
      rw [lor_mod_two_pow_eq_zero_iff]
      have hsplit := forallFinRange_succ_prop
        (fun k : Fin n => g i k % 2 ^ e = 0) hj
      constructor
      · rintro ⟨⟨hacc, hfirst⟩, htail⟩
        exact ⟨hacc, hsplit.mpr ⟨hfirst, htail⟩⟩
      · rintro ⟨hacc, hall⟩
        rcases hsplit.mp hall with ⟨hfirst, htail⟩
        exact ⟨⟨hacc, hfirst⟩, htail⟩

private theorem triangleRowsLoop_or_mod_zero {n : ℕ}
    (g : Fin n → Fin n → ℕ) (e : ℕ) :
    ∀ (remaining i : ℕ) (h : i + remaining = n) (acc : ℕ),
      triangleRowsLoop (fun b i' j' => b ||| g i' j')
        remaining i h acc % 2 ^ e = 0 ↔
      (acc % 2 ^ e = 0 ∧ ∀ (r : ℕ) (hr : r < n), i ≤ r →
        ∀ (c : ℕ) (hc : c < n), r ≤ c →
          g ⟨r, hr⟩ ⟨c, hc⟩ % 2 ^ e = 0) := by
  intro remaining
  induction remaining with
  | zero =>
      intro i h acc
      rw [triangleRowsLoop]
      constructor
      · intro hacc
        refine ⟨hacc, ?_⟩
        intro r hr hir c hc hrc
        omega
      · rintro ⟨hacc, _⟩
        exact hacc
  | succ remaining ih =>
      intro i h acc
      have hi : i < n := by omega
      rw [triangleRowsLoop]
      simp only [triangleRow]
      rw [ih (i + 1) (by omega)]
      rw [triangleRowLoop_or_mod_zero]
      have hsplit := forallRowsFromSucc
        (fun r : Fin n => ∀ (c : ℕ) (hc : c < n), r.val ≤ c →
          g r ⟨c, hc⟩ % 2 ^ e = 0) hi
      constructor
      · rintro ⟨⟨hacc, hrow⟩, htail⟩
        refine ⟨hacc, ?_⟩
        apply hsplit.mpr
        constructor
        · exact hrow
        · exact htail
      · rintro ⟨hacc, hall⟩
        have hall' : ∀ (r : ℕ) (hr : r < n), i ≤ r →
            (∀ (c : ℕ) (hc : c < n), r ≤ c →
              g ⟨r, hr⟩ ⟨c, hc⟩ % 2 ^ e = 0) := by
          intro r hr hir
          exact hall r hr hir
        rcases hsplit.mp hall' with ⟨hrow, htail⟩
        exact ⟨⟨hacc, hrow⟩, htail⟩

theorem triangleFold_or_mod_zero_iff {n : ℕ}
    (g : Fin n → Fin n → ℕ) (e : ℕ) :
    triangleFold (fun b i j => b ||| g i j) 0 % 2 ^ e = 0 ↔
      ∀ i j, i.val ≤ j.val → g i j % 2 ^ e = 0 := by
  change triangleRowsLoop (fun b i j => b ||| g i j)
    n 0 (by omega) 0 % 2 ^ e = 0 ↔ _
  rw [triangleRowsLoop_or_mod_zero]
  simp only [Nat.zero_mod, true_and]
  constructor
  · intro h i j hij
    exact h i.val i.isLt (by omega) j.val j.isLt hij
  · intro h r hr _ c hc hrc
    exact h ⟨r, hr⟩ ⟨c, hc⟩ hrc

theorem aggregateFormBits_mod_two_pow_eq_zero_iff {n w e : ℕ}
    (Q : FormalQuadraticForm n w) :
    aggregateFormBits Q % 2 ^ e = 0 ↔ ∀ p : CoefficientIndex n,
      (Q p).val % 2 ^ e = 0 := by
  rw [aggregateFormBits, triangleFold_or_mod_zero_iff]
  constructor
  · intro h p
    induction p using Sym2.ind with
    | _ i j =>
        by_cases hij : i.val ≤ j.val
        · exact h i j hij
        · have hji : j.val ≤ i.val := by omega
          simpa only [Sym2.eq_swap] using h j i hji
  · intro h i j hij
    exact h s(i, j)

private theorem ctzSearch_spec {x lo hi : ℕ} (hx : x ≠ 0)
    (hlo : lo ≤ x.factorization 2) (hhi : x.factorization 2 < hi) :
    ctzSearch x lo hi = x.factorization 2 := by
  let v := x.factorization 2
  have hsearch : ∀ {lo hi : ℕ}, lo ≤ v → v < hi →
      ctzSearch x lo hi = v := by
    intro lo hi hvlo hvhi
    induction hdiff : hi - lo using Nat.strong_induction_on generalizing lo hi with
    | ind d ih =>
        unfold ctzSearch
        split_ifs with hstop
        · omega
        · dsimp
          let mid := lo + (hi - lo) / 2
          have hloMid : lo < mid := by dsimp [mid]; omega
          have hmidHi : mid < hi := by dsimp [mid]; omega
          by_cases hlow : lowBitsZero x mid = true
          · have hdiv : 2 ^ mid ∣ x :=
              (lowBitsZero_eq_true_iff_dvd x mid).mp hlow
            have hmidV : mid ≤ v := by
              dsimp [v]
              exact (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp hdiv
            have hnewDiff : hi - mid < d := by omega
            have hrec := ih (hi - mid) hnewDiff (lo := mid) (hi := hi)
              hmidV hvhi rfl
            simpa [mid, hlow, v] using hrec
          · have hnotDvd : ¬2 ^ mid ∣ x := by
              intro hdiv
              exact hlow ((lowBitsZero_eq_true_iff_dvd x mid).mpr hdiv)
            have hvMid : v < mid := by
              by_contra h
              have hle : mid ≤ v := by omega
              exact hnotDvd
                ((Nat.prime_two.pow_dvd_iff_le_factorization hx).mpr hle)
            have hnewDiff : mid - lo < d := by omega
            have hrec := ih (mid - lo) hnewDiff (lo := lo) (hi := mid)
              hvlo hvMid rfl
            simpa [mid, hlow, v] using hrec
  exact hsearch hlo hhi

theorem ctzBounded_eq_truncatedFactorization (w x : ℕ) :
    ctzBounded w x = min w (if x = 0 then w else x.factorization 2) := by
  unfold ctzBounded
  by_cases hmod : lowBitsZero x w = true
  ·
    simp [hmod]
    by_cases hx : x = 0
    · simp [hx]
    · have hdiv : 2 ^ w ∣ x :=
        (lowBitsZero_eq_true_iff_dvd x w).mp hmod
      have hwle : w ≤ x.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp hdiv
      simpa [hx] using hwle
  ·
    simp [hmod]
    have hx : x ≠ 0 := by
      intro hz
      subst x
      simp [lowBitsZero] at hmod
    have hvlt : x.factorization 2 < w := by
      by_contra h
      have hdiv : 2 ^ w ∣ x :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hx).mpr (by omega)
      exact hmod ((lowBitsZero_eq_true_iff_dvd x w).mpr hdiv)
    rw [ctzSearch_spec hx (Nat.zero_le _) hvlt]
    simpa [hx] using hvlt.le

theorem ctzBounded_le_width (w x : ℕ) : ctzBounded w x ≤ w := by
  rw [ctzBounded_eq_truncatedFactorization]
  exact min_le_left _ _

theorem le_ctzBounded_iff_dvd {w e x : ℕ} :
    e ≤ ctzBounded w x ↔ e ≤ w ∧ 2 ^ e ∣ x := by
  rw [ctzBounded_eq_truncatedFactorization]
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx]
    rw [le_min_iff]
    constructor
    · rintro ⟨hew, hef⟩
      exact ⟨hew, (Nat.prime_two.pow_dvd_iff_le_factorization hx).mpr hef⟩
    · rintro ⟨hew, hdvd⟩
      exact ⟨hew, (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp hdvd⟩

end Dyadic.RankOne
