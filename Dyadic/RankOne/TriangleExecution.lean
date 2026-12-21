module

public import Dyadic.RankOne.DenseInput

@[expose] public section

namespace Dyadic.RankOne

/-- An update returns its value and ghost observations from its source execution.
Extra words include any overlap of the old and new accumulator. -/
structure TriangleUpdate (α : Type) where
  value : α
  steps : ℕ
  extraWords : ℕ
  reads : ℕ

structure TriangleRun (α : Type) where
  value : α
  steps : ℕ
  peak : ℕ
  reads : ℕ
  updates : ℕ

/-- The caller supplies the semantics of a charged update. This contract
composes its observations and requires a separate justification of its primitive
charges and slot usage. -/
structure TriangleUpdateSpec {n : ℕ} {α : Type}
    (update : α → Fin n → Fin n → TriangleUpdate α)
    (denote : α → Fin n → Fin n → α) (valid : α → Prop)
    (words : α → ℕ) (A B C R : ℕ) : Prop where
  footprint : ∀ a, valid a → words a ≤ A
  step : ∀ a i j, valid a → i ≤ j →
    let u := update a i j
    u.value = denote a i j ∧ valid u.value ∧
      u.steps ≤ C ∧ u.extraWords ≤ B ∧ u.reads = R

/-- Variant for callbacks whose logical read count depends on the coordinate.
The bound applies to each actual callback execution; all other parts of the
contract are identical to `TriangleUpdateSpec`. -/
structure TriangleUpdateBoundSpec {n : ℕ} {α : Type}
    (update : α → Fin n → Fin n → TriangleUpdate α)
    (denote : α → Fin n → Fin n → α) (valid : α → Prop)
    (words : α → ℕ) (A B C R : ℕ) : Prop where
  footprint : ∀ a, valid a → words a ≤ A
  step : ∀ a i j, valid a → i ≤ j →
    let u := update a i j
    u.value = denote a i j ∧ valid u.value ∧
      u.steps ≤ C ∧ u.extraWords ≤ B
  read_bound : ∀ a i j, valid a → i ≤ j → (update a i j).reads ≤ R

/-- Live slots in a row: dimension, row, column, remaining rows and columns,
and program point. Control updates reuse their slots. -/
def triangleRowSlots : ℕ := 6

/-- The row loop charges its check, branch, increment, decrement and handoff
on a visit, and check, branch and return at row exit. -/
def triangleRunRow {n : ℕ} {α : Type}
    (update : α → Fin n → Fin n → TriangleUpdate α) (words : α → ℕ)
    (i : Fin n) : (k j : ℕ) → j + k = n → i.val ≤ j → TriangleRun α → TriangleRun α
  | 0, _, _, _, s =>
    { s with steps := s.steps + 3, peak := max s.peak (triangleRowSlots + words s.value) }
  | k + 1, j, h, hij, s =>
    let u := update s.value i ⟨j, by omega⟩
    triangleRunRow update words i k (j + 1) (by omega) (by omega)
      ⟨u.value, s.steps + 5 + u.steps,
        max s.peak (triangleRowSlots + words s.value + u.extraWords),
        s.reads + u.reads, s.updates + 1⟩

/-- The outer loop charges check, branch, column initialization, remaining
column setup, row entry, row increment, row decrement and handoff. -/
def triangleRunRows {n : ℕ} {α : Type}
    (update : α → Fin n → Fin n → TriangleUpdate α) (words : α → ℕ) :
    (k i : ℕ) → i + k = n → TriangleRun α → TriangleRun α
  | 0, _, _, s =>
    { s with steps := s.steps + 3, peak := max s.peak (4 + words s.value) }
  | k + 1, i, h, s =>
    let row := triangleRunRow update words ⟨i, by omega⟩ (k + 1) i h (by rfl)
      { s with steps := s.steps + 8, peak := max s.peak (4 + words s.value) }
    triangleRunRows update words k (i + 1) (by omega) row

/-- Initialize the row index, remaining rows and program point. The immutable
input is excluded. Steps, reads, updates and peak are ghost metadata. -/
def triangleExecute {n : ℕ} {α : Type}
    (update : α → Fin n → Fin n → TriangleUpdate α) (words : α → ℕ)
    (a : α) : TriangleRun α :=
  triangleRunRows update words n 0 (by omega) ⟨a, 3, 4 + words a, 0, 0⟩

theorem triangle_control_bounds {n i j rows cols : ℕ}
    (hr : i + rows = n) (hc : j + cols = n) (hij : i ≤ j) :
    i ≤ n ∧ j ≤ n ∧ rows ≤ n ∧ cols ≤ n ∧
      (0 < cols → i ≤ j ∧ j < n ∧ j + 1 ≤ n) ∧
      (0 < rows → i + 1 ≤ n) := by omega

theorem triangle_control_word_bound {n x : ℕ} (h : x ≤ n) :
    x < 2 ^ Nat.clog 2 (n + 1) :=
  (Nat.lt_succ_of_le h).trans_le (Nat.le_pow_clog Nat.one_lt_two (n + 1))

private theorem triangleRunRow_spec {n : ℕ} {α : Type}
    {u : α → Fin n → Fin n → TriangleUpdate α} {f P words A B C R}
    (H : TriangleUpdateSpec u f P words A B C R) (i : Fin n)
    (k j : ℕ) (h : j + k = n) (hij : i.val ≤ j) (s : TriangleRun α) (hs : P s.value) :
    let t := triangleRunRow u words i k j h hij s
    t.value = triangleRowLoop f i k j h s.value ∧ P t.value ∧
      t.steps ≤ s.steps + 3 + (5 + C) * k ∧
      t.peak ≤ max s.peak (triangleRowSlots + A + B) ∧
      t.reads = s.reads + R * k ∧ t.updates = s.updates + k := by
  induction k generalizing j s with
  | zero =>
    simp only [triangleRunRow, triangleRowLoop, hs, Nat.mul_zero, Nat.add_zero, le_refl, true_and, and_true]
    apply max_le_max (le_refl _)
    have := H.footprint _ hs
    omega
  | succ k ih =>
    let v := u s.value i ⟨j, by omega⟩
    have hv := H.step s.value i ⟨j, by omega⟩ hs hij
    change v.value = _ ∧ P v.value ∧ v.steps ≤ C ∧ v.extraWords ≤ B ∧ v.reads = R at hv
    let s' : TriangleRun α := ⟨v.value, s.steps + 5 + v.steps,
      max s.peak (triangleRowSlots + words s.value + v.extraWords),
      s.reads + v.reads, s.updates + 1⟩
    have ht := ih (j + 1) (by omega) (by omega) s' hv.2.1
    dsimp only at ht ⊢
    rw [triangleRunRow, triangleRowLoop]
    refine ⟨?_, ht.2.1, ?_, ?_, ?_, ?_⟩
    · rw [ht.1]; exact congrArg (triangleRowLoop f i k (j + 1) _) hv.1
    · change (triangleRunRow u words i k (j + 1) _ _ s').steps ≤ _
      rw [Nat.mul_succ]
      have := ht.2.2.1
      change _ ≤ s.steps + 5 + v.steps + 3 + (5 + C) * k at this
      omega
    · apply ht.2.2.2.1.trans
      simp only [s', max_le_iff]
      have := H.footprint _ hs
      exact ⟨⟨le_max_left .., le_trans (by omega) (le_max_right ..)⟩, le_max_right ..⟩
    · rw [ht.2.2.2.2.1, Nat.mul_succ]
      simp only [s', hv.2.2.2.2]
      omega
    · rw [ht.2.2.2.2.2]
      simp [s']
      omega

private theorem triangleRunRows_spec {n : ℕ} {α : Type}
    {u : α → Fin n → Fin n → TriangleUpdate α} {f P words A B C R}
    (H : TriangleUpdateSpec u f P words A B C R)
    (k i : ℕ) (h : i + k = n) (s : TriangleRun α) (hs : P s.value) :
    let t := triangleRunRows u words k i h s
    t.value = triangleRowsLoop f k i h s.value ∧ P t.value ∧
      t.steps ≤ s.steps + 3 + 11 * k + (5 + C) * triangular k ∧
      t.peak ≤ max s.peak (triangleRowSlots + A + B) ∧
      t.reads = s.reads + R * triangular k ∧ t.updates = s.updates + triangular k := by
  induction k generalizing i s with
  | zero =>
    simp only [triangleRunRows, triangleRowsLoop, triangular, hs, Nat.mul_zero, Nat.add_zero, le_refl, true_and, and_true]
    apply max_le_max (le_refl _)
    unfold triangleRowSlots
    have := H.footprint _ hs
    omega
  | succ k ih =>
    let s' := { s with steps := s.steps + 8, peak := max s.peak (4 + words s.value) }
    let row := triangleRunRow u words ⟨i, by omega⟩ (k + 1) i h (by rfl) s'
    have hr := triangleRunRow_spec H ⟨i, by omega⟩ (k + 1) i h (by rfl) s' hs
    dsimp only at hr
    have ht := ih (i + 1) (by omega) row hr.2.1
    dsimp only at ht ⊢
    rw [triangleRunRows, triangleRowsLoop]
    refine ⟨?_, ht.2.1, ?_, ?_, ?_, ?_⟩
    · rw [ht.1]
      congr 1
      simpa [triangleRow, show n - i = k + 1 by omega, s'] using hr.1
    · change (triangleRunRows u words k (i + 1) _ row).steps ≤ _
      rw [triangular, Nat.mul_succ 11]
      rw [Nat.mul_add (5 + C) (triangular k) (k + 1)]
      have h₁ := hr.2.2.1
      have h₂ := ht.2.2.1
      change row.steps ≤ s.steps + 8 + 3 + (5 + C) * (k + 1) at h₁
      omega
    · apply ht.2.2.2.1.trans
      apply max_le _ (le_max_right ..)
      apply hr.2.2.2.1.trans
      simp only [s', max_le_iff]
      have hf := H.footprint _ hs
      exact ⟨⟨le_max_left .., le_trans (by unfold triangleRowSlots; omega) (le_max_right ..)⟩,
        le_max_right ..⟩
    · rw [ht.2.2.2.2.1, hr.2.2.2.2.1, triangular]
      rw [Nat.mul_add R (triangular k) (k + 1)]
      dsimp only [s']
      omega
    · rw [ht.2.2.2.2.2, hr.2.2.2.2.2, triangular]
      dsimp only [s']
      omega

/-- Row execution for a variable-read callback. The read bound is accumulated
from the same `TriangleUpdate` values that update the accumulator. -/
private theorem triangleRunRow_bound_spec {n : ℕ} {α : Type}
    {u : α → Fin n → Fin n → TriangleUpdate α} {f P words A B C R}
    (H : TriangleUpdateBoundSpec u f P words A B C R) (i : Fin n)
    (k j : ℕ) (h : j + k = n) (hij : i.val ≤ j) (s : TriangleRun α) (hs : P s.value) :
    let t := triangleRunRow u words i k j h hij s
    t.value = triangleRowLoop f i k j h s.value ∧ P t.value ∧
      t.steps ≤ s.steps + 3 + (5 + C) * k ∧
      t.peak ≤ max s.peak (triangleRowSlots + A + B) ∧
      t.reads ≤ s.reads + R * k ∧ t.updates = s.updates + k := by
  induction k generalizing j s with
  | zero =>
    simp only [triangleRunRow, triangleRowLoop, hs, Nat.mul_zero,
      Nat.add_zero, le_refl, true_and, and_true]
    apply max_le_max (le_refl _)
    have := H.footprint _ hs
    omega
  | succ k ih =>
    let v := u s.value i ⟨j, by omega⟩
    have hv := H.step s.value i ⟨j, by omega⟩ hs hij
    change v.value = _ ∧ P v.value ∧ v.steps ≤ C ∧ v.extraWords ≤ B at hv
    have hr := H.read_bound s.value i ⟨j, by omega⟩ hs hij
    let s' : TriangleRun α := ⟨v.value, s.steps + 5 + v.steps,
      max s.peak (triangleRowSlots + words s.value + v.extraWords),
      s.reads + v.reads, s.updates + 1⟩
    have ht := ih (j + 1) (by omega) (by omega) s' hv.2.1
    dsimp only at ht ⊢
    rw [triangleRunRow, triangleRowLoop]
    refine ⟨?_, ht.2.1, ?_, ?_, ?_, ?_⟩
    · rw [ht.1]
      exact congrArg (triangleRowLoop f i k (j + 1) _) hv.1
    · change (triangleRunRow u words i k (j + 1) _ _ s').steps ≤ _
      rw [Nat.mul_succ]
      have hsteps := ht.2.2.1
      change _ ≤ s.steps + 5 + v.steps + 3 + (5 + C) * k at hsteps
      omega
    · apply ht.2.2.2.1.trans
      simp only [s', max_le_iff]
      have hf := H.footprint _ hs
      exact ⟨⟨le_max_left .., le_trans (by omega) (le_max_right ..)⟩,
        le_max_right ..⟩
    · have hreads := ht.2.2.2.2.1
      change (triangleRunRow u words i k (j + 1) _ _ s').reads ≤
        s.reads + v.reads + R * k at hreads
      dsimp only [s']
      have hreadBound := H.read_bound s.value i ⟨j, by omega⟩ hs hij
      change v.reads ≤ R at hreadBound
      calc
        (triangleRunRow u words i k (j + 1) _ _
            ⟨v.value, s.steps + 5 + v.steps,
              max s.peak (triangleRowSlots + words s.value + v.extraWords),
              s.reads + v.reads, s.updates + 1⟩).reads ≤
            s.reads + v.reads + R * k := hreads
        _ ≤ s.reads + R * (k + 1) := by rw [Nat.mul_succ]; omega
    · rw [ht.2.2.2.2.2]
      simp [s']
      omega

private theorem triangleRunRows_bound_spec {n : ℕ} {α : Type}
    {u : α → Fin n → Fin n → TriangleUpdate α} {f P words A B C R}
    (H : TriangleUpdateBoundSpec u f P words A B C R)
    (k i : ℕ) (h : i + k = n) (s : TriangleRun α) (hs : P s.value) :
    let t := triangleRunRows u words k i h s
    t.value = triangleRowsLoop f k i h s.value ∧ P t.value ∧
      t.steps ≤ s.steps + 3 + 11 * k + (5 + C) * triangular k ∧
      t.peak ≤ max s.peak (triangleRowSlots + A + B) ∧
      t.reads ≤ s.reads + R * triangular k ∧ t.updates = s.updates + triangular k := by
  induction k generalizing i s with
  | zero =>
    simp only [triangleRunRows, triangleRowsLoop, triangular, hs, Nat.mul_zero,
      Nat.add_zero, le_refl, true_and, and_true]
    apply max_le_max (le_refl _)
    unfold triangleRowSlots
    have := H.footprint _ hs
    omega
  | succ k ih =>
    let s' := { s with steps := s.steps + 8, peak := max s.peak (4 + words s.value) }
    let row := triangleRunRow u words ⟨i, by omega⟩ (k + 1) i h (by rfl) s'
    have hr := triangleRunRow_bound_spec H ⟨i, by omega⟩ (k + 1) i h (by rfl) s' hs
    dsimp only at hr
    have ht := ih (i + 1) (by omega) row hr.2.1
    dsimp only at ht ⊢
    rw [triangleRunRows, triangleRowsLoop]
    refine ⟨?_, ht.2.1, ?_, ?_, ?_, ?_⟩
    · rw [ht.1]
      congr 1
      simpa [triangleRow, show n - i = k + 1 by omega, s'] using hr.1
    · change (triangleRunRows u words k (i + 1) _ row).steps ≤ _
      rw [triangular, Nat.mul_succ 11]
      rw [Nat.mul_add (5 + C) (triangular k) (k + 1)]
      have h₁ := hr.2.2.1
      have h₂ := ht.2.2.1
      change row.steps ≤ s.steps + 8 + 3 + (5 + C) * (k + 1) at h₁
      omega
    · apply ht.2.2.2.1.trans
      apply max_le (hr.2.2.2.1.trans ?_) (le_max_right ..)
      simp only [s', max_le_iff]
      have hf := H.footprint _ hs
      exact ⟨⟨le_max_left .., le_trans (by unfold triangleRowSlots; omega) (le_max_right ..)⟩,
        le_max_right ..⟩
    · have htailReads := ht.2.2.2.2.1
      have hrowReads := hr.2.2.2.2.1
      calc
        (triangleRunRows u words k (i + 1) _ row).reads ≤
            row.reads + R * triangular k := htailReads
        _ ≤ s.reads + R * (k + 1) + R * triangular k := by
            dsimp [row, s'] at hrowReads ⊢
            exact Nat.add_le_add_right hrowReads _
        _ = s.reads + R * triangular (k + 1) := by
            rw [triangular, Nat.mul_add R (triangular k) (k + 1)]
            omega
    · rw [ht.2.2.2.2.2, hr.2.2.2.2.2, triangular]
      dsimp only [s']
      omega

/-- Full traversal contract for variable-read callbacks. It shares the same
control execution and resource proof as the exact-read contract. -/
theorem triangleExecute_bound_spec {n : ℕ} {α : Type}
    {u : α → Fin n → Fin n → TriangleUpdate α} {f P words A B C R}
    (H : TriangleUpdateBoundSpec u f P words A B C R) (a : α) (ha : P a) :
    let t := triangleExecute u words a
    t.value = triangleFold f a ∧ P t.value ∧
      t.steps ≤ 6 + 11 * n + (5 + C) * triangular n ∧
      t.peak ≤ 6 + A + B ∧ t.reads ≤ R * triangular n ∧
      t.updates = triangular n := by
  have ht := triangleRunRows_bound_spec H n 0 (by omega)
    ⟨a, 3, 4 + words a, 0, 0⟩ ha
  dsimp only at ht
  refine ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1.trans ?_, ?_, ?_⟩
  · have := H.footprint _ ha
    unfold triangleRowSlots
    exact max_le (by omega) (le_refl _)
  · simpa [triangleExecute] using ht.2.2.2.2.1
  · simpa [triangleExecute] using ht.2.2.2.2.2

theorem triangleExecute_spec {n : ℕ} {α : Type}
    {u : α → Fin n → Fin n → TriangleUpdate α} {f P words A B C R}
    (H : TriangleUpdateSpec u f P words A B C R) (a : α) (ha : P a) :
    let t := triangleExecute u words a
    t.value = triangleFold f a ∧ P t.value ∧
      t.steps ≤ 6 + 11 * n + (5 + C) * triangular n ∧
      t.peak ≤ 6 + A + B ∧ t.reads = R * triangular n ∧ t.updates = triangular n := by
  have ht := triangleRunRows_spec H n 0 (by omega) ⟨a, 3, 4 + words a, 0, 0⟩ ha
  dsimp only at ht
  refine ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1.trans ?_, ?_, ?_⟩
  · have := H.footprint _ ha
    unfold triangleRowSlots
    exact max_le (by omega) (le_refl _)
  · simpa [triangleExecute] using ht.2.2.2.2.1
  · simpa [triangleExecute] using ht.2.2.2.2.2

/-- One logical immutable read, OR, and accumulator replacement. The read
word and new accumulator may both coexist with the old accumulator. -/
def triangleOrUpdate {n w : ℕ} (Q : FormalQuadraticForm n w)
    (a : ℕ) (i j : Fin n) : TriangleUpdate ℕ :=
  let word := (Q s(i, j)).val
  let next := a ||| word
  ⟨next, 3, 2, 1⟩

theorem triangleOrUpdate_spec {n w : ℕ} (Q : FormalQuadraticForm n w) :
    TriangleUpdateSpec (triangleOrUpdate Q) (fun a i j => a ||| (Q s(i, j)).val)
      (fun a => a < 2 ^ w) (fun _ => 1) 1 2 3 1 := by
  constructor
  · intro a ha
    exact le_rfl
  · intro a i j ha hij
    have hb : (Q s(i,j)).val < 2 ^ w := ZMod.val_lt _
    exact ⟨rfl, Nat.or_lt_two_pow ha hb, le_rfl, le_rfl, rfl⟩

def aggregateFormBitsExecute {n w : ℕ} (Q : FormalQuadraticForm n w) : TriangleRun ℕ :=
  triangleExecute (triangleOrUpdate Q) (fun _ => 1) 0

theorem aggregateFormBitsExecute_spec {n w : ℕ} (Q : FormalQuadraticForm n w) :
    let t := aggregateFormBitsExecute Q
    t.value = aggregateFormBits Q ∧ t.value < 2 ^ w ∧
      t.steps ≤ 6 + 11 * n + 8 * (n * (n + 1) / 2) ∧ t.peak ≤ 9 ∧
      t.reads = n * (n + 1) / 2 ∧ t.updates = n * (n + 1) / 2 := by
  simpa [aggregateFormBitsExecute, aggregateFormBits, triangular_eq] using
    triangleExecute_spec (triangleOrUpdate_spec Q) 0 (Nat.two_pow_pos w)

end Dyadic.RankOne
