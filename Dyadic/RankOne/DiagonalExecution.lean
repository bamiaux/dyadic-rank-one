module

public import Dyadic.RankOne.DenseInput

@[expose] public section

namespace Dyadic.RankOne

/-- A diagonal update execution returns its next accumulator and ghost charges.
The callback must derive all four fields from one source execution. -/
structure DiagonalUpdate (α : Type) where
  value : α
  steps : ℕ
  extraWords : ℕ
  reads : ℕ

/- The value is operational state. The remaining fields are ghost accounting
metadata and are not control words. -/
structure DiagonalRun (α : Type) where
  value : α
  steps : ℕ
  peak : ℕ
  reads : ℕ
  updates : ℕ

/-- Contract for one charged update. Its denotation and resource observations
refer to the same execution returning the new accumulator. `B` includes the
read value, temporaries, and any old/new accumulator overlap not in `words`. -/
structure DiagonalUpdateSpec {n : ℕ} {α : Type}
    (update : α → Fin n → DiagonalUpdate α)
    (denote : α → Fin n → α) (valid : α → Prop)
    (words : α → ℕ) (A B C R : ℕ) : Prop where
  footprint : ∀ a, valid a → words a ≤ A
  step : ∀ a i, valid a →
    let u := update a i
    u.value = denote a i ∧ valid u.value ∧
      u.steps ≤ C ∧ u.extraWords ≤ B ∧ u.reads = R

/-- Ordered mathematical diagonal fold, beginning at index `i` for `k`
remaining entries. -/
def diagonalFoldLoop {n : ℕ} {α : Type} (f : α → Fin n → α) :
    (k i : ℕ) → i + k = n → α → α
  | 0, _, _, a => a
  | k + 1, i, h, a =>
      diagonalFoldLoop f k (i + 1) (by omega) (f a ⟨i, by omega⟩)
termination_by k i _ _a => k

def diagonalFold {n : ℕ} {α : Type} (f : α → Fin n → α) (a : α) : α :=
  diagonalFoldLoop f n 0 (by omega) a

private theorem triangleRowLoop_offDiagonal {n : ℕ} {α : Type}
    (f : α → Fin n → α) (i : Fin n) :
    ∀ (k j : ℕ) (h : j + k = n), i.val < j → ∀ a,
      triangleRowLoop (fun a i' j' => if i' = j' then f a i' else a)
        i k j h a = a := by
  intro k
  induction k with
  | zero =>
      intro j h hij a
      simp [triangleRowLoop]
  | succ k ih =>
      intro j h hij a
      have hj : j < n := by omega
      have hne : i ≠ (⟨j, hj⟩ : Fin n) := by
        intro he
        have hv : i.val = j := by simpa using congrArg Fin.val he
        omega
      rw [triangleRowLoop]
      simp only [hne, ↓reduceIte]
      exact ih (j + 1) (by omega) (by omega) a

private theorem triangleRowLoop_diagonal {n : ℕ} {α : Type}
    (f : α → Fin n → α) (i : Fin n) :
    ∀ (k : ℕ) (h : i.val + k = n) (a : α),
      triangleRowLoop (fun a i' j' => if i' = j' then f a i' else a)
        i k i.val (by omega) a = f a i := by
  intro k
  cases k with
  | zero =>
      intro h a
      have : i.val = n := by omega
      omega
  | succ k =>
      intro h a
      have hi : i.val < n := i.isLt
      have hidx : (⟨i.val, hi⟩ : Fin n) = i := Fin.ext rfl
      rw [triangleRowLoop]
      simp only [hidx, ↓reduceIte]
      exact triangleRowLoop_offDiagonal f i k (i.val + 1) (by omega)
        (by omega) (f a i)

private theorem triangleRowsLoop_diagonal {n : ℕ} {α : Type}
    (f : α → Fin n → α) :
    ∀ (k i : ℕ) (h : i + k = n) (a : α),
      triangleRowsLoop (fun a i' j' => if i' = j' then f a i' else a)
        k i h a = diagonalFoldLoop f k i h a := by
  intro k
  induction k with
  | zero =>
      intro i h a
      simp [triangleRowsLoop, diagonalFoldLoop]
  | succ k ih =>
      intro i h a
      have hi : i < n := by omega
      have hindex : (⟨i, hi⟩ : Fin n).val = i := rfl
      have hlen : (⟨i, hi⟩ : Fin n).val + (n - i) = n := by
        rw [hindex]
        omega
      have hrow := triangleRowLoop_diagonal f (⟨i, hi⟩ : Fin n) (n - i)
        hlen a
      have hrow' : triangleRow (fun a i' j' => if i' = j' then f a i' else a)
          ⟨i, hi⟩ a = f a ⟨i, hi⟩ := by
        simpa [triangleRow] using hrow
      simp only [triangleRowsLoop, diagonalFoldLoop]
      rw [hrow', ih (i + 1) (by omega)]

/-- Folding a transition only at diagonal coordinates is the same ordered
one-dimensional fold. Off-diagonal visits leave the accumulator untouched. -/
theorem triangleFold_diagonal {n : ℕ} {α : Type}
    (f : α → Fin n → α) (a : α) :
    triangleFold (fun a i j => if i = j then f a i else a) a = diagonalFold f a := by
  change triangleRowsLoop _ n 0 (by omega) a = _
  rw [triangleRowsLoop_diagonal]
  rfl

/-- Three reusable control slots hold dimension, index/counter and program
point. Accumulator and update temporaries are counted separately. -/
def diagonalControlWords : ℕ := 3

/-- Tail-recursive traversal of the diagonal indices in increasing order. -/
def diagonalExecuteLoop {n : ℕ} {α : Type}
    (update : α → Fin n → DiagonalUpdate α) (words : α → ℕ) :
    (k i : ℕ) → i + k = n → DiagonalRun α → DiagonalRun α
  | 0, _, _, s =>
      { s with steps := s.steps + 2, peak := max s.peak (diagonalControlWords + words s.value) }
  | k + 1, i, h, s =>
      let u := update s.value ⟨i, by omega⟩
      diagonalExecuteLoop update words k (i + 1) (by omega)
        ⟨u.value, s.steps + 4 + u.steps,
          max s.peak (diagonalControlWords + words s.value + u.extraWords),
          s.reads + u.reads, s.updates + 1⟩
termination_by k i _ _s => k

def diagonalExecute {n : ℕ} {α : Type}
    (update : α → Fin n → DiagonalUpdate α) (words : α → ℕ)
    (a : α) : DiagonalRun α :=
  diagonalExecuteLoop update words n 0 (by omega) ⟨a, 3, 3 + words a, 0, 0⟩

theorem diagonal_control_bounds {n i k : ℕ} (h : i + k = n) :
    i ≤ n ∧ k ≤ n ∧ (0 < k → i < n ∧ i + 1 ≤ n) := by omega

theorem diagonal_control_word_bound {n x : ℕ} (h : x ≤ n) :
    x < 2 ^ Nat.clog 2 (n + 1) :=
  (Nat.lt_succ_of_le h).trans_le (Nat.le_pow_clog Nat.one_lt_two (n + 1))

private theorem diagonalExecuteLoop_spec {n : ℕ} {α : Type}
    {u : α → Fin n → DiagonalUpdate α} {f P words A B C R}
    (H : DiagonalUpdateSpec u f P words A B C R)
    (k i : ℕ) (h : i + k = n) (s : DiagonalRun α) (hs : P s.value) :
    let t := diagonalExecuteLoop u words k i h s
    t.value = diagonalFoldLoop f k i h s.value ∧ P t.value ∧
      t.steps ≤ s.steps + 2 + (4 + C) * k ∧
      t.peak ≤ max s.peak (diagonalControlWords + A + B) ∧
      t.reads = s.reads + R * k ∧ t.updates = s.updates + k := by
  induction k generalizing i s with
  | zero =>
      simp only [diagonalExecuteLoop, diagonalFoldLoop, Nat.mul_zero, Nat.add_zero]
      refine ⟨trivial, hs, ?_, ?_, trivial, trivial⟩
      · omega
      · simp only [max_le_iff]
        constructor
        · exact le_max_left _ _
        · have hw := H.footprint _ hs
          have hword : diagonalControlWords + words s.value ≤ diagonalControlWords + A + B := by
            omega
          exact hword.trans (le_max_right _ _)
  | succ k ih =>
      let index : Fin n := ⟨i, by omega⟩
      let v := u s.value index
      have hv := H.step s.value index hs
      change v.value = f s.value index ∧ P v.value ∧
        v.steps ≤ C ∧ v.extraWords ≤ B ∧ v.reads = R at hv
      let s' : DiagonalRun α :=
        ⟨v.value, s.steps + 4 + v.steps,
          max s.peak (diagonalControlWords + words s.value + v.extraWords),
          s.reads + v.reads, s.updates + 1⟩
      have ht := ih (i + 1) (by omega) s' hv.2.1
      dsimp only at ht ⊢
      simp only [diagonalExecuteLoop, diagonalFoldLoop]
      refine ⟨?_, ht.2.1, ?_, ?_, ?_, ?_⟩
      · rw [ht.1]
        exact congrArg (diagonalFoldLoop f k (i + 1) _) hv.1
      · have hs' := ht.2.2.1
        change (diagonalExecuteLoop u words k (i + 1) _ s').steps ≤ _ at hs'
        calc
          (diagonalExecuteLoop u words k (i + 1) _ s').steps ≤
              s'.steps + 2 + (4 + C) * k := hs'
          _ = s.steps + 4 + v.steps + 2 + (4 + C) * k := by simp [s']
          _ ≤ s.steps + 2 + ((4 + C) * k + (4 + C)) := by omega
          _ = s.steps + 2 + (4 + C) * (k + 1) := by rw [Nat.mul_succ]
      · have hp := ht.2.2.2.1
        change (diagonalExecuteLoop u words k (i + 1) _ s').peak ≤ _ at hp
        have hw := H.footprint _ hs
        have hpeak : s'.peak ≤ max s.peak (diagonalControlWords + A + B) := by
          dsimp [s']
          exact max_le_max (le_rfl) (by omega)
        exact hp.trans (max_le hpeak (le_max_right _ _))
      · rw [ht.2.2.2.2.1, Nat.mul_succ]
        simp only [s', hv.2.2.2.2]
        omega
      · rw [ht.2.2.2.2.2]
        simp [s']
        omega

theorem diagonalExecute_spec {n : ℕ} {α : Type}
    {u : α → Fin n → DiagonalUpdate α} {f P words A B C R}
    (H : DiagonalUpdateSpec u f P words A B C R) (a : α) (ha : P a) :
    let t := diagonalExecute u words a
    t.value = diagonalFold f a ∧ P t.value ∧
      t.steps ≤ 5 + (4 + C) * n ∧
      t.peak ≤ 3 + A + B ∧ t.reads = R * n ∧ t.updates = n := by
  have ht := diagonalExecuteLoop_spec H n 0 (by omega) ⟨a, 3, 3 + words a, 0, 0⟩ ha
  dsimp only at ht
  refine ⟨ht.1, ht.2.1, ?_, ?_, ?_, ?_⟩
  · have hs := ht.2.2.1
    change (diagonalExecuteLoop u words n 0 _ ⟨a, 3, 3 + words a, 0, 0⟩).steps ≤ _ at hs
    simpa [diagonalExecute] using hs
  · have hp := ht.2.2.2.1
    have hw := H.footprint a ha
    have hmax : max (3 + words a) (diagonalControlWords + A + B) ≤ 3 + A + B := by
      apply max_le
      · omega
      · rfl
    have := hp.trans hmax
    simpa [diagonalExecute, diagonalControlWords] using this
  · simpa [diagonalExecute] using ht.2.2.2.2.1
  · simpa [diagonalExecute] using ht.2.2.2.2.2

/-- A first-match probe returns its value and charges from the same access. -/
structure DiagonalProbe where
  value : Bool
  steps : ℕ
  extraWords : ℕ
  reads : ℕ

/-- Contract for one charged diagonal predicate evaluation. -/
structure DiagonalProbeSpec {n : ℕ}
    (probe : Fin n → DiagonalProbe) (hit : Fin n → Bool)
    (B C R : ℕ) : Prop where
  step : ∀ i, let p := probe i
    p.value = hit i ∧ p.steps ≤ C ∧ p.extraWords ≤ B ∧ p.reads = R

def diagonalFindStep {n : ℕ} (hit : Fin n → Bool)
    (a : Option (Fin n)) (i : Fin n) : Option (Fin n) :=
  match a with
  | some j => some j
  | none => if hit i then some i else none

/-- Charged selection step of a first-match update, after the probe itself
has been evaluated: inspect the accumulator tag, branch on the accumulator
and the stored hit bit, and write the selected option. The probe is evaluated
on every visit, including after a hit, so its steps are always the full
`probe.steps`; this charge is the only post-probe selection work. The loop
handoff that follows is charged by `diagonalExecuteLoop` itself. -/
def diagonalFindSelectionSteps : ℕ := 3

/-- A charged first-match update preserves the earliest successful diagonal
index in its option accumulator. -/
def diagonalFindUpdate {n : ℕ} (probe : Fin n → DiagonalProbe)
    (a : Option (Fin n)) (i : Fin n) : DiagonalUpdate (Option (Fin n)) :=
  let p := probe i
  let next := match a with
    | some j => some j
    | none => if p.value then some i else none
  ⟨next, p.steps + diagonalFindSelectionSteps, p.extraWords, p.reads⟩

theorem diagonalFindUpdate_spec {n : ℕ}
    {probe : Fin n → DiagonalProbe} {hit : Fin n → Bool}
    {B C R retainedWords : ℕ}
    (H : DiagonalProbeSpec probe hit B C R) :
    DiagonalUpdateSpec (diagonalFindUpdate probe) (diagonalFindStep hit)
      (fun _ : Option (Fin n) => True) (fun _ => 1 + retainedWords)
      (1 + retainedWords) B (C + diagonalFindSelectionSteps) R := by
  constructor
  · intro a _
    exact le_rfl
  · intro a i _
    have hp := H.step i
    dsimp only at hp
    cases a with
    | some j =>
        refine ⟨rfl, trivial, ?_, hp.2.2.1, hp.2.2.2⟩
        change (probe i).steps + diagonalFindSelectionSteps ≤
          C + diagonalFindSelectionSteps
        omega
    | none =>
        refine ⟨?_, trivial, ?_, hp.2.2.1, hp.2.2.2⟩
        · simp [diagonalFindUpdate, diagonalFindStep, hp.1]
        · change (probe i).steps + diagonalFindSelectionSteps ≤
            C + diagonalFindSelectionSteps
          omega

/-- One ordered diagonal scan. It reuses index, count and program slots; the
option accumulator records only the first matching index. -/
def diagonalFindExecute {n : ℕ} (probe : Fin n → DiagonalProbe)
    (retainedWords : ℕ) : DiagonalRun (Option (Fin n)) :=
  diagonalExecute (diagonalFindUpdate probe) (fun _ => 1 + retainedWords) none

private theorem diagonalFoldLoop_some {n : ℕ} (hit : Fin n → Bool)
    (a : Fin n) : ∀ k i (h : i + k = n),
      diagonalFoldLoop (diagonalFindStep hit) k i h (some a) = some a
  | 0, _, _ => by simp [diagonalFoldLoop]
  | k + 1, i, h => by
      simp only [diagonalFoldLoop, diagonalFindStep]
      exact diagonalFoldLoop_some hit a k (i + 1) (by omega)

/-- Prefix characterization of the ordered first-match fold. -/
theorem diagonalFold_firstMatch_spec {n : ℕ} (hit : Fin n → Bool) :
    ∀ (k i : ℕ) (h : i + k = n),
      (∀ j, diagonalFoldLoop (diagonalFindStep hit) k i h none = some j →
        hit j = true ∧ ∀ q, i ≤ q → ∀ hq : q < j.val,
          hit ⟨q, lt_trans hq j.isLt⟩ = false) ∧
      (diagonalFoldLoop (diagonalFindStep hit) k i h none = none →
        ∀ j, i ≤ j → ∀ hjk : j < i + k,
          hit ⟨j, hjk.trans_eq h⟩ = false) := by
  intro k
  induction k with
  | zero =>
      intro i h
      constructor
      · intro j hj
        simp [diagonalFoldLoop] at hj
      · intro _ j hij hjk
        omega
  | succ k ih =>
      intro i h
      have hi : i < n := by omega
      let ix : Fin n := ⟨i, hi⟩
      have hix : (⟨i, by omega⟩ : Fin n) = ix := Fin.ext rfl
      by_cases hhit : hit ix = true
      · have hfold : diagonalFoldLoop (diagonalFindStep hit) (k + 1) i h none =
            some ix := by
          simp [diagonalFoldLoop, diagonalFindStep, hix, hhit]
          exact diagonalFoldLoop_some hit ix k (i + 1) (by omega)
        constructor
        · intro j hj
          have hjx : j = ix := Option.some.inj (hj.symm.trans hfold)
          subst j
          refine ⟨hhit, ?_⟩
          intro q hiq hq
          have hxval : ix.val = i := rfl
          omega
        · intro hn j hij hj
          rw [hfold] at hn
          cases hn
      · have hhit' : hit ix = false := Bool.eq_false_iff.mpr hhit
        have hfold : diagonalFoldLoop (diagonalFindStep hit) (k + 1) i h none =
            diagonalFoldLoop (diagonalFindStep hit) k (i + 1) (by omega) none := by
          simp [diagonalFoldLoop, diagonalFindStep, hix, hhit']
        have ht := ih (i + 1) (by omega)
        constructor
        · intro j hj
          have hj' : diagonalFoldLoop (diagonalFindStep hit) k (i + 1) (by omega) none =
              some j := hfold.symm.trans hj
          rcases ht.1 j hj' with ⟨htrue, hprefix⟩
          refine ⟨htrue, ?_⟩
          intro q hiq hq
          by_cases hqi : q = i
          · subst q
            exact hhit'
          · exact hprefix q (by omega) hq
        · intro hn j hij hj
          by_cases hji : j = i
          · subst j
            exact hhit'
          · apply ht.2
            · exact hfold.symm.trans hn
            · omega
            · omega

/-- The triangleFindDiagonal reference visits its diagonal matches in exactly
the same increasing-index order as diagonalFold. -/
theorem triangleFindDiagonal_eq_diagonalFold {n : ℕ} (hit : Fin n → Bool) :
    triangleFindDiagonal? hit = diagonalFold (diagonalFindStep hit) none := by
  let q := fun i j : Fin n => decide (i = j) && hit i
  let g : Option (Fin n × Fin n) → Option (Fin n) := Option.map Prod.fst
  let f : Option (Fin n) → Fin n → Option (Fin n) := diagonalFindStep hit
  let h : Option (Fin n) → Fin n → Fin n → Option (Fin n) :=
    fun a i j => if i = j then f a i else a
  have hstep : ∀ a i j, g (triangleFindStep q a i j) = h (g a) i j := by
    intro a i j
    cases a with
    | some ij => simp [g, h, f, triangleFindStep, diagonalFindStep]
    | none =>
        by_cases hij : i = j
        · subst j
          simp [g, h, f, q, triangleFindStep, diagonalFindStep]
        · simp [g, h, f, q, triangleFindStep, diagonalFindStep, hij]
  have hh := triangleFold_hom (triangleFindStep q) g h none hstep
  unfold triangleFindDiagonal? triangleFind?
  change g (triangleFold (triangleFindStep q) none) = diagonalFold f none
  rw [hh, triangleFold_diagonal]
  rfl

theorem diagonalFindExecute_spec {n : ℕ}
    {probe : Fin n → DiagonalProbe} {hit : Fin n → Bool}
    {B C R retainedWords : ℕ}
    (H : DiagonalProbeSpec probe hit B C R) :
    let t := diagonalFindExecute probe retainedWords
    t.value = diagonalFold (diagonalFindStep hit) none ∧
      (∀ i, t.value = some i → hit i = true ∧
        ∀ j (hji : j < i.val), hit ⟨j, lt_trans hji i.isLt⟩ = false) ∧
      (t.value = none → ∀ i, hit i = false) ∧
      t.steps ≤ 5 + (4 + (C + diagonalFindSelectionSteps)) * n ∧
      t.peak ≤ 4 + retainedWords + B ∧ t.reads = R * n ∧ t.updates = n := by
  let u := diagonalFindUpdate probe
  have hupdate := diagonalFindUpdate_spec (retainedWords := retainedWords) H
  have hs := diagonalExecute_spec
    (u := diagonalFindUpdate probe) (f := diagonalFindStep hit)
    (P := fun _ : Option (Fin n) => True)
    (words := fun _ => 1 + retainedWords) (A := 1 + retainedWords)
    (B := B) (C := C + diagonalFindSelectionSteps) (R := R) hupdate none (by trivial)
  have hp := diagonalFold_firstMatch_spec hit n 0 (by omega)
  dsimp only [u] at hs
  dsimp only [diagonalFindExecute]
  refine ⟨hs.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hloop := hs.1.symm.trans hi
    change diagonalFoldLoop (diagonalFindStep hit) n 0 (by omega) none = some i at hloop
    rcases hp.1 i hloop with ⟨hmatch, hprefix⟩
    exact ⟨hmatch, fun j hj => hprefix j (Nat.zero_le _) hj⟩
  · intro hn i
    have hloop := hs.1.symm.trans hn
    change diagonalFoldLoop (diagonalFindStep hit) n 0 (by omega) none = none at hloop
    exact hp.2 hloop i (by omega) (by omega)
  · exact hs.2.2.1
  · have hpeak := hs.2.2.2.1
    omega
  · exact hs.2.2.2.2.1
  · exact hs.2.2.2.2.2


end Dyadic.RankOne
