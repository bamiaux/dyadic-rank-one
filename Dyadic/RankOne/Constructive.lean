module

public import Dyadic.RankOne.Foundation
public import Dyadic.RankOne.CoupledNewton
public import Dyadic.RankOne.DenseInput
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Fold
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Constructive rank-one factorization

The implementation uses active-width reduction and one verified candidate.
It does not enumerate factorizations or square roots.
-/

namespace Dyadic.RankOne

abbrev Rw (w : ℕ) := DyadicRing w

/-- Truncated 2-adic valuation; zero has valuation equal to the width. -/
def dyadicVal {w : ℕ} (x : Rw w) : ℕ :=
  if x = 0 then w else x.val.factorization 2

@[simp] theorem dyadicVal_zero (w : ℕ) : dyadicVal (0 : Rw w) = w := by
  simp [dyadicVal]

theorem dyadicVal_of_ne_zero {w : ℕ} {x : Rw w} (hx : x ≠ 0) :
    dyadicVal x = x.val.factorization 2 := by
  simp [dyadicVal, hx]

theorem dyadicVal_le_width {w : ℕ} (_hw : 1 ≤ w) (x : Rw w) :
    dyadicVal x ≤ w := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [dyadicVal_of_ne_zero hx]
    have hv : x.val.factorization 2 ≤ w :=
      Nat.factorization_le_of_le_pow (Nat.le_of_lt (ZMod.val_lt x))
    exact hv

theorem dyadicVal_lt_width_of_ne_zero {w : ℕ} (_hw : 1 ≤ w)
    {x : Rw w} (hx : x ≠ 0) : dyadicVal x < w := by
  rw [dyadicVal_of_ne_zero hx]
  have hval : x.val ≠ 0 := (ZMod.val_ne_zero x).2 hx
  have hle : x.val.factorization 2 ≤ w :=
    Nat.factorization_le_of_le_pow (Nat.le_of_lt (ZMod.val_lt x))
  apply lt_of_le_of_ne hle
  intro heq
  have hdvd : 2 ^ w ∣ x.val := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hval]
    exact heq.symm.le
  exact hval (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x))

theorem dyadicVal_eq_width_iff {w : ℕ} (hw : 1 ≤ w) (x : Rw w) :
    dyadicVal x = w ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact (dyadicVal_lt_width_of_ne_zero hw hx).ne h
  · rintro rfl
    simp

theorem powTwo_dvd_val_iff_le_dyadicVal {w e : ℕ} (_hw : 1 ≤ w)
    (he : e ≤ w) (x : Rw w) :
    2 ^ e ∣ x.val ↔ e ≤ dyadicVal x := by
  by_cases hx : x = 0
  · subst x
    simp [dyadicVal_zero, he]
  · rw [dyadicVal_of_ne_zero hx]
    exact Nat.prime_two.pow_dvd_iff_le_factorization
      ((ZMod.val_ne_zero x).2 hx)

theorem isUnit_iff_odd_val {w : ℕ} (hw : 1 ≤ w) (x : Rw w) :
    IsUnit x ↔ Odd x.val := by
  calc
    IsUnit x ↔ ¬ 2 ∣ x.val := by
      simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two
          (Nat.lt_of_lt_of_le Nat.zero_lt_one hw) (a := x.val))
    _ ↔ ¬ Even x.val := (not_congr even_iff_two_dvd).symm
    _ ↔ Odd x.val := Nat.not_even_iff_odd

theorem dyadicVal_eq_zero_iff_isUnit {w : ℕ} (hw : 1 ≤ w)
    (x : Rw w) : dyadicVal x = 0 ↔ IsUnit x := by
  by_cases hx : x = 0
  · subst x
    rw [dyadicVal_zero]
    constructor
    · intro h
      exact False.elim ((Nat.ne_of_gt hw) h)
    · intro h
      have hodd := (isUnit_iff_odd_val hw (0 : Rw w)).mp h
      simp at hodd
  · rw [dyadicVal_of_ne_zero hx]
    rw [isUnit_iff_odd_val hw]
    rw [Nat.factorization_eq_zero_iff]
    simp only [Nat.prime_two, not_true_eq_false, false_or,
      (ZMod.val_ne_zero x).2 hx, or_false]
    exact (not_congr even_iff_two_dvd).symm.trans Nat.not_even_iff_odd

theorem dyadicVal_eq_zero_iff_odd {w : ℕ} (hw : 1 ≤ w) (x : Rw w) :
    dyadicVal x = 0 ↔ Odd x.val := by
  rw [dyadicVal_eq_zero_iff_isUnit hw, isUnit_iff_odd_val hw]

theorem dyadicVal_mul {w : ℕ} (_hw : 1 ≤ w) (x y : Rw w) :
    dyadicVal (x * y) = min w (dyadicVal x + dyadicVal y) := by
  by_cases hx : x = 0
  · subst x
    simp
  by_cases hy : y = 0
  · subst y
    simp
  rw [dyadicVal_of_ne_zero hx, dyadicVal_of_ne_zero hy]
  let s := x.val.factorization 2 + y.val.factorization 2
  have hfactor : (x.val * y.val).factorization 2 = s := by
    have h := Nat.factorization_mul
      ((ZMod.val_ne_zero x).2 hx) ((ZMod.val_ne_zero y).2 hy)
    exact congrFun (congrArg DFunLike.coe h) 2
  by_cases hs : s < w
  · have hprodne : x * y ≠ 0 := by
      intro hz
      have hmod : 2 ^ w ∣ x.val * y.val := by
        apply Nat.dvd_iff_mod_eq_zero.mpr
        simpa [ZMod.val_mul] using congrArg ZMod.val hz
      have hle : w ≤ (x.val * y.val).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization
          (mul_ne_zero ((ZMod.val_ne_zero x).2 hx)
            ((ZMod.val_ne_zero y).2 hy))).mp hmod
      rw [hfactor] at hle
      omega
    rw [dyadicVal_of_ne_zero hprodne, ZMod.val_mul]
    have hremne : x.val * y.val % 2 ^ w ≠ 0 :=
      by simpa [ZMod.val_mul] using (ZMod.val_ne_zero (x * y)).2 hprodne
    change (x.val * y.val % 2 ^ w).factorization 2 = min w s
    rw [min_eq_right hs.le]
    apply Nat.le_antisymm
    · by_contra hnot
      have hsucc : s + 1 ≤ (x.val * y.val % 2 ^ w).factorization 2 := by omega
      have hdvdRem : 2 ^ (s + 1) ∣ x.val * y.val % 2 ^ w :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hremne).2 hsucc
      have hsw : s + 1 ≤ w := by omega
      have hdvd : 2 ^ (s + 1) ∣ x.val * y.val :=
        (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 hsw)).1 hdvdRem
      have hle : s + 1 ≤ (x.val * y.val).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization
          (mul_ne_zero ((ZMod.val_ne_zero x).2 hx)
            ((ZMod.val_ne_zero y).2 hy))).1 hdvd
      rw [hfactor] at hle
      omega
    · have hraw : 2 ^ s ∣ x.val * y.val :=
        (Nat.prime_two.pow_dvd_iff_le_factorization
          (mul_ne_zero ((ZMod.val_ne_zero x).2 hx)
            ((ZMod.val_ne_zero y).2 hy))).2 (by rw [hfactor])
      have hrem : 2 ^ s ∣ x.val * y.val % 2 ^ w :=
        (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 hs.le)).2 hraw
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hremne).1 hrem
  · have hws : w ≤ s := le_of_not_gt hs
    have hraw : 2 ^ w ∣ x.val * y.val :=
      (Nat.prime_two.pow_dvd_iff_le_factorization
        (mul_ne_zero ((ZMod.val_ne_zero x).2 hx)
          ((ZMod.val_ne_zero y).2 hy))).2 (by rw [hfactor]; exact hws)
    have hz : x * y = 0 := by
      apply (ZMod.val_eq_zero (x * y)).1
      rw [ZMod.val_mul]
      exact Nat.mod_eq_zero_of_dvd hraw
    rw [hz, dyadicVal_zero]
    exact (min_eq_left hws).symm

theorem min_dyadicVal_le_add {w : ℕ} (hw : 1 ≤ w) (x y : Rw w) :
    min (dyadicVal x) (dyadicVal y) ≤ dyadicVal (x + y) := by
  let e := min (dyadicVal x) (dyadicVal y)
  have he : e ≤ w := (min_le_left _ _).trans (dyadicVal_le_width hw x)
  apply (powTwo_dvd_val_iff_le_dyadicVal hw he (x + y)).mp
  rw [ZMod.val_add]
  apply (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 he)).2
  exact dvd_add
    ((powTwo_dvd_val_iff_le_dyadicVal hw he x).mpr (min_le_left _ _))
    ((powTwo_dvd_val_iff_le_dyadicVal hw he y).mpr (min_le_right _ _))

theorem dyadicVal_pow_two {w e : ℕ} (_hw : 1 ≤ w) :
    dyadicVal (2 ^ e : Rw w) = min w e := by
  have hcast : (2 ^ e : Rw w) = ((2 ^ e : ℕ) : Rw w) := by norm_num
  by_cases he : e < w
  · have hlt : 2 ^ e < 2 ^ w :=
      (Nat.pow_lt_pow_iff_right Nat.one_lt_two).2 he
    have hne : (2 ^ e : Rw w) ≠ 0 := by
      rw [hcast]
      intro hz
      have hdvd : 2 ^ w ∣ 2 ^ e :=
        (ZMod.natCast_eq_zero_iff (2 ^ e) (2 ^ w)).mp hz
      exact (Nat.not_dvd_of_pos_of_lt (pow_pos (by decide) e) hlt) hdvd
    rw [dyadicVal_of_ne_zero hne, hcast, ZMod.val_natCast_of_lt hlt]
    rw [Nat.factorization_pow_self Nat.prime_two, min_eq_right he.le]
  · have hwe : w ≤ e := le_of_not_gt he
    have hz : (2 ^ e : Rw w) = 0 := by
      rw [hcast, ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow 2 hwe
    rw [hz, dyadicVal_zero, min_eq_left hwe]

def boundedMin (bound : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) : ℕ :=
  Finset.univ.fold min bound f

private theorem boundedMin_le_bound (bound : ℕ) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (f : ι → ℕ) :
    boundedMin bound f ≤ bound := by
  rw [boundedMin, Finset.fold_min_le]
  exact Or.inl le_rfl

private theorem boundedMin_le (bound : ℕ) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (i : ι) :
    boundedMin bound f ≤ f i := by
  rw [boundedMin, Finset.fold_min_le]
  exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

private theorem exists_eq_boundedMin (bound : ℕ) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (i₀ : ι) (f : ι → ℕ)
    (hf : ∀ i, f i ≤ bound) :
    ∃ i, f i = boundedMin bound f := by
  have hself : boundedMin bound f ≤ boundedMin bound f := le_rfl
  rw [boundedMin, Finset.fold_min_le] at hself
  rcases hself with hbound | ⟨i, _, hfi⟩
  · refine ⟨i₀, le_antisymm ((hf i₀).trans hbound) ?_⟩
    exact boundedMin_le bound f i₀
  · exact ⟨i, le_antisymm hfi (boundedMin_le bound f i)⟩

theorem le_boundedMin_iff {a bound : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (f : ι → ℕ) :
    a ≤ boundedMin bound f ↔ a ≤ bound ∧ ∀ i, a ≤ f i := by
  rw [boundedMin, Finset.le_fold_min]
  simp

/-- Truncated content of a vector. The empty vector has content `w`. -/
def vectorContent {n w : ℕ} (u : CoeffVector n w) : ℕ :=
  boundedMin w fun i => dyadicVal (u i)

/-- Truncated content of a formal form. -/
def formContentReference {n w : ℕ} (Q : FormalQuadraticForm n w) : ℕ :=
  boundedMin w fun ij : Fin n × Fin n =>
    dyadicVal (Q s(ij.1, ij.2))

/-- Compute truncated content by OR-ing all dense coefficients, then doing one
bounded trailing-zero search. -/
def formContentFast {n w : ℕ} (Q : FormalQuadraticForm n w) : ℕ :=
  ctzBounded w (aggregateFormBits Q)

theorem formContentFast_le_iff {n w a : ℕ} (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    a ≤ formContentFast Q ↔ a ≤ w ∧ ∀ p, a ≤ dyadicVal (Q p) := by
  rw [formContentFast, le_ctzBounded_iff_dvd, Nat.dvd_iff_mod_eq_zero,
    aggregateFormBits_mod_two_pow_eq_zero_iff]
  constructor
  · rintro ⟨haw, hp⟩
    refine ⟨haw, ?_⟩
    intro p
    have hdvd : 2 ^ a ∣ (Q p).val :=
      Nat.dvd_iff_mod_eq_zero.mpr (hp p)
    exact (powTwo_dvd_val_iff_le_dyadicVal hw haw (Q p)).mp hdvd
  · rintro ⟨haw, hp⟩
    refine ⟨haw, ?_⟩
    intro p
    have hdvd : 2 ^ a ∣ (Q p).val :=
      (powTwo_dvd_val_iff_le_dyadicVal hw haw (Q p)).mpr (hp p)
    exact Nat.dvd_iff_mod_eq_zero.mp hdvd

/-- Runtime form content uses the single aggregate OR and bounded CTZ scan. -/
def formContent {n w : ℕ} (Q : FormalQuadraticForm n w) : ℕ :=
  formContentFast Q

private theorem widthZeroCoefficient_eq_zero (x : Rw 0) : x = 0 := by
  apply (ZMod.val_eq_zero x).1
  have hlt := ZMod.val_lt x
  change x.val < 1 at hlt
  omega

theorem vectorContent_le_width {n w : ℕ} (u : CoeffVector n w) :
    vectorContent u ≤ w := boundedMin_le_bound w _

theorem vectorContent_coordinate_le {n w : ℕ} (u : CoeffVector n w)
    (i : Fin n) : vectorContent u ≤ dyadicVal (u i) := boundedMin_le w _ i

theorem le_vectorContent_iff {n w a : ℕ} (u : CoeffVector n w) :
    a ≤ vectorContent u ↔ a ≤ w ∧ ∀ i, a ≤ dyadicVal (u i) :=
  le_boundedMin_iff _

theorem formContent_le_width {n w : ℕ} (Q : FormalQuadraticForm n w) :
    formContent Q ≤ w := by
  exact ctzBounded_le_width w (aggregateFormBits Q)

theorem formContent_coefficient_le {n w : ℕ} (Q : FormalQuadraticForm n w)
    (p : CoefficientIndex n) : formContent Q ≤ dyadicVal (Q p) := by
  by_cases hw : 1 ≤ w
  · exact (formContentFast_le_iff hw Q (a := formContent Q)).mp le_rfl |>.2 p
  · have hw0 : w = 0 := by omega
    subst w
    have hQ : Q p = 0 := widthZeroCoefficient_eq_zero _
    simp [formContent, formContentFast, ctzBounded, hQ, dyadicVal_zero]

private theorem le_formContentReference_iff {n w a : ℕ}
    (Q : FormalQuadraticForm n w) :
    a ≤ formContentReference Q ↔ a ≤ w ∧ ∀ p, a ≤ dyadicVal (Q p) := by
  constructor
  · intro h
    refine ⟨h.trans (boundedMin_le_bound w _), ?_⟩
    intro p
    induction p using Sym2.ind with
    | _ i j => exact h.trans (boundedMin_le w _ (i, j))
  · rintro ⟨haw, hp⟩
    rw [formContentReference, le_boundedMin_iff]
    exact ⟨haw, fun ij => hp s(ij.1, ij.2)⟩

theorem formContentFast_eq_formContentReference {n w : ℕ} (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) : formContentFast Q = formContentReference Q := by
  apply Nat.le_antisymm
  · exact (le_formContentReference_iff Q).2 <|
      (formContentFast_le_iff (a := formContentFast Q) hw Q).mp le_rfl
  · exact (formContentFast_le_iff (a := formContentReference Q) hw Q).2 <|
      (le_formContentReference_iff Q).mp le_rfl

@[simp] theorem formContentFast_eq_formContent {n w : ℕ}
    (_hw : 1 ≤ w) (Q : FormalQuadraticForm n w) :
    formContentFast Q = formContent Q := rfl

theorem le_formContent_iff {n w a : ℕ} (Q : FormalQuadraticForm n w) :
    a ≤ formContent Q ↔ a ≤ w ∧ ∀ p, a ≤ dyadicVal (Q p) := by
  by_cases hw : 1 ≤ w
  · exact formContentFast_le_iff hw Q
  · have hw0 : w = 0 := by omega
    subst w
    have hQ : ∀ p, Q p = 0 := fun p => widthZeroCoefficient_eq_zero _
    simp [formContent, formContentFast, ctzBounded, hQ, dyadicVal_zero]
    intro ha p
    exact ha

theorem formContent_eq_width_iff_zero {n w : ℕ} (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) : formContent Q = w ↔ Q = 0 := by
  constructor
  · intro h
    funext p
    apply (dyadicVal_eq_width_iff hw (Q p)).mp
    apply le_antisymm (dyadicVal_le_width hw _)
    calc
      w = formContent Q := h.symm
      _ ≤ dyadicVal (Q p) := formContent_coefficient_le Q p
  · intro hQ
    subst Q
    apply le_antisymm (formContent_le_width 0)
    rw [le_formContent_iff]
    simp [dyadicVal_zero]

theorem exists_formContent_coeff {n w : ℕ} (hw : 1 ≤ w) (hn : 1 ≤ n)
    (Q : FormalQuadraticForm n w) :
    ∃ p, dyadicVal (Q p) = formContent Q := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨ij, hij⟩ := exists_eq_boundedMin w (i, i) _
    (fun ij : Fin n × Fin n =>
      dyadicVal_le_width hw (Q s(ij.1, ij.2)))
  exact ⟨s(ij.1, ij.2), hij.trans
    (formContentFast_eq_formContentReference hw Q).symm⟩

private theorem exists_coordinate_eq_vectorContent {n w : ℕ}
    (hw : 1 ≤ w) (hn : 1 ≤ n) (u : CoeffVector n w) :
    ∃ i, dyadicVal (u i) = vectorContent u := by
  classical
  obtain ⟨i, hi⟩ := exists_eq_boundedMin w (⟨0, by omega⟩ : Fin n) _
    (fun i => dyadicVal_le_width hw (u i))
  exact ⟨i, hi⟩

def PrimitiveVec {n w : ℕ} (u : CoeffVector n w) : Prop :=
  ∃ i, IsUnit (u i)

theorem vectorContent_eq_zero_iff_primitive {n w : ℕ} (hw : 1 ≤ w)
    (hn : 1 ≤ n) (u : CoeffVector n w) :
    vectorContent u = 0 ↔ PrimitiveVec u := by
  constructor
  · intro hc
    obtain ⟨i, hi⟩ := exists_coordinate_eq_vectorContent hw hn u
    refine ⟨i, (dyadicVal_eq_zero_iff_isUnit hw (u i)).mp ?_⟩
    exact hi.trans hc
  · rintro ⟨i, hi⟩
    apply Nat.eq_zero_of_le_zero
    calc
      vectorContent u ≤ dyadicVal (u i) := vectorContent_coordinate_le u i
      _ = 0 := (dyadicVal_eq_zero_iff_isUnit hw (u i)).mpr hi

private theorem isUnit_add_unit_nonunit {w : ℕ} (hw : 1 ≤ w)
    {a b : Rw w} (ha : IsUnit a) (hb : ¬ IsUnit b) : IsUnit (a + b) := by
  rw [isUnit_iff_odd_val hw] at ha hb ⊢
  have hbEven : Even b.val := Nat.not_odd_iff_even.mp hb
  by_contra hsum
  have hsumEven : Even (a + b).val := Nat.not_odd_iff_even.mp hsum
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hbEven
  obtain ⟨k, hk⟩ := hsumEven
  rw [ZMod.val_add] at hk
  have hdiv : 2 ∣ 2 ^ w := dvd_pow (dvd_refl 2) (by omega)
  have hraw : 2 ∣ a.val + b.val :=
    (Nat.dvd_mod_iff hdiv).mp ⟨k, by simpa [two_mul] using hk⟩
  rcases hraw with ⟨l, hl⟩
  omega

/-- Canonical reduction from a wider dyadic ring to a narrower one. -/
def reduce {w k : ℕ} (hk : k ≤ w) : Rw w →+* Rw k :=
  ZMod.castHom (Nat.pow_dvd_pow 2 hk) (Rw k)

@[simp] theorem reduce_apply {w k : ℕ} (hk : k ≤ w) (x : Rw w) :
    reduce hk x = (x.val : Rw k) := by
  rw [reduce, ZMod.castHom_apply, ZMod.cast_eq_val]

def weightedIntCast (w e : ℕ) : ℤ →+ Rw w where
  toFun z := (2 ^ e : Rw w) * (z : Rw w)
  map_zero' := by simp
  map_add' a b := by push_cast; ring

theorem weightedIntCast_modulus_zero {w e : ℕ} (he : e ≤ w) :
    weightedIntCast w e (2 ^ (w - e) : ℕ) = 0 := by
  change (2 ^ e : Rw w) *
      ((((2 ^ (w - e) : ℕ) : ℤ)) : Rw w) = 0
  rw [Int.cast_natCast]
  have hpow : (2 ^ e : Rw w) = ((2 ^ e : ℕ) : Rw w) := by norm_num
  rw [hpow, ← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le he]
  exact ZMod.natCast_self (2 ^ w)

/-- The canonical weighted lift from active width `w-e` to width `w`. -/
def scaleLift {w e : ℕ} (he : e ≤ w) : Rw (w - e) →+ Rw w :=
  ZMod.lift (2 ^ (w - e))
    ⟨weightedIntCast w e, weightedIntCast_modulus_zero he⟩

@[simp] theorem scaleLift_natCast {w e : ℕ} (he : e ≤ w) (a : ℕ) :
    scaleLift he (a : Rw (w - e)) = (2 ^ e : Rw w) * (a : Rw w) := by
  change ZMod.lift (2 ^ (w - e))
      ⟨weightedIntCast w e, weightedIntCast_modulus_zero he⟩
      (a : Rw (w - e)) = (2 ^ e : Rw w) * (a : Rw w)
  simpa [weightedIntCast] using
    ZMod.lift_coe (2 ^ (w - e))
      ⟨weightedIntCast w e, weightedIntCast_modulus_zero he⟩ (a : ℤ)

@[simp] theorem scaleLift_apply {w e : ℕ} (he : e ≤ w)
    (y : Rw (w - e)) :
    scaleLift he y = (2 ^ e : Rw w) * (y.val : Rw w) := by
  calc
    scaleLift he y = scaleLift he (y.val : Rw (w - e)) := by
      congr 1
      exact (ZMod.natCast_zmod_val y).symm
    _ = (2 ^ e : Rw w) * (y.val : Rw w) := scaleLift_natCast he _

@[simp] theorem scaleLift_zero {w e : ℕ} (he : e ≤ w) :
    scaleLift he (0 : Rw (w - e)) = 0 := by
  simp [scaleLift]

@[simp] theorem scaleLift_add {w e : ℕ} (he : e ≤ w)
    (x y : Rw (w - e)) :
    scaleLift he (x + y) = scaleLift he x + scaleLift he y := by
  simp [scaleLift]

/-- Exact division by `2^e`, computed from the canonical representative. -/
def exactDivPowTwo {w e : ℕ} (_he : e ≤ w) (x : Rw w) : Rw (w - e) :=
  ((x.val / 2 ^ e : ℕ) : Rw (w - e))

theorem exactDivPowTwo_spec {w e : ℕ} (he : e ≤ w) {x : Rw w}
    (hx : 2 ^ e ∣ x.val) :
    scaleLift he (exactDivPowTwo he x) = x := by
  rw [exactDivPowTwo, scaleLift_natCast]
  have hpow : (2 ^ e : Rw w) = ((2 ^ e : ℕ) : Rw w) := by norm_num
  rw [hpow, ← Nat.cast_mul, Nat.mul_div_cancel' hx, ZMod.natCast_zmod_val]

theorem exactDivPowTwo_scaleLift {w e : ℕ} (he : e ≤ w)
    (y : Rw (w - e)) : exactDivPowTwo he (scaleLift he y) = y := by
  rw [exactDivPowTwo, scaleLift_apply]
  have hylt : 2 ^ e * y.val < 2 ^ w := by
    calc
      2 ^ e * y.val < 2 ^ e * 2 ^ (w - e) :=
        (Nat.mul_lt_mul_left (pow_pos (by decide) e)).2 (ZMod.val_lt y)
      _ = 2 ^ w := by rw [← pow_add, Nat.add_sub_of_le he]
  have hpow : (2 ^ e : Rw w) = ((2 ^ e : ℕ) : Rw w) := by norm_num
  rw [hpow, ← Nat.cast_mul, ZMod.val_natCast_of_lt hylt,
    Nat.mul_div_cancel_left y.val (pow_pos (by decide) e),
    ZMod.natCast_zmod_val]

theorem scaleLift_injective {w e : ℕ} (he : e ≤ w) :
    Function.Injective (scaleLift he) := by
  intro x y h
  simpa only [exactDivPowTwo_scaleLift] using congrArg (exactDivPowTwo he) h

/-- Canonical representative lift to a wider ring. -/
def reprLift {w k : ℕ} (_hk : k ≤ w) (x : Rw k) : Rw w :=
  (x.val : Rw w)

@[simp] theorem reduce_reprLift {w k : ℕ} (hk : k ≤ w) (x : Rw k) :
    reduce hk (reprLift hk x) = x := by
  have hxw : x.val < 2 ^ w :=
    (ZMod.val_lt x).trans_le (Nat.pow_le_pow_right (by decide) hk)
  rw [reprLift, reduce_apply, ZMod.val_natCast_of_lt hxw,
    ZMod.natCast_zmod_val]

theorem scaleLift_mul_scaleLift {w a b : ℕ} (hab : a + b ≤ w)
    (x : Rw (w - a)) (y : Rw (w - b)) :
    scaleLift (show a ≤ w from le_trans (Nat.le_add_right a b) hab) x *
      scaleLift (show b ≤ w from le_trans (Nat.le_add_left b a) (by simpa [Nat.add_comm] using hab)) y =
      scaleLift hab
        (reduce (show w - (a + b) ≤ w - a by omega) x *
          reduce (show w - (a + b) ≤ w - b by omega) y) := by
  let k := w - (a + b)
  have hsource :
      reduce (show k ≤ w - a by omega) x *
          reduce (show k ≤ w - b by omega) y =
        ((x.val * y.val : ℕ) : Rw k) := by
    simp only [reduce_apply, Nat.cast_mul]
  rw [hsource, scaleLift_natCast, scaleLift_apply, scaleLift_apply]
  rw [pow_add]
  push_cast
  ring

@[simp] theorem scaleLift_mul_reprLift {w e : ℕ} (he : e ≤ w)
    (x y : Rw (w - e)) :
    scaleLift he (x * y) =
      scaleLift he x * reprLift (Nat.sub_le w e) y := by
  -- The unscaled factor is the b = 0 case of the same transport law.
  have h := scaleLift_mul_scaleLift (a := e) (b := 0) he x
    (reprLift (Nat.sub_le w e) y)
  have hid : reduce (le_refl (w - e)) x = x := by simp
  rw [reduce_reprLift, hid] at h
  simpa only [scaleLift_apply, Nat.add_zero, pow_zero, _root_.one_mul,
    ZMod.natCast_zmod_val] using h.symm

theorem formalProduct_scaleLift_reprLift {n w e : ℕ}
    (he : e ≤ w) (u v : CoeffVector n (w - e)) :
    formalProduct (fun i => scaleLift he (u i))
        (fun i => reprLift (Nat.sub_le w e) (v i)) =
      fun p => scaleLift he (formalProduct u v p) := by
  funext p
  induction p using Sym2.ind with
  | _ i j =>
    simp only [formalProduct_apply]
    split <;> simp only [scaleLift_add, scaleLift_mul_reprLift]

private theorem primitive_formalProduct {n w : ℕ} (hw : 1 ≤ w)
    {u v : CoeffVector n w} (hu : PrimitiveVec u) (hv : PrimitiveVec v) :
    ∃ p, IsUnit (formalProduct u v p) := by
  classical
  let su : Finset (Fin n) := Finset.univ.filter fun i => IsUnit (u i)
  let sv : Finset (Fin n) := Finset.univ.filter fun i => IsUnit (v i)
  have hsu : su.Nonempty := by
    obtain ⟨i, hi⟩ := hu
    exact ⟨i, by simp [su, hi]⟩
  have hsv : sv.Nonempty := by
    obtain ⟨j, hj⟩ := hv
    exact ⟨j, by simp [sv, hj]⟩
  let i := su.min' hsu
  let j := sv.min' hsv
  have hui : IsUnit (u i) := by
    have := su.min'_mem hsu
    simpa [su] using this
  have hvj : IsUnit (v j) := by
    have := sv.min'_mem hsv
    simpa [sv] using this
  by_cases hij : i = j
  · have hvi : IsUnit (v i) := by simpa [hij] using hvj
    exact ⟨s(i, i), by simpa [formalProduct_apply] using hui.mul hvi⟩
  · have hcross : IsUnit (u i * v j + u j * v i) := by
      apply isUnit_add_unit_nonunit hw (hui.mul hvj)
      intro hunit
      have hboth : IsUnit (u j) ∧ IsUnit (v i) := IsUnit.mul_iff.mp hunit
      rcases lt_or_gt_of_ne hij with hijlt | hjilt
      · have hji : j ≤ i := Finset.min'_le sv i (by simp [sv, hboth.2])
        exact (not_le_of_gt hijlt) hji
      · have hij' : i ≤ j := Finset.min'_le su j (by simp [su, hboth.1])
        exact (not_le_of_gt hjilt) hij'
    exact ⟨s(i, j), by simpa [formalProduct_apply, hij] using hcross⟩

private def contentQuotient {n w : ℕ} (u : CoeffVector n w) : CoeffVector n w :=
  fun i => ((u i).val / 2 ^ vectorContent u : ℕ)

private theorem contentQuotient_spec {n w : ℕ} (hw : 1 ≤ w)
    (u : CoeffVector n w) :
    (2 ^ vectorContent u : Rw w) • contentQuotient u = u := by
  funext i
  change (2 ^ vectorContent u : Rw w) *
      ((u i).val / 2 ^ vectorContent u : ℕ) = u i
  have hc : vectorContent u ≤ w := vectorContent_le_width u
  have hdvd : 2 ^ vectorContent u ∣ (u i).val :=
    (powTwo_dvd_val_iff_le_dyadicVal hw hc (u i)).mpr
      (vectorContent_coordinate_le u i)
  have hpow :
      (2 ^ vectorContent u : Rw w) = ((2 ^ vectorContent u : ℕ) : Rw w) := by
    norm_num
  rw [hpow, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd,
    ZMod.natCast_zmod_val]

private theorem contentQuotient_primitive {n w : ℕ} (hw : 1 ≤ w)
    (hn : 1 ≤ n) {u : CoeffVector n w} (hu : vectorContent u < w) :
    PrimitiveVec (contentQuotient u) := by
  obtain ⟨i, hi⟩ := exists_coordinate_eq_vectorContent hw hn u
  refine ⟨i, (dyadicVal_eq_zero_iff_isUnit hw _).mp ?_⟩
  have hspec := congrFun (contentQuotient_spec hw u) i
  change (2 ^ vectorContent u : Rw w) * contentQuotient u i = u i at hspec
  have hval := congrArg dyadicVal hspec
  rw [dyadicVal_mul hw, dyadicVal_pow_two hw, min_eq_right hu.le, hi] at hval
  omega

/-- Truncated content is multiplicative for the formal product. -/
theorem formalProduct_content {n w : ℕ} (hw : 1 ≤ w) (hn : 1 ≤ n)
    (u v : CoeffVector n w) :
    formContent (formalProduct u v) =
      min w (vectorContent u + vectorContent v) := by
  let s := vectorContent u + vectorContent v
  let P := formalProduct (contentQuotient u) (contentQuotient v)
  -- Factor out both contents before considering saturation.
  have hprod : formalProduct u v = (2 ^ s : Rw w) • P := by
    unfold s P
    rw [pow_add, ← smul_smul, ← formalProduct_smul_right,
      ← formalProduct_smul_left, contentQuotient_spec hw, contentQuotient_spec hw]
  have hval (p : Sym2 (Fin n)) :
      dyadicVal (formalProduct u v p) = min w (min w s + dyadicVal (P p)) := by
    rw [hprod, Pi.smul_apply, smul_eq_mul, dyadicVal_mul hw, dyadicVal_pow_two hw]
  change formContent (formalProduct u v) = min w s
  apply le_antisymm
  · by_cases hs : s < w
    · have hsum : vectorContent u + vectorContent v < w := hs
      obtain ⟨p, hp⟩ := primitive_formalProduct hw
        (contentQuotient_primitive hw hn (u := u) (by omega))
        (contentQuotient_primitive hw hn (u := v) (by omega))
      apply (formContent_coefficient_le _ p).trans
      rw [hval, (dyadicVal_eq_zero_iff_isUnit hw _).mpr (show IsUnit (P p) from hp)]
      omega
    · exact le_min (formContent_le_width _) ((formContent_le_width _).trans (by omega))
  · refine (le_formContent_iff _).mpr ⟨min_le_left _ _, fun p => ?_⟩
    rw [hval]
    omega

def PrimitiveForm {n w : ℕ} (Q : FormalQuadraticForm n w) : Prop :=
  ∃ p, IsUnit (Q p)

theorem formContent_eq_zero_iff_primitive {n w : ℕ}
    (hw : 1 ≤ w) (hn : 1 ≤ n) (Q : FormalQuadraticForm n w) :
    formContent Q = 0 ↔ PrimitiveForm Q := by
  constructor
  · intro hc
    obtain ⟨p, hp⟩ := exists_formContent_coeff hw hn Q
    exact ⟨p, (dyadicVal_eq_zero_iff_isUnit hw _).mp (hp.trans hc)⟩
  · rintro ⟨p, hp⟩
    apply Nat.eq_zero_of_le_zero
    calc
      formContent Q ≤ dyadicVal (Q p) := formContent_coefficient_le Q p
      _ = 0 := (dyadicVal_eq_zero_iff_isUnit hw _).mpr hp

theorem exactDivPowTwo_isUnit_of_val_eq {w e : ℕ} (hw : 1 ≤ w)
    (he : e < w) {x : Rw w} (hx : dyadicVal x = e) :
    IsUnit (exactDivPowTwo he.le x) := by
  let y := exactDivPowTwo he.le x
  have hs : scaleLift he.le y = x := exactDivPowTwo_spec he.le
    ((powTwo_dvd_val_iff_le_dyadicVal hw he.le x).mpr hx.ge)
  have hy : y.val < 2 ^ w :=
    (ZMod.val_lt y).trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le w e))
  have hv := congrArg dyadicVal hs
  rw [scaleLift_apply, dyadicVal_mul hw, dyadicVal_pow_two hw, hx] at hv
  apply (isUnit_iff_odd_val (show 1 ≤ w - e by omega) y).mpr
  rw [← ZMod.val_natCast_of_lt hy, ← dyadicVal_eq_zero_iff_odd hw]
  omega

/-- Remove an already computed common content and lower the precision. -/
def activeFormAt {n w : ℕ} (Q : FormalQuadraticForm n w)
    (content : ℕ) (hcontent : content ≤ w) :
    FormalQuadraticForm n (w - content) :=
  fun p => exactDivPowTwo hcontent (Q p)

/-- Reference definition that computes the common content itself. -/
def activeForm {n w : ℕ} (Q : FormalQuadraticForm n w) :
    FormalQuadraticForm n (w - formContent Q) :=
  activeFormAt Q (formContent Q) (formContent_le_width Q)

theorem activeForm_scaleLift {n w : ℕ} (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) (p : CoefficientIndex n) :
    scaleLift (formContent_le_width Q) (activeForm Q p) = Q p := by
  apply exactDivPowTwo_spec
  exact (powTwo_dvd_val_iff_le_dyadicVal hw
    (formContent_le_width Q) (Q p)).mpr (formContent_coefficient_le Q p)

theorem activeForm_primitive {n w : ℕ} (hw : 1 ≤ w) (hn : 1 ≤ n)
    {Q : FormalQuadraticForm n w} (hQ : Q ≠ 0) :
    formContent (activeForm Q) = 0 := by
  have hv : formContent Q < w := by
    apply lt_of_le_of_ne (formContent_le_width Q)
    intro heq
    exact hQ ((formContent_eq_width_iff_zero hw Q).mp heq)
  have hwidth : 1 ≤ w - formContent Q := by omega
  apply (formContent_eq_zero_iff_primitive hwidth hn _).mpr
  obtain ⟨p, hp⟩ := exists_formContent_coeff hw hn Q
  refine ⟨p, exactDivPowTwo_isUnit_of_val_eq hw hv ?_⟩
  exact hp

theorem formalProduct_scaleLift_scaleLift {n w a b : ℕ}
    (hab : a + b ≤ w) (u : CoeffVector n (w - a))
    (v : CoeffVector n (w - b)) :
    formalProduct
        (fun i => scaleLift (show a ≤ w from le_trans (Nat.le_add_right a b) hab) (u i))
        (fun i => scaleLift (show b ≤ w from le_trans (Nat.le_add_left b a)
          (by simpa [Nat.add_comm] using hab)) (v i)) =
      fun p => scaleLift hab (formalProduct
        (fun i => reduce (show w - (a + b) ≤ w - a by omega) (u i))
        (fun i => reduce (show w - (a + b) ≤ w - b by omega) (v i)) p) := by
  funext p
  induction p using Sym2.ind with
  | _ i j =>
      simp only [formalProduct_apply]
      split_ifs with hij
      · rw [scaleLift_mul_scaleLift hab]
      · rw [scaleLift_mul_scaleLift hab, scaleLift_mul_scaleLift hab]
        rw [scaleLift_add]
-- Divide each factor at its own precision, then project both to the
-- product precision. Equal shifts and equal inputs give the same witness.
private def dividedVector {n w a r : ℕ} (ha : a ≤ w) (hr : r ≤ w - a)
    (u : CoeffVector n w) : CoeffVector n r :=
  fun i => reduce hr (exactDivPowTwo ha (u i))

private theorem product_transport {n w a b : ℕ} (hw : 1 ≤ w)
    (hab : a + b ≤ w) (u v : CoeffVector n w)
    (hu : a ≤ vectorContent u) (hv : b ≤ vectorContent v) :
    let U := dividedVector (by omega : a ≤ w) (by omega : w - (a + b) ≤ w - a) u
    let V := dividedVector (by omega : b ≤ w) (by omega : w - (a + b) ≤ w - b) v
    formalProduct U V = (fun p => exactDivPowTwo hab (formalProduct u v p)) ∧
    formalProduct u v = fun p => scaleLift hab (formalProduct U V p) := by
  intro U V
  have restore {c : ℕ} (hc : c ≤ w) (x : CoeffVector n w) (hx : c ≤ vectorContent x) :
      (fun i => scaleLift hc (exactDivPowTwo hc (x i))) = x := by
    funext i
    exact exactDivPowTwo_spec hc ((powTwo_dvd_val_iff_le_dyadicVal hw hc _).mpr
      (hx.trans (vectorContent_coordinate_le x i)))
  have h := formalProduct_scaleLift_scaleLift hab
    (fun i => exactDivPowTwo (by omega : a ≤ w) (u i))
    (fun i => exactDivPowTwo (by omega : b ≤ w) (v i))
  rw [restore _ u hu, restore _ v hv] at h
  refine ⟨?_, h⟩
  funext p
  rw [congrFun h p]
  exact (exactDivPowTwo_scaleLift hab _).symm

/-- Every nonzero factorization descends to a factorization of the primitive
active form at its exact residual width. -/
theorem exactDivision_factorization {n w e : ℕ}
    (hw : 1 ≤ w) (hn : 1 ≤ n) {Q : FormalQuadraticForm n w}
    (he : e ≤ w) (heqContent : formContent Q = e)
    {u v : CoeffVector n w} (hfac : formalProduct u v = Q)
    (hQ : Q ≠ 0) :
    ∃ U V : CoeffVector n (w - e),
      formalProduct U V = fun p => exactDivPowTwo he (Q p) := by
  let a := vectorContent u
  let b := vectorContent v
  have helt : e < w := by
    rw [← heqContent]
    apply lt_of_le_of_ne (formContent_le_width Q)
    intro heq
    exact hQ ((formContent_eq_width_iff_zero hw Q).mp heq)
  have hprodContent := formalProduct_content hw hn u v
  rw [hfac] at hprodContent
  have hsum : a + b = e := by
    rw [heqContent] at hprodContent
    omega
  clear heqContent
  subst e
  rw [← hfac]
  exact ⟨_, _, (product_transport hw he u v le_rfl le_rfl).1⟩

theorem activeForm_factorization_of_factorization {n w : ℕ}
    (hw : 1 ≤ w) (hn : 1 ≤ n) {Q : FormalQuadraticForm n w}
    {u v : CoeffVector n w} (hfac : formalProduct u v = Q)
    (hQ : Q ≠ 0) :
    ∃ U V : CoeffVector n (w - formContent Q),
      formalProduct U V = activeForm Q := by
  obtain ⟨U, V, hUV⟩ := exactDivision_factorization hw hn
    (formContent_le_width Q) rfl hfac hQ
  exact ⟨U, V, hUV⟩

/-- Twice the off-diagonal bilinear coefficient, with doubled diagonal. -/
def doubledEntry {n m : ℕ} (P : FormalQuadraticForm n m)
    (i j : Fin n) : Rw m :=
  if i = j then 2 * P s(i, i) else P s(i, j)

/-- The canonical representative divided by two. -/
def half {m : ℕ} (x : Rw m) : Rw m := ((x.val / 2 : ℕ) : Rw m)

theorem two_mul_half {m : ℕ} {x : Rw m} (hx : 2 ∣ x.val) :
    (2 : Rw m) * half x = x := by
  change (2 : Rw m) * ((x.val / 2 : ℕ) : Rw m) = x
  have htwo : (2 : Rw m) = ((2 : ℕ) : Rw m) := by norm_num
  rw [htwo, ← Nat.cast_mul, Nat.mul_div_cancel' hx,
    ZMod.natCast_zmod_val]

private theorem dyadicVal_two {m : ℕ} (hm : 1 ≤ m) :
    dyadicVal (2 : Rw m) = 1 := by
  have h := dyadicVal_pow_two hm (e := 1)
  simpa [pow_one, min_eq_right hm] using h

private theorem two_dvd_val_mul_two {m : ℕ} (hm : 1 ≤ m)
    (x : Rw m) : 2 ∣ (2 * x).val := by
  have hbound : 1 ≤ dyadicVal (2 * x) := by
    rw [dyadicVal_mul hm, dyadicVal_two hm]
    exact Nat.le_min.mpr ⟨hm, by omega⟩
  have hdiv := (powTwo_dvd_val_iff_le_dyadicVal hm
    (by omega : 1 ≤ m) (2 * x)).mpr hbound
  simpa only [pow_one] using hdiv

private theorem half_double_mul {m : ℕ} (hm : 1 ≤ m)
    (x : Rw m) : 2 * half (2 * x) = 2 * x :=
  two_mul_half (two_dvd_val_mul_two hm x)

private theorem square_eq_zero_of_double_eq_zero {m : ℕ}
    (hm : 2 ≤ m) {x : Rw m} (hx : 2 * x = 0) : x ^ 2 = 0 := by
  have hwidth : 1 ≤ m := by omega
  have hval : dyadicVal (2 * x) = m := by rw [hx]; simp
  have hmul := dyadicVal_mul hwidth (2 : Rw m) x
  rw [dyadicVal_two hwidth] at hmul
  have hle : m ≤ 1 + dyadicVal x := by
    calc
      m = min m (1 + dyadicVal x) := hval.symm.trans hmul
      _ ≤ 1 + dyadicVal x := min_le_right _ _
  have hdouble : m ≤ dyadicVal x + dyadicVal x := by omega
  have hsqval : dyadicVal (x * x) = m := by
    rw [dyadicVal_mul hwidth]
    exact min_eq_left hdouble
  have hsqzero : x * x = 0 :=
    (dyadicVal_eq_width_iff hwidth (x * x)).mp hsqval
  simpa [pow_two] using hsqzero

/-- Diagonal bits aggregated in a dense traversal. -/
def diagonalBits {n m : ℕ} (S : FormalQuadraticForm n m) : ℕ :=
  triangleFold (fun bits i j => bits ||| (if i = j then (S s(i, i)).val else 0)) 0

def diagonalContentFast {n m : ℕ} (S : FormalQuadraticForm n m) : ℕ :=
  ctzBounded m (diagonalBits S)

/-- The diagonal content used in the formal-square branch. -/
@[implemented_by diagonalContentFast]
def diagonalContent {n m : ℕ} (S : FormalQuadraticForm n m) : ℕ :=
  boundedMin m fun i : Fin n => dyadicVal (S s(i, i))


theorem diagonalBits_mod_eq_zero {n m e : ℕ} (S : FormalQuadraticForm n m) :
    diagonalBits S % 2 ^ e = 0 ↔ ∀ i, (S s(i, i)).val % 2 ^ e = 0 := by
  rw [diagonalBits, triangleFold_or_mod_zero_iff]
  constructor
  · intro h i
    simpa using h i i le_rfl
  · intro h i j _
    by_cases hij : i = j
    · subst j; simpa using h i
    · simp [hij]

theorem diagonalContentFast_le_iff {n m a : ℕ} (hm : 1 ≤ m)
    (S : FormalQuadraticForm n m) :
    a ≤ diagonalContentFast S ↔ a ≤ m ∧ ∀ i, a ≤ dyadicVal (S s(i, i)) := by
  rw [diagonalContentFast, le_ctzBounded_iff_dvd, Nat.dvd_iff_mod_eq_zero,
    diagonalBits_mod_eq_zero]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun i => (powTwo_dvd_val_iff_le_dyadicVal hm ha _).mp
      (Nat.dvd_iff_mod_eq_zero.mpr (h i))⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun i => Nat.dvd_iff_mod_eq_zero.mp
      ((powTwo_dvd_val_iff_le_dyadicVal hm ha _).mpr (h i))⟩

theorem diagonalContentFast_eq_diagonalContent {n m : ℕ} (hm : 1 ≤ m)
    (S : FormalQuadraticForm n m) : diagonalContentFast S = diagonalContent S := by
  apply Nat.le_antisymm
  · apply (le_boundedMin_iff _).2
    exact (diagonalContentFast_le_iff hm S).1 le_rfl
  · apply (diagonalContentFast_le_iff hm S).2
    exact (le_boundedMin_iff _).1 le_rfl

theorem diagonalContentFast_eq_reference {n m : ℕ} (S : FormalQuadraticForm n m) :
    diagonalContentFast S = diagonalContent S := by
  by_cases hm : 1 ≤ m
  · exact diagonalContentFast_eq_diagonalContent hm S
  · have hm0 : m = 0 := by omega
    subst m
    have hfast : diagonalContentFast S = 0 := by
      have := ctzBounded_le_width 0 (diagonalBits S)
      exact Nat.eq_zero_of_le_zero this
    have href : diagonalContent S = 0 := by
      have := boundedMin_le_bound 0 (fun i : Fin n => dyadicVal (S s(i, i)))
      exact Nat.eq_zero_of_le_zero this
    rw [hfast, href]

theorem diagonalContent_le_width {n m : ℕ} (S : FormalQuadraticForm n m) :
    diagonalContent S ≤ m := boundedMin_le_bound m _

-- A square attains its content on a diagonal, including saturation.
private theorem diagonalContent_square {n m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (y : CoeffVector n m) :
    diagonalContent (formalProduct y y) = min m (vectorContent y + vectorContent y) := by
  have hd (i : Fin n) : dyadicVal (formalProduct y y s(i,i)) =
      min m (dyadicVal (y i) + dyadicVal (y i)) := by
    simp [formalProduct_apply, dyadicVal_mul hm]
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_coordinate_eq_vectorContent hm hn y
    rw [← hi, ← hd i]
    exact boundedMin_le m (fun j => dyadicVal (formalProduct y y s(j,j))) i
  · refine (le_boundedMin_iff _).mpr ⟨min_le_left _ _, fun i => ?_⟩
    rw [hd]
    exact min_le_min le_rfl (Nat.add_le_add (vectorContent_coordinate_le y i)
      (vectorContent_coordinate_le y i))

def firstOddCross? {n m : ℕ} (P : FormalQuadraticForm n m) :
    Option (Fin n × Fin n) :=
  triangleFind? (fun i j => decide (i ≠ j ∧ dyadicVal (P s(i, j)) = 0))

def firstOddDiagonal? {n m : ℕ} (P : FormalQuadraticForm n m) :
    Option (Fin n) :=
  triangleFindDiagonal? (fun i => decide (dyadicVal (P s(i, i)) = 0))

theorem dyadicVal_zero_iff_mod_two {m : ℕ} (hm : 1 ≤ m) (x : Rw m) :
    dyadicVal x = 0 ↔ x.val % 2 = 1 := by
  rw [dyadicVal_eq_zero_iff_odd hm]
  exact Nat.odd_iff

def firstOddCrossFast? {n m : ℕ} (P : FormalQuadraticForm n m) :
    Option (Fin n × Fin n) :=
  triangleFind? (fun i j => decide (i ≠ j ∧ (P s(i, j)).val % 2 = 1))

def firstOddDiagonalFast? {n m : ℕ} (P : FormalQuadraticForm n m) : Option (Fin n) :=
  triangleFindDiagonal? (fun i => decide ((P s(i, i)).val % 2 = 1))

theorem firstOddCrossFast_eq {n m : ℕ} (hm : 1 ≤ m) (P : FormalQuadraticForm n m) :
    firstOddCrossFast? P = firstOddCross? P := by
  simp only [firstOddCrossFast?, firstOddCross?, ← dyadicVal_zero_iff_mod_two hm]

theorem firstOddDiagonalFast_eq {n m : ℕ} (hm : 1 ≤ m) (P : FormalQuadraticForm n m) :
    firstOddDiagonalFast? P = firstOddDiagonal? P := by
  simp only [firstOddDiagonalFast?, firstOddDiagonal?, ← dyadicVal_zero_iff_mod_two hm]

def firstMinDiagonal? {n m : ℕ} (S : FormalQuadraticForm n m)
    (d : ℕ) : Option (Fin n) :=
  triangleFindDiagonal? (fun i => decide (dyadicVal (S s(i, i)) = d))

def valuationMatchFast {m : ℕ} (x : Rw m) (d : ℕ) : Bool :=
  if d < m then lowBitsZero x.val d && !(lowBitsZero x.val (d + 1))
  else if d = m then decide (x = 0) else false

theorem valuationMatchFast_eq_true {m : ℕ} (hm : 1 ≤ m) (x : Rw m) (d : ℕ) :
    valuationMatchFast x d = true ↔ dyadicVal x = d := by
  by_cases hd : d < m
  · have hd1 : d + 1 ≤ m := by omega
    simp only [valuationMatchFast, hd, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      lowBitsZero_eq_true_iff_dvd]
    rw [powTwo_dvd_val_iff_le_dyadicVal hm hd.le x]
    have hnext : lowBitsZero x.val (d + 1) = false ↔ ¬ (d + 1 ≤ dyadicVal x) := by
      rw [← powTwo_dvd_val_iff_le_dyadicVal hm hd1 x, ← lowBitsZero_eq_true_iff_dvd]
      cases lowBitsZero x.val (d + 1) <;> simp
    rw [hnext]
    omega
  · by_cases he : d = m
    · subst d
      simp [valuationMatchFast, dyadicVal_eq_width_iff hm]
    · have hnot : dyadicVal x ≠ d := by
        have hle := dyadicVal_le_width hm x
        omega
      simp [valuationMatchFast, hd, he, hnot]

def firstMinDiagonalFast? {n m : ℕ} (S : FormalQuadraticForm n m) (d : ℕ) : Option (Fin n) :=
  triangleFindDiagonal? (fun i => valuationMatchFast (S s(i, i)) d)

theorem firstMinDiagonalFast_eq {n m : ℕ} (hm : 1 ≤ m)
    (S : FormalQuadraticForm n m) (d : ℕ) :
    firstMinDiagonalFast? S d = firstMinDiagonal? S d := by
  unfold firstMinDiagonalFast? firstMinDiagonal?
  congr 1
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [valuationMatchFast_eq_true hm]

/-- The center vector and correction form for the all-even-cross branch. -/
def centerCoordinate {n m : ℕ} (P : FormalQuadraticForm n m)
    (pivot k : Fin n) : Rw m :=
  if k = pivot then P s(pivot, pivot) else half (P s(pivot, k))

def centerVector {n m : ℕ} (P : FormalQuadraticForm n m)
    (pivot : Fin n) : CoeffVector n m :=
  fun k => centerCoordinate P pivot k

def squareTarget {n m : ℕ} (P : FormalQuadraticForm n m)
    (pivot : Fin n) : FormalQuadraticForm n m :=
  formalProduct (centerVector P pivot) (centerVector P pivot) -
    P s(pivot, pivot) • P

private theorem formalSquare_smul {n m : ℕ} (a : Rw m)
    (u : CoeffVector n m) :
    formalProduct (a • u) (a • u) = a ^ 2 • formalProduct u u := by
  rw [formalProduct_smul_left, formalProduct_smul_right, smul_smul]
  simp [pow_two]

private theorem doubledEntry_formalSquare {n m : ℕ}
    (u : CoeffVector n m) (i j : Fin n) :
    doubledEntry (formalProduct u u) i j = 2 * u i * u j := by
  by_cases hij : i = j
  · subst j
    simp [doubledEntry, formalProduct_apply]
    ring
  · simp [doubledEntry, formalProduct_apply, hij]
    ring

private theorem doubledEntry_formalProduct {n m : ℕ}
    (u v : CoeffVector n m) (i j : Fin n) :
    doubledEntry (formalProduct u v) i j =
      u i * v j + u j * v i := by
  by_cases hij : i = j
  · subst j
    simp [doubledEntry, formalProduct_apply]
    ring
  · simp [doubledEntry, formalProduct_apply, hij]

-- At width ≥ 2 every vector killed by two has zero formal square.
private theorem square_zero_of_two_torsion {n m : ℕ} (hm : 2 ≤ m)
    (h : CoeffVector n m) (hd : ∀ i, 2 * h i = 0) : formalProduct h h = 0 := by
  funext p
  induction p using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst j
      simpa [formalProduct_apply, pow_two] using square_eq_zero_of_double_eq_zero hm (hd i)
    · simp [formalProduct_apply, hij]
      calc
        _ = 2 * h i * h j := by ring
        _ = 0 := by rw [hd]; ring

/-- Changing each coefficient by a multiple of the top bit leaves a formal
square unchanged at the same width. -/
theorem formalSquare_eq_of_highBit {n m : ℕ} (hm : 2 ≤ m)
    (Y Z : CoeffVector n m)
    (h : ∀ i, ∃ q, Y i - Z i = (2 ^ (m - 1) : Rw m) * q) :
    formalProduct Y Y = formalProduct Z Z := by
  classical
  let D : CoeffVector n m := Y - Z
  have hbit : (2 : Rw m) * (2 ^ (m - 1) : Rw m) = 0 := by
    have hpow : (2 : Rw m) * (2 ^ (m - 1) : Rw m) = (2 : Rw m) ^ m := by
      calc
        _ = (2 ^ (m - 1) : Rw m) * 2 := by ring
        _ = (2 : Rw m) ^ ((m - 1) + 1) := by rw [← pow_succ]
        _ = (2 : Rw m) ^ m := by congr 1; omega
    have hmod : (2 : Rw m) ^ m = 0 := by
      exact_mod_cast (ZMod.natCast_self (2 ^ m))
    exact hpow.trans hmod
  have hD (i : Fin n) : 2 * D i = 0 := by
    rcases h i with ⟨q, hq⟩
    change 2 * (Y i - Z i) = 0
    rw [hq]
    calc
      2 * ((2 ^ (m - 1) : Rw m) * q) =
          (2 * (2 ^ (m - 1) : Rw m)) * q := by ring
      _ = 0 := by rw [hbit]; simp
  have hDtwice : (2 : Rw m) • D = 0 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hD i
  have hcross : formalProduct Z D + formalProduct D Z = 0 := by
    have htwice : (2 : Rw m) • formalProduct D Z = 0 := by
      calc
        (2 : Rw m) • formalProduct D Z = formalProduct ((2 : Rw m) • D) Z :=
          (formalProduct_smul_left 2 D Z).symm
        _ = 0 := by rw [hDtwice]; exact formalProduct_zero_left Z
    calc
      formalProduct Z D + formalProduct D Z =
          formalProduct D Z + formalProduct D Z := by rw [formalProduct_comm Z D]
      _ = (2 : Rw m) • formalProduct D Z := by
        change formalProduct D Z + formalProduct D Z =
          2 * formalProduct D Z
        exact (two_mul _).symm
      _ = 0 := htwice
  have hsquare := square_zero_of_two_torsion hm D hD
  have hY : Y = Z + D := by
    funext i
    simp [D]
  calc
    formalProduct Y Y = formalProduct (Z + D) (Z + D) := by rw [hY]
    _ = formalProduct Z Z +
        (formalProduct Z D + formalProduct D Z) + formalProduct D D := by
      rw [formalProduct_add_left, formalProduct_add_right,
        formalProduct_add_right]
      ring
    _ = formalProduct Z Z := by rw [hcross, hsquare]; simp

/-- Newton supplies the inverse register for an odd scalar. -/
def newtonInverse (m : ℕ) (a : Rw m) : Rw m :=
  (CoupledNewton.execute m 0 a (-1)).output.1

/-- Compute the normalized odd square root and its inverse from one coupled
Newton execution. The first two widths use the canonical pair `(1, 1)`. -/
def newtonOddSquareData (m : ℕ) (U : Rw m) : Rw m × Rw m :=
  if m ≤ 2 then (1, 1) else
    let q : Rw m := ((2 * (U.val / 8) : ℕ) : Rw m)
    let out := CoupledNewton.execute m 1 1 (-q)
    (1 + 2 * out.output.1, out.output.2)

def newtonOddSquareRoot (m : ℕ) (U : Rw m) : Rw m :=
  (newtonOddSquareData m U).1

def newtonOddSquareInverse (m : ℕ) (U : Rw m) : Rw m :=
  (newtonOddSquareData m U).2

inductive CandidateBranch (n m : ℕ) where
  | oddCross (i j : Fin n) (root derivativeInverse : Rw m)
  | diagonalZero (pivot : Fin n) (pivotInverse : Rw m)
  | diagonalSquare (pivot squarePivot : Fin n) (pivotInverse : Rw m)
      (contentHalf : ℕ) (twiceContent_le : contentHalf + contentHalf ≤ m)
      (rootInverse : Rw (m - (contentHalf + contentHalf)))

/-- Parameters retained after active-content reduction. The original content
and selected branch travel together through candidate construction. -/
structure ActiveParams (n w : ℕ) where
  content : ℕ
  content_le_width : content ≤ w
  branch : CandidateBranch n (w - content)

def firstOddCrossExec? {n m : ℕ} (P : FormalQuadraticForm n m) :=
  if 1 ≤ m then firstOddCrossFast? P else firstOddCross? P

@[simp] theorem firstOddCrossExec_eq {n m : ℕ} (P : FormalQuadraticForm n m) :
    firstOddCrossExec? P = firstOddCross? P := by
  by_cases hm : 1 ≤ m <;> simp [firstOddCrossExec?, hm, firstOddCrossFast_eq]

def firstOddDiagonalExec? {n m : ℕ} (P : FormalQuadraticForm n m) :=
  if 1 ≤ m then firstOddDiagonalFast? P else firstOddDiagonal? P

@[simp] theorem firstOddDiagonalExec_eq {n m : ℕ} (P : FormalQuadraticForm n m) :
    firstOddDiagonalExec? P = firstOddDiagonal? P := by
  by_cases hm : 1 ≤ m <;> simp [firstOddDiagonalExec?, hm, firstOddDiagonalFast_eq]

def firstMinDiagonalExec? {n m : ℕ} (S : FormalQuadraticForm n m) (d : ℕ) :=
  if 1 ≤ m then firstMinDiagonalFast? S d else firstMinDiagonal? S d

@[simp] theorem firstMinDiagonalExec_eq {n m : ℕ} (S : FormalQuadraticForm n m) (d : ℕ) :
    firstMinDiagonalExec? S d = firstMinDiagonal? S d := by
  by_cases hm : 1 ≤ m <;> simp [firstMinDiagonalExec?, hm, firstMinDiagonalFast_eq]

/-- Compute the pivot branch from a form that is already at active precision. -/
def computeBranch {n m : ℕ} (P : FormalQuadraticForm n m) :
    Option (CandidateBranch n m) := by
  match firstOddCrossExec? P with
  | some ij =>
      let i := ij.1
      let j := ij.2
      let a := P s(i, i)
      let b := P s(i, j)
      let c := P s(j, j)
      let out := CoupledNewton.execute m a (-b) c
      exact some (.oddCross i j out.output.1 out.output.2)
  | none =>
    match firstOddDiagonalExec? P with
    | none => exact none
    | some i =>
      let aInv := newtonInverse m (P s(i, i))
      let S := squareTarget P i
      let d := diagonalContent S
      if hd : d = m then
        exact some (.diagonalZero i aInv)
      else if hodd : d % 2 = 1 then
        exact none
      else
        let s := d / 2
        have hdle : d ≤ m := diagonalContent_le_width S
        have hdlt : d < m := by omega
        have h2s : s + s ≤ m := by omega
        match firstMinDiagonalExec? S d with
        | none => exact none
        | some j =>
          let T : FormalQuadraticForm n (m - (s + s)) :=
            fun p => exactDivPowTwo h2s (S p)
          exact some (.diagonalSquare i j aInv s h2s
            (newtonOddSquareInverse (m - (s + s)) (T s(j, j))))

/-- Select one pivot branch and run only its required scalar Newton terms. -/
def computeParamsAt {n w : ℕ} (Q : FormalQuadraticForm n w)
    (content : ℕ) (hcontent : content ≤ w) :
    Option (CandidateBranch n (w - content)) := by
  if hzero : content = w then
    exact none
  else
    exact computeBranch (activeFormAt Q content hcontent)

/-- Compute branch parameters using the form's content. -/
def computeParams {n w : ℕ} (Q : FormalQuadraticForm n w) :
    Option (CandidateBranch n (w - formContent Q)) :=
  computeParamsAt Q (formContent Q) (formContent_le_width Q)

theorem computeParams_eq_computeBranch {n w : ℕ}
    (Q : FormalQuadraticForm n w) (hcontent : formContent Q ≠ w) :
    computeParams Q = computeBranch (activeForm Q) := by
  simp [computeParams, computeParamsAt, hcontent, activeForm]

/-- Evaluate the active-width factors at one coordinate from the stored
scalar parameters and input coefficients. -/
def evalLM {n m : ℕ} (P : FormalQuadraticForm n m)
    (params : CandidateBranch n m) (k : Fin n) : Rw m × Rw m := by
  cases params with
  | oddCross i j t u =>
      let a := P s(i, i)
      let x := doubledEntry P j k - t * doubledEntry P i k
      let L := -u * x
      exact (L, doubledEntry P i k - a * L)
  | diagonalZero i aInv =>
      let c := centerCoordinate P i k
      exact (aInv * c, c)
  | diagonalSquare i j aInv s h2s rInv =>
      let S := squareTarget P i
      let T : FormalQuadraticForm n (m - (s + s)) :=
        fun p => exactDivPowTwo h2s (S p)
      let raw := if m - (s + s) = 1 then T s(k, k)
        else rInv * half (doubledEntry T j k)
      let z := scaleLift (by omega : s ≤ m)
        (reprLift (by omega : m - (s + s) ≤ m - s) raw)
      let c := centerCoordinate P i k
      exact (aInv * (c + z), c - z)

/-- Check every dense coefficient before returning the candidate factors. -/
def candidateCheck {n w : ℕ} (Q : FormalQuadraticForm n w)
    (u v : CoeffVector n w) : Bool :=
  triangleFold (fun all i j =>
    all && decide (formalProduct u v s(i, j) = Q s(i, j))) true

private theorem firstOddCross_some_spec {n m : ℕ} (hm : 1 ≤ m)
    (P : FormalQuadraticForm n m) {i j : Fin n}
    (hscan : firstOddCross? P = some (i, j)) :
    i ≠ j ∧ IsUnit (P s(i, j)) := by
  have htest := triangleFind?_some_spec _ (by simpa [firstOddCross?] using hscan)
  have hprop : i ≠ j ∧ dyadicVal (P s(i, j)) = 0 :=
    of_decide_eq_true htest.2
  exact ⟨hprop.1, (dyadicVal_eq_zero_iff_isUnit hm _).mp hprop.2⟩

private theorem firstOddCross_none_spec {n m : ℕ} (hm : 1 ≤ m)
    (P : FormalQuadraticForm n m) (hscan : firstOddCross? P = none)
    {i j : Fin n} (hij : i ≠ j) : ¬ IsUnit (P s(i, j)) := by
  have hnone := (triangleFind?_eq_none_iff _).mp
    (by simpa [firstOddCross?] using hscan)
  intro hunit
  have hval := (dyadicVal_eq_zero_iff_isUnit hm _).mpr hunit
  by_cases hle : i.val ≤ j.val
  · have hfalse := hnone i j hle
    have hdec : decide (i ≠ j ∧ dyadicVal (P s(i, j)) = 0) = true :=
      decide_eq_true ⟨hij, hval⟩
    have htrue : (!decide (i = j) && decide (dyadicVal (P s(i, j)) = 0)) = true := by
      simpa only [Bool.decide_and, decide_not, ne_eq] using
        hdec
    rw [hfalse] at htrue
    cases htrue
  · have hji : j.val ≤ i.val := by omega
    have hfalse := hnone j i hji
    have hval' : dyadicVal (P s(j, i)) = 0 := by
      simpa only [Sym2.eq_swap] using hval
    have hdec : decide (j ≠ i ∧ dyadicVal (P s(j, i)) = 0) = true :=
      decide_eq_true ⟨Ne.symm hij, hval'⟩
    have htrue : (!decide (j = i) && decide (dyadicVal (P s(j, i)) = 0)) = true := by
      simpa only [Bool.decide_and, decide_not, ne_eq] using
        hdec
    rw [hfalse] at htrue
    cases htrue

private theorem firstOddDiagonal_some_spec {n m : ℕ} (hm : 1 ≤ m)
    (P : FormalQuadraticForm n m) {i : Fin n}
    (hscan : firstOddDiagonal? P = some i) : IsUnit (P s(i, i)) := by
  have htest := triangleFindDiagonal?_some_spec _
    (by simpa [firstOddDiagonal?] using hscan)
  have hval : dyadicVal (P s(i, i)) = 0 := of_decide_eq_true htest
  exact (dyadicVal_eq_zero_iff_isUnit hm _).mp hval

private theorem firstOddDiagonal_none_spec {n m : ℕ} (hm : 1 ≤ m)
    (P : FormalQuadraticForm n m) (hscan : firstOddDiagonal? P = none)
    (i : Fin n) : ¬ IsUnit (P s(i, i)) := by
  have hnone := (triangleFindDiagonal?_eq_none_iff _).mp
    (by simpa [firstOddDiagonal?] using hscan)
  intro hunit
  have hval : dyadicVal (P s(i, i)) = 0 :=
    (dyadicVal_eq_zero_iff_isUnit hm _).mpr hunit
  have htrue : decide (dyadicVal (P s(i, i)) = 0) = true := decide_eq_true hval
  rw [hnone i] at htrue
  cases htrue

private theorem firstMinDiagonal_some_spec {n m : ℕ}
    (S : FormalQuadraticForm n m) (d : ℕ) {j : Fin n}
    (hscan : firstMinDiagonal? S d = some j) :
    dyadicVal (S s(j, j)) = d := by
  have htest := triangleFindDiagonal?_some_spec _
    (by simpa [firstMinDiagonal?] using hscan)
  exact of_decide_eq_true htest

theorem candidateCheck_eq_true_iff {n w : ℕ}
    (Q : FormalQuadraticForm n w) (u v : CoeffVector n w) :
    candidateCheck Q u v = true ↔ formalProduct u v = Q := by
  constructor
  · intro hcheck
    have hall := (triangleFold_all_iff _).mp hcheck
    funext p
    induction p using Sym2.ind with
    | _ i j =>
        by_cases hij : i.val ≤ j.val
        · exact of_decide_eq_true (hall i j hij)
        · have hji : j.val ≤ i.val := by omega
          simpa only [Sym2.eq_swap] using of_decide_eq_true (hall j i hji)
  · intro hfac
    apply (triangleFold_all_iff _).2
    intro i j _
    exact decide_eq_true (congrArg (fun F : FormalQuadraticForm n w => F s(i, j)) hfac)

/-- Canonical first coordinate vector for the zero form. -/
def canonicalFirstBasis (n w : ℕ) : CoeffVector n w :=
  fun i => if i.val = 0 then 1 else 0

/-- Restore the active-width factors to the original width, scaling only the
left factor. -/
theorem activeForm_factorization_lifts {n w : ℕ} (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w)
    {U V : CoeffVector n (w - formContent Q)}
    (hfac : formalProduct U V = activeForm Q) :
    IsFormalRankOne Q := by
  refine ⟨fun i => scaleLift (formContent_le_width Q) (U i),
    fun i => reprLift (Nat.sub_le w (formContent Q)) (V i), ?_⟩
  rw [formalProduct_scaleLift_reprLift, hfac]
  exact funext (activeForm_scaleLift hw Q)

/-- One candidate is generated, checked globally, and only then returned. -/
def factorRankOne? {n w : ℕ} (_hn : 1 ≤ n) (_hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    Option (CoeffVector n w × CoeffVector n w) := by
  let content := formContent Q
  if hzero : content = w then
    exact some (canonicalFirstBasis n w, 0)
  else
    let contentLe : content ≤ w := by dsimp [content]; exact formContent_le_width Q
    let active := activeFormAt Q content contentLe
    match computeParamsAt Q content contentLe with
    | none => exact none
    | some branch =>
        let params : ActiveParams n w := ⟨content, contentLe, branch⟩
        let U : CoeffVector n (w - params.content) :=
          fun k => (evalLM active params.branch k).1
        let V : CoeffVector n (w - params.content) :=
          fun k => (evalLM active params.branch k).2
        match candidateCheck active U V with
        | true =>
            exact some
              (fun k => scaleLift params.content_le_width (U k),
               fun k => reprLift (Nat.sub_le w params.content) (V k))
        | false => exact none

theorem factorRankOne?_sound {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) {u v : CoeffVector n w}
    (hresult : factorRankOne? hn hw Q = some (u, v)) :
    formalProduct u v = Q := by
  unfold factorRankOne? at hresult
  dsimp only at hresult
  split at hresult
  · rename_i hzero
    simp only [Option.some.injEq, Prod.mk.injEq] at hresult
    rcases hresult with ⟨hu, hv⟩
    subst u
    subst v
    have hQzero : Q = 0 := (formContent_eq_width_iff_zero hw Q).mp hzero
    subst Q
    simp
  · split at hresult
    · contradiction
    · rename_i params hparams
      cases hcheck : candidateCheck
          (activeFormAt Q (formContent Q) (formContent_le_width Q))
          (fun k => (evalLM (activeFormAt Q (formContent Q)
            (formContent_le_width Q)) params k).1)
          (fun k => (evalLM (activeFormAt Q (formContent Q)
            (formContent_le_width Q)) params k).2) with
      | false => simp [hcheck] at hresult
      | true =>
          simp only [hcheck, Option.some.injEq, Prod.mk.injEq] at hresult
          rcases hresult with ⟨hu, hv⟩
          rw [← hu, ← hv]
          let active := activeFormAt Q (formContent Q) (formContent_le_width Q)
          let U : CoeffVector n (w - formContent Q) :=
            fun k => (evalLM active params k).1
          let V : CoeffVector n (w - formContent Q) :=
            fun k => (evalLM active params k).2
          have hfac : formalProduct U V = active :=
            (candidateCheck_eq_true_iff active U V).mp hcheck
          have hlift := formalProduct_scaleLift_reprLift (formContent_le_width Q) U V
          rw [hfac] at hlift
          exact hlift.trans (funext (activeForm_scaleLift hw Q))

private theorem not_isUnit_add_nonunits {m : ℕ} (hm : 1 ≤ m)
    {a b : Rw m} (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) :
    ¬ IsUnit (a + b) := by
  rw [isUnit_iff_odd_val hm] at ha hb ⊢
  rw [Nat.not_odd_iff_even] at ha hb ⊢
  rw [ZMod.val_add]
  have hdiv : 2 ∣ 2 ^ m := dvd_pow (dvd_refl 2) (by omega)
  exact even_iff_two_dvd.mpr <|
    (Nat.dvd_mod_iff hdiv).2 (even_iff_two_dvd.mp (ha.add hb))

private theorem not_isUnit_add_units {m : ℕ} (hm : 1 ≤ m)
    {a b : Rw m} (ha : IsUnit a) (hb : IsUnit b) :
    ¬ IsUnit (a + b) := by
  intro hsum
  have haOdd := (isUnit_iff_odd_val hm a).mp ha
  have hbOdd := (isUnit_iff_odd_val hm b).mp hb
  have hsumEven : Even (a + b).val := by
    rw [ZMod.val_add]
    have hdiv : 2 ∣ 2 ^ m := dvd_pow (dvd_refl 2) (by omega)
    exact even_iff_two_dvd.mpr <|
      (Nat.dvd_mod_iff hdiv).2
        (even_iff_two_dvd.mp (Odd.add_odd haOdd hbOdd))
  have hsumOdd := (isUnit_iff_odd_val hm (a + b)).mp hsum
  exact (Nat.not_odd_iff_even.mpr hsumEven) hsumOdd

private theorem coupledOdd_of_isUnit {m : ℕ} (hm : 1 ≤ m)
    {a : Rw m} (ha : IsUnit a) : CoupledNewton.Odd a := by
  have haOdd := (isUnit_iff_odd_val hm a).mp ha
  rcases haOdd with ⟨k, hk⟩
  have hk' : a.val = 1 + 2 * k := by omega
  refine ⟨(k : Rw m), ?_⟩
  calc
    a = (a.val : Rw m) := (ZMod.natCast_zmod_val a).symm
    _ = ((1 + 2 * k : ℕ) : Rw m) := congrArg (fun x : ℕ => (x : Rw m)) hk'
    _ = 1 + 2 * (k : Rw m) := by push_cast; ring

private theorem coupledEven_of_not_isUnit {m : ℕ} (hm : 1 ≤ m)
    {a : Rw m} (ha : ¬ IsUnit a) : CoupledNewton.Even a := by
  have hnotOdd : ¬ Odd a.val := by
    intro hodd
    exact ha ((isUnit_iff_odd_val hm a).mpr hodd)
  have haEven := Nat.not_odd_iff_even.mp hnotOdd
  rcases haEven with ⟨k, hk⟩
  change ∃ q : Rw m, a = (2 : Rw m) ^ 1 * q
  refine ⟨(k : Rw m), ?_⟩
  calc
    a = (a.val : Rw m) := (ZMod.natCast_zmod_val a).symm
    _ = ((k + k : ℕ) : Rw m) := congrArg (fun x : ℕ => (x : Rw m)) hk
    _ = (2 : Rw m) ^ 1 * (k : Rw m) := by
      simp only [pow_one, Nat.cast_add]
      ring

-- Any half of the polar row works, including the canonical half used
-- by square extraction, whose pivot entry may differ from Pᵢᵢ.
private theorem diagonal_identity {n m : ℕ} (P : FormalQuadraticForm n m)
    (i : Fin n) (L M C : CoeffVector n m) (hfac : formalProduct L M = P)
    (hc : ∀ k, doubledEntry P i k = 2 * C k) :
    formalProduct C C - P s(i,i) • P = formalProduct (M i • L - C) (M i • L - C) := by
  have hM : L i • M = (2 : Rw m) • C - M i • L := by
    funext k
    have h := hc k
    rw [← hfac, doubledEntry_formalProduct] at h
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← h]
    ring
  have hp : P s(i, i) • P = formalProduct (M i • L) (L i • M) := by
    rw [formalProduct_smul_left, formalProduct_smul_right, smul_smul, ← hfac]
    simp [formalProduct_apply]
    rw [_root_.mul_comm (M i)]
  rw [hp, hM]
  funext p
  induction p using Sym2.ind with
  | _ k l => by_cases h : k = l <;> simp [formalProduct_apply, h] <;> ring

private theorem squareTarget_eq_formalSquare {n m : ℕ}
    (hm : 1 ≤ m) (P : FormalQuadraticForm n m) (i : Fin n)
    (L M : CoeffVector n m) (hfac : formalProduct L M = P)
    (hcross : ∀ k, k ≠ i → ¬ IsUnit (P s(i, k))) :
    let Z := M i • L - centerVector P i
    squareTarget P i = formalProduct Z Z := by
  -- The polar row gives 2C = Lᵢ M + Mᵢ L, without dividing by 2.
  have hc (k : Fin n) : doubledEntry P i k = 2 * centerVector P i k := by
    by_cases h : k = i
    · subst k
      simp [doubledEntry, centerVector, centerCoordinate]
    · have he := coupledEven_of_not_isUnit hm (hcross k h)
      have hd := Nat.dvd_iff_mod_eq_zero.mpr
        (CoupledNewton.val_mod_two_eq_zero_of_even m hm _ he)
      simpa [centerVector, centerCoordinate, doubledEntry, h, Ne.symm h] using
        (two_mul_half hd).symm
  exact diagonal_identity P i L M _ hfac hc

private theorem diagonal_reconstruct {n m : ℕ}
    (P : FormalQuadraticForm n m) (i : Fin n) (aInv : Rw m)
    (z : CoeffVector n m) (hinv : aInv * P s(i, i) = 1)
    (hz : formalProduct z z = squareTarget P i) :
    formalProduct
      (fun k => aInv * (centerCoordinate P i k + z k))
      (fun k => centerCoordinate P i k - z k) = P := by
  let c := centerVector P i
  have hdiff : formalProduct (c + z) (c - z) =
      formalProduct c c - formalProduct z z := by
    funext p
    induction p using Sym2.ind with
    | _ k l => by_cases h : k = l <;> simp [formalProduct_apply, h] <;> ring
  change formalProduct (aInv • (c + z)) (c - z) = P
  rw [formalProduct_smul_left, hdiff, hz, squareTarget]
  unfold c
  rw [sub_sub_cancel, smul_smul, hinv, one_smul]

private theorem newtonInverse_spec {m : ℕ} (hm : 1 ≤ m)
    {a : Rw m} (ha : IsUnit a) : a * newtonInverse m a = 1 := by
  have h := CoupledNewton.execute_odd_inverse_application m hm a
    (coupledOdd_of_isUnit hm ha)
  exact h.1

private def crossPolynomial {m : ℕ} (a b c t : Rw m) : Rw m :=
  a * t ^ 2 - b * t + c

-- Either root works. The error in the scaled product is a multiple of
-- the scalar polynomial, even in characteristic two.
private theorem polar_reconstruction {n m : ℕ} (P : FormalQuadraticForm n m)
    (hfactor : IsFormalRankOne P) (i j : Fin n) (hij : i ≠ j)
    (t z : Rw m) (hf : crossPolynomial (P s(i,i)) (P s(i,j)) (P s(j,j)) t = 0)
    (hz : z * (P s(i,j) - 2 * P s(i,i) * t) = 1) :
    let X : CoeffVector n m := fun k => z * (doubledEntry P j k - t * doubledEntry P i k)
    formalProduct X (fun k => doubledEntry P i k - P s(i,i) * X k) = P := by
  let D := doubledEntry P i
  let E : CoeffVector n m := fun k => doubledEntry P j k - t * D k
  let a := P s(i,i)
  let δ := P s(i,j) - 2 * a * t
  let G : CoeffVector n m := fun k => δ * D k - a * E k
  have he : formalProduct E G = δ ^ 2 • P +
      crossPolynomial a (P s(i,j)) (P s(j,j)) t •
        (formalProduct D D - (4 * a) • P) := by
    obtain ⟨L, M, rfl⟩ := hfactor
    funext p
    induction p using Sym2.ind with
    | _ k l =>
      by_cases h : k = l <;>
        simp [G, E, D, δ, a, crossPolynomial, doubledEntry_formalProduct,
          formalProduct_apply, hij, h] <;> ring
  change crossPolynomial a _ _ t = 0 at hf
  rw [hf, zero_smul, add_zero] at he
  change z * δ = 1 at hz
  have hy : (fun k => D k - a * (z * E k)) = z • G := by
    funext k
    change D k - a * (z * E k) = z * (δ * D k - a * E k)
    calc
      _ = (z * δ) * D k - a * (z * E k) := by rw [hz]; ring
      _ = _ := by ring
  change formalProduct (z • E) (fun k => D k - a * (z * E k)) = P
  rw [hy, formalProduct_smul_left, formalProduct_smul_right, he, smul_smul,
    smul_smul, show z * z * δ ^ 2 = 1 by rw [← pow_two, ← mul_pow, hz, one_pow], one_smul]

private theorem unit_square_eq_one_of_width_le_two {m : ℕ}
    (hm : 1 ≤ m) (hm₂ : m ≤ 2) {x : Rw m} (hx : IsUnit x) :
    x ^ 2 = 1 := by
  have hmCases : m = 1 ∨ m = 2 := by omega
  have hxOdd := (isUnit_iff_odd_val hm x).mp hx
  rcases hmCases with rfl | rfl
  · have hxval : x.val = 1 := by
      rcases hxOdd with ⟨k, hk⟩
      have hlt := ZMod.val_lt x
      norm_num at hlt
      omega
    rw [show x = (x.val : Rw 1) by
      exact (ZMod.natCast_zmod_val x).symm, hxval]
    norm_num
  · have hxval : x.val = 1 ∨ x.val = 3 := by
      rcases hxOdd with ⟨k, hk⟩
      have hlt := ZMod.val_lt x
      norm_num at hlt
      omega
    rw [show x = (x.val : Rw 2) by
      exact (ZMod.natCast_zmod_val x).symm]
    rcases hxval with hxval | hxval
    · rw [hxval]
      norm_num
    · rw [hxval]
      apply ZMod.val_injective
      change ZMod.val ((3 : Rw 2) * 3) = ZMod.val (1 : Rw 2)
      rw [ZMod.val_mul]
      change 3 * 3 % 4 = 1
      norm_num

private theorem odd_square_mod_eight {m : ℕ} (hm : 3 ≤ m)
    {x : Rw m} (hx : IsUnit x) : x.val ^ 2 % 8 = 1 := by
  have hxOdd := (isUnit_iff_odd_val (by omega : 1 ≤ m) x).mp hx
  have hrange : x.val % 8 = 1 ∨ x.val % 8 = 3 ∨
      x.val % 8 = 5 ∨ x.val % 8 = 7 := by
    rcases hxOdd with ⟨k, hk⟩
    have hmod := Nat.mod_add_div x.val 8
    have hlt := Nat.mod_lt x.val (by omega : 0 < 8)
    omega
  rcases hrange with h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem unit_square_val_mod_eight {m : ℕ} (hm : 3 ≤ m)
    {x U : Rw m} (hx : IsUnit x) (hU : x ^ 2 = U) :
    U.val % 8 = 1 := by
  have hdiv : 8 ∣ 2 ^ m := by
    have heq : 8 = 2 ^ 3 := by norm_num
    rw [heq]
    exact Nat.pow_dvd_pow 2 hm
  have hval : U.val = (x.val * x.val) % 2 ^ m := by
    rw [← hU, pow_two, ZMod.val_mul]
  calc
    U.val % 8 = ((x.val * x.val) % 2 ^ m) % 8 := by rw [hval]
    _ = x.val ^ 2 % 8 := by
      simpa only [pow_two] using (Nat.mod_mod_of_dvd (x.val * x.val) hdiv)
    _ = 1 := odd_square_mod_eight hm hx

-- Both projections come from the same coupled Newton run.
private theorem newtonOddSquareData_spec {m : ℕ} (hm : 1 ≤ m)
    {U x : Rw m} (hx : IsUnit x) (hU : x ^ 2 = U) :
    newtonOddSquareRoot m U ^ 2 = U ∧
    newtonOddSquareInverse m U * newtonOddSquareRoot m U = 1 := by
  by_cases hsmall : m ≤ 2
  · have hu : U = 1 := hU.symm.trans (unit_square_eq_one_of_width_le_two hm hsmall hx)
    simp [newtonOddSquareInverse, newtonOddSquareRoot, newtonOddSquareData, hsmall, hu]
  let k := U.val / 8
  let q : Rw m := ((2 * k : ℕ) : Rw m)
  have he : CoupledNewton.Even q := by
    refine ⟨(k : Rw m), ?_⟩
    simp [q]
  let out := (CoupledNewton.execute m 1 1 (-q)).output
  obtain ⟨ht, hi⟩ := CoupledNewton.execute_formalSquare_application m hm q he
  have ht' : out.1 ^ 2 + out.1 = q := sub_eq_zero.mp ht
  have hi' : out.2 * (2 * out.1 + 1) = 1 := (sub_eq_zero.mp hi).symm
  simp only [newtonOddSquareRoot, newtonOddSquareInverse, newtonOddSquareData,
    ite_eq_right hsmall]
  constructor
  · have hval : 1 + 8 * k = U.val := by
      have h := Nat.mod_add_div U.val 8
      rw [unit_square_val_mod_eight (by omega) hx hU] at h
      exact h
    calc
      (1 + 2 * out.1) ^ 2 = 1 + 4 * q := by rw [← ht']; ring
      _ = ((1 + 8 * k : ℕ) : Rw m) := by unfold q; push_cast; ring
      _ = U := by rw [hval, ZMod.natCast_zmod_val]
  · change out.2 * (1 + 2 * out.1) = 1
    rw [_root_.add_comm, hi']

private theorem oddCross_candidate_factorizes {n m : ℕ}
    (hm : 1 ≤ m) (P : FormalQuadraticForm n m)
    (hfactor : IsFormalRankOne P) (i j : Fin n)
    (hij : i ≠ j) (hb : IsUnit (P s(i, j))) :
    let a := P s(i, i)
    let b := P s(i, j)
    let c := P s(j, j)
    let out := CoupledNewton.execute m a (-b) c
    formalProduct
        (fun k => -out.output.2 *
          (doubledEntry P j k - out.output.1 * doubledEntry P i k))
        (fun k => doubledEntry P i k - a *
          (-out.output.2 *
            (doubledEntry P j k - out.output.1 * doubledEntry P i k))) = P := by
  let a := P s(i, i)
  let b := P s(i, j)
  let c := P s(j, j)
  let out := CoupledNewton.execute m a (-b) c
  change formalProduct
      (fun k => -out.output.2 *
        (doubledEntry P j k - out.output.1 * doubledEntry P i k))
      (fun k => doubledEntry P i k - a *
        (-out.output.2 *
          (doubledEntry P j k - out.output.1 * doubledEntry P i k))) = P
  have hcompatible : CoupledNewton.Even
      (CoupledNewton.polynomial a (-b) c (CoupledNewton.initialBit c)) := by
    by_cases hc : IsUnit c
    · have ha : ¬ IsUnit a := by
        intro hu
        obtain ⟨L, M, h⟩ := hfactor
        simp [a, c, ← h, formalProduct_apply] at hu hc
        apply not_isUnit_add_units hm (hu.1.mul hc.2) (hc.1.mul hu.2)
        simpa [← h, formalProduct_apply, hij] using hb
      rw [CoupledNewton.initialBit_eq_one_of_odd m hm c (coupledOdd_of_isUnit hm hc)]
      simp [CoupledNewton.polynomial]
      exact coupledEven_of_not_isUnit hm (by
        rw [_root_.add_assoc]
        exact not_isUnit_add_nonunits hm ha (not_isUnit_add_units hm hb.neg hc))
    · have he := coupledEven_of_not_isUnit hm hc
      rw [CoupledNewton.initialBit_eq_zero_of_even m hm c he]
      simpa [CoupledNewton.polynomial] using he
  have hB : CoupledNewton.Odd (-b) := by
    apply coupledOdd_of_isUnit hm
    simpa [b] using hb.neg
  have hnewton := CoupledNewton.execute_oddCross_quadratic_application
    m hm a (-b) c hB hcompatible
  have hroot : crossPolynomial a b c out.output.1 = 0 := by
    convert hnewton.1 using 1
    · simp [crossPolynomial, CoupledNewton.polynomial, a, b, c, out]
      ring
  have hderivative : out.output.2 *
      (2 * a * out.output.1 - b) = 1 := by
    have hzero : 1 - out.output.2 *
        (2 * a * out.output.1 - b) = 0 := by
      convert hnewton.2 using 1
      · simp [CoupledNewton.derivative, a, b, out]
        ring
    exact (sub_eq_zero.mp hzero).symm
  apply polar_reconstruction P hfactor i j hij out.output.1 (-out.output.2) hroot
  change -out.output.2 * (b - 2 * a * out.output.1) = 1
  rw [← hderivative]
  ring

private theorem scalar_square_eq_self_width_one {x : Rw 1} : x ^ 2 = x := by
  have hxval : x.val = 0 ∨ x.val = 1 := by
    have hlt := ZMod.val_lt x
    norm_num at hlt
    omega
  apply ZMod.val_injective
  rcases hxval with hx | hx
  · rw [show x = 0 by
      apply ZMod.val_injective
      simpa using hx]
    norm_num
  · rw [show x = 1 by
      apply ZMod.val_injective
      have hone : ZMod.val (1 : Rw 1) = 1 := by
        rw [ZMod.val_one_eq_one_mod]
        norm_num
      rw [hone]
      exact hx]
    norm_num

private theorem formalSquareCandidate_correct {n m : ℕ}
    (hm : 1 ≤ m)
    (T : FormalQuadraticForm n m) (j : Fin n)
    (y : CoeffVector n m) (hT : formalProduct y y = T)
    (hinv : newtonOddSquareInverse m (T s(j, j)) *
      newtonOddSquareRoot m (T s(j, j)) = 1)
    (hroot : newtonOddSquareRoot m (T s(j, j)) ^ 2 = T s(j, j)) :
    formalProduct
      (fun k => if m = 1 then T s(k, k) else
        newtonOddSquareInverse m (T s(j, j)) *
          half (doubledEntry T j k))
      (fun k => if m = 1 then T s(k, k) else
        newtonOddSquareInverse m (T s(j, j)) *
          half (doubledEntry T j k)) = T := by
  let X : CoeffVector n m := fun k => if m = 1 then T s(k, k) else
    newtonOddSquareInverse m (T s(j, j)) * half (doubledEntry T j k)
  change formalProduct X X = T
  by_cases hmOne : m = 1
  · have hdiag (k : Fin n) : y k ^ 2 = T s(k, k) := by
      have h := congrArg (fun F : FormalQuadraticForm n m => F s(k, k)) hT
      simpa [formalProduct_apply, pow_two] using h
    have hX : X = y := by
      funext k
      dsimp [X]
      simp [hmOne]
      rw [← hdiag k]
      subst m
      exact scalar_square_eq_self_width_one
    rw [hX, hT]
  · let K : CoeffVector n m := fun k => half (doubledEntry T j k)
    have hrow (k : Fin n) : doubledEntry T j k = 2 * (y j * y k) := by
      rw [← hT, doubledEntry_formalSquare]
      ring
    have hc (k : Fin n) : doubledEntry T j k = 2 * K k := by
      unfold K
      rw [hrow, half_double_mul hm]
    have he : formalProduct (y j • y - K) (y j • y - K) = 0 := by
      apply square_zero_of_two_torsion (by omega)
      intro k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, ← hc k, hrow k, sub_self]
    have hk := diagonal_identity T j y y K hT hc
    rw [he, sub_eq_zero] at hk
    have hX : X = newtonOddSquareInverse m (T s(j,j)) • K := by
      funext k
      simp [X, hmOne, K]
    rw [hX, formalSquare_smul, hk, smul_smul]
    have hi := congrArg (fun x : Rw m => x ^ 2) hinv
    rw [mul_pow, hroot, one_pow] at hi
    rw [hi, one_smul]

private theorem primitive_diagonal_of_no_unit_cross {n m : ℕ}
    {P : FormalQuadraticForm n m} (hprim : PrimitiveForm P)
    (hcross : ∀ i j, i ≠ j → ¬ IsUnit (P s(i, j))) :
    ∃ i, IsUnit (P s(i, i)) := by
  obtain ⟨p, hp⟩ := hprim
  induction p using Sym2.ind with
  | _ i j =>
      by_cases hij : i = j
      · subst j
        exact ⟨i, hp⟩
      · exact False.elim (hcross i j hij hp)

private theorem firstOddDiagonal_exists {n m : ℕ} (hm : 1 ≤ m)
    (P : FormalQuadraticForm n m) {i : Fin n}
    (hi : IsUnit (P s(i, i))) : ∃ j, firstOddDiagonal? P = some j := by
  classical
  by_cases hnone : firstOddDiagonal? P = none
  · have hfalse := (triangleFindDiagonal?_eq_none_iff _).mp
      (by simpa [firstOddDiagonal?] using hnone) i
    have htrue : decide (dyadicVal (P s(i, i)) = 0) = true :=
      decide_eq_true ((dyadicVal_eq_zero_iff_isUnit hm _).mpr hi)
    rw [hfalse] at htrue
    cases htrue
  · cases hscan : firstOddDiagonal? P with
    | none => exact False.elim (hnone hscan)
    | some j => exact ⟨j, rfl⟩

private theorem firstMinDiagonal_exists {n m : ℕ}
    (S : FormalQuadraticForm n m) {d : ℕ} {i : Fin n}
    (hi : dyadicVal (S s(i, i)) = d) :
    ∃ j, firstMinDiagonal? S d = some j := by
  classical
  by_cases hnone : firstMinDiagonal? S d = none
  · have hfalse := (triangleFindDiagonal?_eq_none_iff _).mp
      (by simpa [firstMinDiagonal?] using hnone) i
    have htrue : decide (dyadicVal (S s(i, i)) = d) = true := decide_eq_true hi
    rw [hfalse] at htrue
    cases htrue
  · cases hscan : firstMinDiagonal? S d with
    | none => exact False.elim (hnone hscan)
    | some j => exact ⟨j, rfl⟩

-- Work entirely at the active precision. The caller handles content removal.
private theorem diagonal_computeBranch_complete {n m : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (P : FormalQuadraticForm n m)
    (hfactorP : IsFormalRankOne P) (hcrossScan : firstOddCross? P = none)
    (i : Fin n) (hdiagScan : firstOddDiagonal? P = some i) :
    ∃ params : CandidateBranch n m, computeBranch P = some params ∧
      formalProduct (fun k => (evalLM P params k).1) (fun k => (evalLM P params k).2) = P := by
  have hcrossNonunit : ∀ k, k ≠ i → ¬ IsUnit (P s(i, k)) := by
    intro k hki
    exact firstOddCross_none_spec hm P hcrossScan (Ne.symm hki)
  have ha : IsUnit (P s(i, i)) := by
    exact firstOddDiagonal_some_spec hm P hdiagScan
  obtain ⟨L, M, hfac⟩ := hfactorP
  let y : CoeffVector n m := M i • L - centerVector P i
  let S : FormalQuadraticForm n m := squareTarget P i
  have hSquare : formalProduct y y = S := by
    simpa [y, S] using (squareTarget_eq_formalSquare hm P i L M hfac hcrossNonunit).symm
  let aInv := newtonInverse m (P s(i, i))
  have hinv : aInv * P s(i, i) = 1 := by
    rw [_root_.mul_comm]
    exact newtonInverse_spec hm ha
  let d := diagonalContent S
  have hdSquare : d = min m (vectorContent y + vectorContent y) := by
    unfold d
    rw [← hSquare, diagonalContent_square hm hn]

  by_cases hd : d = m
  · let params : CandidateBranch n m := .diagonalZero i aInv
    refine ⟨params, ?_, ?_⟩
    · simp [computeBranch, params, aInv, hcrossScan, hdiagScan,
        show diagonalContent (squareTarget P i) = m from hd]
    have hSzero : S = 0 := by
      apply (formContent_eq_width_iff_zero hm S).mp
      rw [← hSquare, formalProduct_content hm hn, ← hdSquare, hd]
    have hz : formalProduct (0 : CoeffVector n m) 0 = S :=
      (formalProduct_zero_left 0).trans hSzero.symm
    simpa [evalLM, params, centerVector] using diagonal_reconstruct P i aInv 0 hinv hz
  · have hdlt : d < m := lt_of_le_of_ne (diagonalContent_le_width S) hd
    let s := d / 2
    have hcontent : d = s + s := by change d = d / 2 + d / 2; omega
    have hs : s ≤ vectorContent y := by omega
    have h2s : s + s ≤ m := by omega
    have h2slt : s + s < m := by omega
    have hrootWidth : 1 ≤ m - (s + s) := by omega
    let x := dividedVector (by omega : s ≤ m) (by omega : m - (s + s) ≤ m - s) y
    have hx := product_transport hm h2s y y hs hs
    rw [hSquare] at hx
    obtain ⟨hxSquare, hSrestore⟩ := hx
    let T : FormalQuadraticForm n (m - (s + s)) := fun p =>
      exactDivPowTwo h2s (S p)
    have hxT : formalProduct x x = T := by simpa [T] using hxSquare
    obtain ⟨j0, hj0⟩ := exists_eq_boundedMin m
      (⟨0, by omega⟩ : Fin n)
      (fun j : Fin n => dyadicVal (S s(j, j)))
      (fun j => dyadicVal_le_width hm (S s(j, j)))
    obtain ⟨j, hminScan⟩ := firstMinDiagonal_exists S
      (show dyadicVal (S s(j0, j0)) = d from hj0)
    have hjval : dyadicVal (S s(j, j)) = d :=
      firstMinDiagonal_some_spec S d hminScan
    have hunitT : IsUnit (T s(j, j)) :=
      exactDivPowTwo_isUnit_of_val_eq hm h2slt (hjval.trans hcontent)
    have hdiagX : x j * x j = T s(j, j) := by
      simpa [formalProduct_apply] using congrFun hxT s(j, j)
    rw [← hdiagX] at hunitT
    have hunitX := (IsUnit.mul_iff.mp hunitT).1
    let ell := m - (s + s)
    have hdiagXpow : (x j) ^ 2 = T s(j, j) := by
      simpa [pow_two] using hdiagX
    obtain ⟨hroot, hinvRoot⟩ := newtonOddSquareData_spec hrootWidth hunitX hdiagXpow
    let xCandidate : CoeffVector n ell := fun k =>
      if ell = 1 then T s(k, k) else
        newtonOddSquareInverse ell (T s(j, j)) * half (doubledEntry T j k)
    have hcandidate : formalProduct xCandidate xCandidate = T := by
      simpa [xCandidate] using formalSquareCandidate_correct hrootWidth
        T j x hxT hinvRoot hroot
    let z : CoeffVector n m := fun k =>
      scaleLift (by omega : s ≤ m)
        (reprLift (by omega : ell ≤ m - s) (xCandidate k))
    have hz : formalProduct z z = S := by
      have h := formalProduct_scaleLift_scaleLift h2s
        (fun k => reprLift (by omega : ell ≤ m - s) (xCandidate k))
        (fun k => reprLift (by omega : ell ≤ m - s) (xCandidate k))
      simp only [reduce_reprLift, hcandidate] at h
      rw [hxT] at hSrestore
      exact h.trans hSrestore.symm
    have hfactorZ := diagonal_reconstruct P i aInv z hinv hz
    let params : CandidateBranch n m := .diagonalSquare i j aInv s h2s
      (newtonOddSquareInverse ell (T s(j, j)))
    refine ⟨params, ?_, ?_⟩
    · have hnotodd : d % 2 ≠ 1 := by omega
      unfold d S at hd hnotodd
      unfold d S at hminScan
      simp [computeBranch, params, T, ell, s, d, S, aInv,
        hcrossScan, hdiagScan, hd, hnotodd, hminScan]
    · simpa [evalLM, params, T, ell, xCandidate, z, aInv] using hfactorZ

private theorem factorRankOne?_some_of_activeFactors {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    (hcontentNe : formContent Q ≠ w)
    {params : CandidateBranch n (w - formContent Q)}
    (hparams : computeParams Q = some params)
    (hactive : formalProduct (fun k => (evalLM (activeForm Q) params k).1)
      (fun k => (evalLM (activeForm Q) params k).2) = activeForm Q) :
    ∃ u v, factorRankOne? hn hw Q = some (u, v) := by
  let U : CoeffVector n (w - formContent Q) :=
    fun k => (evalLM (activeForm Q) params k).1
  let V : CoeffVector n (w - formContent Q) :=
    fun k => (evalLM (activeForm Q) params k).2
  have hcheck : candidateCheck (activeForm Q) U V = true :=
    (candidateCheck_eq_true_iff (activeForm Q) U V).2 hactive
  refine ⟨(fun k => scaleLift (formContent_le_width Q) (U k)),
    (fun k => reprLift (Nat.sub_le w (formContent Q)) (V k)), ?_⟩
  have hparamsAt : computeParamsAt Q (formContent Q)
      (formContent_le_width Q) = some params := hparams
  have hcheckAt : candidateCheck
      (activeFormAt Q (formContent Q) (formContent_le_width Q))
      (fun k => (evalLM (activeFormAt Q (formContent Q)
        (formContent_le_width Q)) params k).1)
      (fun k => (evalLM (activeFormAt Q (formContent Q)
        (formContent_le_width Q)) params k).2) = true := by
    simpa [U, V, activeForm] using hcheck
  unfold factorRankOne?
  dsimp only
  simp [hcontentNe, hparamsAt, hcheckAt, U, V]
  constructor <;> rfl

theorem factorRankOne?_complete_of_factorization {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    (hfactor : IsFormalRankOne Q) :
    ∃ u v, factorRankOne? hn hw Q = some (u, v) := by
  by_cases hzero : formContent Q = w
  · have hQzero : Q = 0 := (formContent_eq_width_iff_zero hw Q).mp hzero
    subst Q
    have hcontent0 : formContent (0 : FormalQuadraticForm n w) = w :=
      (formContent_eq_width_iff_zero hw _).2 rfl
    exact ⟨canonicalFirstBasis n w, 0, by
      simp [factorRankOne?, hcontent0]⟩
  · have hcontentNe : formContent Q ≠ w := hzero
    have hQne : Q ≠ 0 := by
      intro hq
      subst Q
      apply hcontentNe
      exact (formContent_eq_width_iff_zero hw _).2 rfl
    let P := activeForm Q
    let m := w - formContent Q
    have hcontent_lt : formContent Q < w := by
      apply lt_of_le_of_ne (formContent_le_width Q)
      intro heq
      exact hQne ((formContent_eq_width_iff_zero hw Q).mp heq)
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hfactorP : IsFormalRankOne P := by
      rcases hfactor with ⟨U, V, hUV⟩
      obtain ⟨U', V', hU'V'⟩ :=
        activeForm_factorization_of_factorization hw hn hUV hQne
      exact ⟨U', V', hU'V'⟩
    cases hcrossScan : firstOddCross? P with
    | none =>
        have hprimitive : PrimitiveForm P :=
          (formContent_eq_zero_iff_primitive hm hn P).mp
            (activeForm_primitive hw hn hQne)
        have hnoUnit : ∀ i j, i ≠ j → ¬ IsUnit (P s(i, j)) := by
          intro i j hij
          exact firstOddCross_none_spec hm P hcrossScan hij
        obtain ⟨i₀, hi₀⟩ := primitive_diagonal_of_no_unit_cross
          hprimitive hnoUnit
        obtain ⟨i, hdiagScan⟩ := firstOddDiagonal_exists hm P hi₀
        obtain ⟨params, hparams, hactive⟩ :=
          diagonal_computeBranch_complete hm hn P hfactorP hcrossScan i hdiagScan
        apply factorRankOne?_some_of_activeFactors hn hw Q hcontentNe (params := params)
        · rw [computeParams_eq_computeBranch Q hcontentNe]
          exact hparams
        · exact hactive
    | some ij =>
        let i := ij.1
        let j := ij.2
        have hcross := firstOddCross_some_spec hm P hcrossScan
        let out := CoupledNewton.execute m (P s(i, i))
          (-P s(i, j)) (P s(j, j))
        let params : CandidateBranch n m :=
          .oddCross i j out.output.1 out.output.2
        have hparams : computeParams Q = some params := by
          rw [computeParams_eq_computeBranch Q hcontentNe]
          simp [computeBranch, params, P, m, out, i, j, hcrossScan]
        have hactive : formalProduct (fun k => (evalLM (activeForm Q) params k).1)
            (fun k => (evalLM (activeForm Q) params k).2) = P := by
          simpa [evalLM, params, P, m, out] using
            oddCross_candidate_factorizes hm P hfactorP i j
              hcross.1 hcross.2
        exact factorRankOne?_some_of_activeFactors hn hw Q hcontentNe
          hparams hactive

theorem factorRankOne?_isSome_iff {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w) :
    (factorRankOne? hn hw Q).isSome ↔ IsFormalRankOne Q := by
  constructor
  · intro hsome
    cases hresult : factorRankOne? hn hw Q with
    | none => simp [hresult] at hsome
    | some uv =>
        rcases uv with ⟨u, v⟩
        exact ⟨u, v, factorRankOne?_sound hn hw Q hresult⟩
  · intro hfactor
    obtain ⟨u, v, hresult⟩ :=
      factorRankOne?_complete_of_factorization hn hw Q hfactor
    simp [hresult]

theorem factorRankOne?_zero (hn : 1 ≤ n) (hw : 1 ≤ w) :
    factorRankOne? hn hw (0 : FormalQuadraticForm n w) =
      some (canonicalFirstBasis n w, 0) := by
  have hcontent0 : formContent (0 : FormalQuadraticForm n w) = w :=
    (formContent_eq_width_iff_zero hw _).2 rfl
  simp [factorRankOne?, hcontent0]
