module

public import Dyadic.RankOne.Constructive
import all Dyadic.RankOne.Constructive
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Root-free decision for formal quadratic forms over dyadic rings

The Boolean path uses only content reduction, pivot scans, low-bit tests and
coefficient identities. Scalar lifting appears exclusively in existence proofs.
-/

namespace Dyadic.RankOne.RootFree

variable {n m : ℕ}

def same (P Q : FormalQuadraticForm n m) : Bool :=
  triangleFold (fun ok i j => ok && decide (P s(i,j) = Q s(i,j))) true

private theorem same_iff (P Q : FormalQuadraticForm n m) :
    same P Q = true ↔ P = Q := by
  unfold same
  rw [triangleFold_all_iff]
  constructor
  · intro h
    funext p
    induction p using Sym2.ind with
    | _ i j =>
      rcases le_total i.val j.val with hij | hji
      · exact of_decide_eq_true (h i j hij)
      · simpa only [Sym2.eq_swap] using of_decide_eq_true (h j i hji)
  · rintro rfl i j _
    simp

def polarRhs (P : FormalQuadraticForm n m) (i j : Fin n) : FormalQuadraticForm n m :=
  let D := doubledEntry P i
  let F := doubledEntry P j
  P s(i,j) • formalProduct D F - P s(i,i) • formalProduct F F -
    P s(j,j) • formalProduct D D

def crossTest (P : FormalQuadraticForm n m) (i j : Fin n) : Bool :=
  let a := P s(i,i)
  let b := P s(i,j)
  let c := P s(j,j)
  decide (¬ (a.val % 2 = 1 ∧ c.val % 2 = 1)) &&
    same (polarRhs P i j) ((b ^ 2 - 4 * a * c) • P)

-- A compatible binary pivot splits. The two witnesses are proof-only.
private theorem splitPivot (hm : 1 ≤ m) (a b c : Rw m) (hb : IsUnit b)
    (hac : ¬ (IsUnit a ∧ IsUnit c)) :
    ∃ t z : Rw m, a * t ^ 2 - b * t + c = 0 ∧ z * (b - 2 * a * t) = 1 := by
  have hc : CoupledNewton.Even
      (CoupledNewton.polynomial a (-b) c (CoupledNewton.initialBit c)) := by
    by_cases h : IsUnit c
    · rw [CoupledNewton.initialBit_eq_one_of_odd m hm c (coupledOdd_of_isUnit hm h)]
      simp [CoupledNewton.polynomial]
      apply coupledEven_of_not_isUnit hm
      rw [_root_.add_assoc]
      exact not_isUnit_add_nonunits hm (fun ha => hac ⟨ha,h⟩) (not_isUnit_add_units hm hb.neg h)
    · have he := coupledEven_of_not_isUnit hm h
      rw [CoupledNewton.initialBit_eq_zero_of_even m hm c he]
      simpa [CoupledNewton.polynomial] using he
  let out := (CoupledNewton.execute m a (-b) c).output
  obtain ⟨ht, hz⟩ := CoupledNewton.execute_oddCross_quadratic_application
    m hm a (-b) c (coupledOdd_of_isUnit hm hb.neg) hc
  refine ⟨out.1, -out.2, ?_, ?_⟩
  · simpa [out, CoupledNewton.polynomial, sub_eq_add_neg] using ht
  · have hi : out.2 * (2 * a * out.1 - b) = 1 := by
      simpa [out, CoupledNewton.derivative, sub_eq_add_neg] using (sub_eq_zero.mp hz).symm
    rw [← hi]
    ring

theorem crossTest_iff (hm : 1 ≤ m) (P : FormalQuadraticForm n m)
    (i j : Fin n) (hij : i ≠ j) (hb : IsUnit (P s(i,j))) :
    crossTest P i j = true ↔ IsFormalRankOne P := by
  simp only [crossTest, Bool.and_eq_true, decide_eq_true_eq, same_iff,
    ← Nat.odd_iff, ← isUnit_iff_odd_val hm]
  constructor
  · rintro ⟨hac, hp⟩
    let a := P s(i,i)
    let b := P s(i,j)
    let c := P s(j,j)
    obtain ⟨t,z,ht,hz⟩ := splitPivot hm a b c hb hac
    let δ := b - 2 * a * t
    let D := doubledEntry P i
    let E : CoeffVector n m := fun k => doubledEntry P j k - t * D k
    let G : CoeffVector n m := fun k => δ * D k - a * E k
    have hc : c = b * t - a * t ^ 2 := by
      calc
        c = (a * t ^ 2 - b * t + c) + (b * t - a * t ^ 2) := by ring
        _ = _ := by rw [ht]; ring
    have he : formalProduct E G = polarRhs P i j := by
      unfold polarRhs
      change _ = b • _ - a • _ - c • _
      rw [hc]
      funext p
      induction p using Sym2.ind with
      | _ k l => by_cases h : k = l <;>
          simp [formalProduct_apply, h, E, G, δ, D] <;> ring
    have hd : b ^ 2 - 4 * a * c = δ ^ 2 := by rw [hc]; unfold δ; ring
    refine ⟨z • E, z • G, ?_⟩
    rw [formalProduct_smul_left, formalProduct_smul_right, he, hp, smul_smul, smul_smul]
    change (z * z * (b ^ 2 - 4 * a * c)) • P = P
    rw [hd, ← pow_two, ← mul_pow, show z * δ = 1 from hz, one_pow, one_smul]
  · rintro ⟨L,M,rfl⟩
    constructor
    · rintro ⟨ha,hc⟩
      simp [formalProduct_apply] at ha hc
      apply not_isUnit_add_units hm (ha.1.mul hc.2) (hc.1.mul ha.2)
      simpa [formalProduct_apply,hij] using hb
    · funext p
      induction p using Sym2.ind with
      | _ k l => by_cases h : k = l <;>
          simp [polarRhs, formalProduct_apply, doubledEntry_formalProduct, hij, h] <;> ring

def IsSquareForm (T : FormalQuadraticForm n m) : Prop :=
  ∃ y, formalProduct y y = T

-- The canonical representative of an odd square is 1 mod 8 even at
-- widths 1 and 2, where it is exactly 1.
private theorem squareUnit (hm : 1 ≤ m) (d : Rw m) (hd : d.val % 8 = 1) :
    ∃ r z : Rw m, r ^ 2 = d ∧ z * r = 1 := by
  let k := d.val / 8
  let q : Rw m := ((2 * k : ℕ) : Rw m)
  have he : CoupledNewton.Even q := by
    refine ⟨(k : Rw m), ?_⟩
    simp [q]
  let out := (CoupledNewton.execute m 1 1 (-q)).output
  obtain ⟨ht, hi⟩ := CoupledNewton.execute_formalSquare_application m hm q he
  have ht' : out.1 ^ 2 + out.1 = q := sub_eq_zero.mp ht
  have hi' : out.2 * (2 * out.1 + 1) = 1 := (sub_eq_zero.mp hi).symm
  refine ⟨1 + 2 * out.1, out.2, ?_, by rw [_root_.add_comm, hi']⟩
  have hv : 1 + 8 * k = d.val := hd ▸ Nat.mod_add_div d.val 8
  calc
    (1 + 2 * out.1) ^ 2 = 1 + 4 * q := by rw [← ht']; ring
    _ = ((1 + 8 * k : ℕ) : Rw m) := by unfold q; push_cast; ring
    _ = d := by rw [hv, ZMod.natCast_zmod_val]

def squareRow (T : FormalQuadraticForm n m) (j : Fin n) : CoeffVector n m :=
  fun k => if m = 1 then T s(k,k) else half (doubledEntry T j k)

def squarePivot (T : FormalQuadraticForm n m) (j : Fin n) : Bool :=
  let d := T s(j,j)
  let K := squareRow T j
  decide (d.val % 8 = 1) && candidateCheck (d • T) K K

theorem squarePivot_iff (hm : 1 ≤ m) (T : FormalQuadraticForm n m)
    (j : Fin n) (hd : IsUnit (T s(j,j))) :
    squarePivot T j = true ↔ IsSquareForm T := by
  simp only [squarePivot, Bool.and_eq_true, decide_eq_true_eq, candidateCheck_eq_true_iff]
  constructor
  · rintro ⟨h,hK⟩
    obtain ⟨r,z,hr,hz⟩ := squareUnit hm _ h
    refine ⟨z • squareRow T j, ?_⟩
    rw [formalSquare_smul, hK, smul_smul]
    have hi := congrArg (fun x : Rw m => x ^ 2) hz
    rw [mul_pow, hr, one_pow] at hi
    rw [hi, one_smul]
  · rintro ⟨y,hT⟩
    have hy : y j ^ 2 = T s(j,j) := by
      simpa [formalProduct_apply, pow_two] using congrFun hT s(j,j)
    have hu : IsUnit (y j) := by
      rw [← hy, pow_two] at hd
      exact (IsUnit.mul_iff.mp hd).1
    constructor
    · by_cases hs : m ≤ 2
      · rw [← hy, unit_square_eq_one_of_width_le_two hm hs hu,
          ZMod.val_one_eq_one_mod]
        have h : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
        rw [Nat.mod_eq_of_lt h]
      · exact unit_square_val_mod_eight (by omega) hu hy
    · by_cases h : m = 1
      · subst m
        have hk : squareRow T j = y := by
          funext k
          simp [squareRow, ← hT, formalProduct_apply, ← pow_two, scalar_square_eq_self_width_one]
        rw [hk, hT, ← hy, unit_square_eq_one_of_width_le_two hm (by decide) hu, one_smul]
      let K := squareRow T j
      have hrow (k : Fin n) : doubledEntry T j k = 2 * (y j * y k) := by
        rw [← hT, doubledEntry_formalSquare]
        ring
      have hc (k : Fin n) : doubledEntry T j k = 2 * K k := by
        simp [K, squareRow, h, hrow, half_double_mul hm]
      have he : formalProduct (y j • y - K) (y j • y - K) = 0 := by
        apply square_zero_of_two_torsion (by omega)
        intro k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, ← hc k, hrow k, sub_self]
      exact sub_eq_zero.mp ((diagonal_identity T j y y K hT hc).trans he)

def primitiveSquare (T : FormalQuadraticForm n m) : Bool :=
  match firstOddDiagonalExec? T with
  | none => false
  | some j => squarePivot T j

theorem primitiveSquare_iff (hm : 1 ≤ m) (hn : 1 ≤ n)
    (T : FormalQuadraticForm n m) (ht : formContent T = 0) :
    primitiveSquare T = true ↔ IsSquareForm T := by
  unfold primitiveSquare
  rw [firstOddDiagonalExec_eq]
  cases hs : firstOddDiagonal? T with
  | some j => exact squarePivot_iff hm T j (firstOddDiagonal_some_spec hm T hs)
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨y,h⟩
    rw [← h, formalProduct_content hm hn] at ht
    obtain ⟨k,hk⟩ := exists_coordinate_eq_vectorContent hm hn y
    have hu := (dyadicVal_eq_zero_iff_isUnit hm (y k)).mp (by omega)
    apply firstOddDiagonal_none_spec hm T hs k
    simpa [← h, formalProduct_apply] using hu.mul hu

-- Use the full content of S. This also rejects an off-diagonal entry
-- of smaller valuation than every diagonal, before any division loses it.
def squareTest (S : FormalQuadraticForm n m) : Bool :=
  let e := formContent S
  if e = m then true else
    decide (e % 2 = 0) && primitiveSquare (activeFormAt S e (formContent_le_width S))

private theorem squareShift (hm : 1 ≤ m) (hn : 1 ≤ n)
    (S : FormalQuadraticForm n m) (s : ℕ) (he : formContent S = s + s)
    (hlt : s + s < m) :
    IsSquareForm (activeFormAt S (s+s) hlt.le) ↔ IsSquareForm S := by
  constructor
  · rintro ⟨x,hx⟩
    let u : CoeffVector n (m-s) := fun i =>
      reprLift (by omega : m - (s+s) ≤ m-s) (x i)
    refine ⟨fun i => scaleLift (by omega : s ≤ m) (u i), ?_⟩
    have h := formalProduct_scaleLift_scaleLift hlt.le u u
    simp only [u, reduce_reprLift, hx] at h
    refine h.trans ?_
    funext p
    apply exactDivPowTwo_spec
    apply (powTwo_dvd_val_iff_le_dyadicVal hm hlt.le _).mpr
    rw [← he]
    exact formContent_coefficient_le _ _
  · rintro ⟨y,hy⟩
    have hc := formalProduct_content hm hn y y
    rw [hy, he] at hc
    have hs : s ≤ vectorContent y := by omega
    have h := (product_transport hm hlt.le y y hs hs).1
    rw [hy] at h
    exact ⟨_,h⟩

theorem squareTest_iff (hm : 1 ≤ m) (hn : 1 ≤ n) (S : FormalQuadraticForm n m) :
    squareTest S = true ↔ IsSquareForm S := by
  by_cases hz : formContent S = m
  · have h0 := (formContent_eq_width_iff_zero hm S).mp hz
    simp only [squareTest, hz, ↓reduceIte, true_iff]
    exact ⟨0, (formalProduct_zero_left 0).trans h0.symm⟩
  have hlt := lt_of_le_of_ne (formContent_le_width S) hz
  have hne := mt (formContent_eq_width_iff_zero hm S).mpr hz
  simp only [squareTest, hz, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  change _ ∧ primitiveSquare (activeForm S) = true ↔ _
  rw [primitiveSquare_iff (by omega) hn _ (activeForm_primitive hm hn hne)]
  by_cases he : formContent S % 2 = 0
  · rw [and_iff_right he]
    have hs : formContent S = formContent S / 2 + formContent S / 2 := by omega
    have aux (e : ℕ) (hle : e ≤ m) (heq : formContent S = e)
        (es : e = formContent S / 2 + formContent S / 2) :
        IsSquareForm (activeFormAt S e hle) ↔ IsSquareForm S := by
      cases es.symm
      exact squareShift hm hn S _ heq (by omega)
    exact aux _ (formContent_le_width S) rfl hs
  · simp only [he, false_and, false_iff]
    rintro ⟨y,hy⟩
    have hc := formalProduct_content hm hn y y
    rw [hy] at hc
    omega

def primitiveTest (P : FormalQuadraticForm n m) : Bool :=
  match firstOddCrossExec? P with
  | some (i,j) => crossTest P i j
  | none =>
    match firstOddDiagonalExec? P with
    | none => false
    | some i => squareTest (squareTarget P i)

theorem primitiveTest_iff (hm : 1 ≤ m) (hn : 1 ≤ n) (P : FormalQuadraticForm n m)
    (hp : formContent P = 0) : primitiveTest P = true ↔ IsFormalRankOne P := by
  unfold primitiveTest
  rw [firstOddCrossExec_eq]
  cases hs : firstOddCross? P with
  | some ij =>
    obtain ⟨i,j⟩ := ij
    obtain ⟨hij,hb⟩ := firstOddCross_some_spec hm P hs
    exact crossTest_iff hm P i j hij hb
  | none =>
    have hc {i j : Fin n} (h : i ≠ j) := firstOddCross_none_spec hm P hs h
    obtain ⟨k,hk⟩ := primitive_diagonal_of_no_unit_cross
      ((formContent_eq_zero_iff_primitive hm hn P).mp hp) (fun _ _ h => hc h)
    obtain ⟨i,hi⟩ := firstOddDiagonal_exists hm P hk
    simp only [firstOddDiagonalExec_eq, hi, squareTest_iff hm hn]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨a,ha⟩ := firstOddDiagonal_some_spec hm P hi
      have hinv : (↑(a⁻¹) : Rw m) * P s(i,i) = 1 := by rw [← ha]; simp
      exact ⟨_,_,diagonal_reconstruct P i _ z hinv hz⟩
    · rintro ⟨L,M,h⟩
      exact ⟨_, (squareTarget_eq_formalSquare hm P i L M h
        (fun _ hki => hc (Ne.symm hki))).symm⟩

end RootFree

/-- Decide formal rank one without computing factors, roots or inverses. -/
def decideRankOne {n w : ℕ} (Q : FormalQuadraticForm n w) : Bool :=
  let e := formContent Q
  if e = w then true else
    RootFree.primitiveTest (activeFormAt Q e (formContent_le_width Q))

theorem decideRankOne_iff {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    decideRankOne Q = true ↔ IsFormalRankOne Q := by
  by_cases hz : formContent Q = w
  · have h0 := (formContent_eq_width_iff_zero hw Q).mp hz
    simp only [decideRankOne, hz, ↓reduceIte, true_iff]
    exact ⟨0,0,(formalProduct_zero_left 0).trans h0.symm⟩
  have hlt := lt_of_le_of_ne (formContent_le_width Q) hz
  have hne := mt (formContent_eq_width_iff_zero hw Q).mpr hz
  simp only [decideRankOne, hz, ↓reduceIte]
  change RootFree.primitiveTest (activeForm Q) = true ↔ _
  rw [RootFree.primitiveTest_iff (by omega) hn _ (activeForm_primitive hw hn hne)]
  constructor
  · rintro ⟨U,V,h⟩
    exact activeForm_factorization_lifts hw Q h
  · rintro ⟨u,v,h⟩
    exact activeForm_factorization_of_factorization hw hn h hne

theorem decideRankOne_eq_isSome {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    decideRankOne Q = (factorRankOne? hn hw Q).isSome := by
  exact Bool.eq_iff_iff.mpr ((decideRankOne_iff hn hw Q).trans
    (factorRankOne?_isSome_iff hn hw Q).symm)

end Dyadic.RankOne
