module

public import Dyadic.RankOne.RamEval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-- Division followed by truncation to the residual word is independent of
whether the source representative was first reduced modulo the wider word. -/
theorem nat_div_pow_mod_residual (a t m : ℕ) (ht : t ≤ m) :
    (a / 2 ^ t) % 2 ^ (m - t) =
      ((a % 2 ^ m) / 2 ^ t) % 2 ^ (m - t) := by
  have hm : (2 : ℕ) ^ m = 2 ^ (m - t) * 2 ^ t := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : a / 2 ^ t = (a % 2 ^ m) / 2 ^ t +
      2 ^ (m - t) * (a / 2 ^ m) := by
    calc
      a / 2 ^ t = (2 ^ m * (a / 2 ^ m) + a % 2 ^ m) / 2 ^ t := by
        rw [Nat.div_add_mod]
      _ = (a % 2 ^ m + 2 ^ t * (2 ^ (m - t) * (a / 2 ^ m))) / 2 ^ t := by
        rw [hm]
        congr 1
        ring
      _ = (a % 2 ^ m) / 2 ^ t + 2 ^ (m - t) * (a / 2 ^ m) :=
        Nat.add_mul_div_left _ _ (by positivity)
  rw [h1, Nat.add_mul_mod_self_left]

/-- Exact division commutes with the doubled-entry view when the diagonal
coefficient is divisible by the requested power. Off-diagonal entries are
handled without imposing any divisibility assumption on them. -/
theorem exactDivPowTwo_doubledEntry {n m t : ℕ}
    (ht : t ≤ m) (P : FormalQuadraticForm n m) (i j : Fin n)
    (hdiv : 2 ^ t ∣ (P s(i, i)).val) :
    exactDivPowTwo ht (doubledEntry P i j) =
      doubledEntry (fun p => exactDivPowTwo ht (P p)) i j := by
  by_cases hij : i = j
  · subst j
    obtain ⟨q, hq⟩ := hdiv
    have hP : P s(i, i) = ((2 ^ t * q : ℕ) : Rw m) := by
      rw [← ZMod.natCast_zmod_val (P s(i, i)), hq]
    have hPlt : 2 ^ t * q < 2 ^ m := by
      rw [← hq]
      exact ZMod.val_lt _
    have hT : exactDivPowTwo ht (P s(i, i)) = (q : Rw (m - t)) := by
      unfold exactDivPowTwo
      rw [hP, ZMod.val_natCast, Nat.mod_eq_of_lt hPlt,
        Nat.mul_div_cancel_left q (by positivity : 0 < 2 ^ t)]
    have hdouble : doubledEntry P i i = 2 * P s(i, i) := by
      simp [doubledEntry]
    have hscale : (2 : Rw m) * ((2 ^ t * q : ℕ) : Rw m) =
        ((2 ^ t * (2 * q) : ℕ) : Rw m) := by
      rw [show (2 : Rw m) = ((2 : ℕ) : Rw m) from by norm_num,
        ← Nat.cast_mul]
      congr 1
      ring
    have hmoddiv :
        ((2 ^ t * (2 * q)) % 2 ^ m) / 2 ^ t =
          (2 * q) % 2 ^ (m - t) := by
      have h := (nat_div_pow_mod_residual (2 ^ t * (2 * q)) t m ht).symm
      rw [Nat.mul_div_cancel_left (2 * q) (by positivity : 0 < 2 ^ t)] at h
      have hquot :
          (((2 ^ t * (2 * q)) % 2 ^ m) / 2 ^ t) < 2 ^ (m - t) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ t)]
        calc
          (2 ^ t * (2 * q)) % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
          _ = 2 ^ (m - t) * 2 ^ t := by rw [← pow_add]; congr 1; omega
      rw [Nat.mod_eq_of_lt hquot] at h
      exact h
    rw [hdouble, hP, hscale]
    have hleft : exactDivPowTwo ht
        (((2 ^ t * (2 * q) : ℕ) : Rw m)) =
        (((2 * q) % 2 ^ (m - t) : ℕ) : Rw (m - t)) := by
      unfold exactDivPowTwo
      rw [ZMod.val_natCast, hmoddiv]
    rw [hleft]
    simp only [doubledEntry, ite_true, hT]
    rw [show (2 : Rw (m - t)) = ((2 : ℕ) : Rw (m - t)) from by norm_num,
      ← Nat.cast_mul, ZMod.natCast_mod]
  · simp [doubledEntry, hij]

/-- Closed form of a doubled square-target coefficient. -/
theorem doubledEntry_squareTarget {n m : ℕ}
    (P : FormalQuadraticForm n m) (pivot i j : Fin n) :
    doubledEntry (squareTarget P pivot) i j =
      (centerCoordinate P pivot i * centerCoordinate P pivot j +
        centerCoordinate P pivot i * centerCoordinate P pivot j) -
        P s(pivot, pivot) * doubledEntry P i j := by
  by_cases hij : i = j <;>
    simp [squareTarget, doubledEntry, formalProduct_apply, centerVector,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hij] <;> ring

/-- A packed center-segment result decodes to the center coordinate at the
active width. The diagonal path is already the full coefficient; the strict
upper-triangular path stores its halved representative. -/
theorem truncBV_centerResult {n w m : ℕ} (hm1 : 1 ≤ m) (hmw : m ≤ w)
    (P : FormalQuadraticForm n m) (i j : Fin n) :
    truncBV w m
      (if i = j then enc w (P s(i, j)) else enc w (P s(i, j)) >>> 1) =
      enc w (centerCoordinate P i j) := by
  by_cases hij : i = j
  · subst j
    simpa [centerCoordinate] using truncBV_enc_id hm1 hmw (P s(i, i))
  · have hji : j ≠ i := Ne.symm hij
    simpa [centerCoordinate, hij, hji] using
      truncBV_shr_one_enc hm1 hmw (P s(i, j))

/-- Arithmetic contract for the generic-square residual suffix.  It first
projects the divided coefficient to its residual width, halves it, multiplies
by the residual inverse at that same width, projects the product again, and
only then widens and scales by `2^s`. -/
theorem ramEvalSquareResidualProduct_spec {w m s e : ℕ}
    (hm1 : 1 ≤ m) (hmw : m ≤ w) (h2s : s + s ≤ m)
    (hphys : s + s + e = w - (m - (s + s)))
    (hr : 1 ≤ m - (s + s)) (x : Rw m)
    (root : Rw (m - (s + s))) (one z : BitVec w)
    (hone : truncBV w (m - (s + s)) one = enc w root)
    (hz : truncBV w m z = enc w x) :
    truncBV w m
      ((((((((z >>> (s + s)) <<< (s + s + e)) >>> (s + s + e)) >>> 1) *
          one) <<< (s + s + e)) >>> (s + s + e)) <<< s) =
      enc w (scaleLift (by omega : s ≤ m)
        (reprLift (by omega : m - (s + s) ≤ m - s)
          (root * half (exactDivPowTwo h2s x)))) := by
  have hrw : m - (s + s) ≤ w := by omega
  have hresWidth : w - (w - (m - (s + s))) = m - (s + s) := by omega
  have hquot : x.val / 2 ^ (s + s) < 2 ^ (m - (s + s)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (s + s))]
    calc
      x.val < 2 ^ m := ZMod.val_lt x
      _ = 2 ^ (m - (s + s)) * 2 ^ (s + s) := by
        rw [← pow_add]
        congr 1
        omega
      _ = 2 ^ (m - (s + s)) * 2 ^ (s + s) := rfl
  have hzmod : z.toNat % 2 ^ m = x.val := by
    have h := congrArg BitVec.toNat hz
    simpa [truncBV_toNat hm1 hmw, enc_toNat hmw] using h
  have hdivide : truncBV w (m - (s + s)) (z >>> (s + s)) =
      enc w (exactDivPowTwo h2s x) := by
    apply BitVec.eq_of_toNat_eq
    rw [truncBV_toNat hr hrw, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, enc_toNat hrw]
    rw [nat_div_pow_mod_residual z.toNat (s + s) m h2s, hzmod]
    unfold exactDivPowTwo
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hquot]
  let shifted : BitVec w :=
    (((z >>> (s + s)) <<< (s + s + e)) >>> (s + s + e)) >>> 1
  have hshifted : truncBV w (m - (s + s)) shifted =
      enc w (half (exactDivPowTwo h2s x)) := by
    dsimp [shifted]
    rw [show s + s + e = w - (m - (s + s)) from hphys,
      shl_shr_eq_truncBV (by omega : w - (m - (s + s)) ≤ w),
      hresWidth, hdivide]
    exact truncBV_shr_one_enc hr hrw _
  let product : BitVec w := shifted * one
  have hproduct : truncBV w (m - (s + s)) product =
      enc w (root * half (exactDivPowTwo h2s x)) := by
    dsimp [product]
    rw [truncBV_mul_congr hr hrw, hshifted, hone,
      truncBV_enc_mul hr hrw]
    congr 1
    ring
  have hscaleVal :
      (scaleLift (by omega : s + s ≤ m)
        (root * half (exactDivPowTwo h2s x))).val =
        (2 ^ (s + s) * (root * half (exactDivPowTwo h2s x)).val) % 2 ^ m := by
    rw [scaleLift_apply,
      show (2 ^ (s + s) : Rw m) = ((2 ^ (s + s) : ℕ) : Rw m) from by norm_num,
      ← Nat.cast_mul, ZMod.val_natCast]
  have hscaledSource : enc w (root * half (exactDivPowTwo h2s x)) =
      enc w (scaleLift (by omega : s + s ≤ m)
        (root * half (exactDivPowTwo h2s x))) >>> (s + s) := by
    have hlt : 2 ^ (s + s) * (root * half (exactDivPowTwo h2s x)).val < 2 ^ m := by
      calc
        2 ^ (s + s) * (root * half (exactDivPowTwo h2s x)).val <
            2 ^ (s + s) * 2 ^ (m - (s + s)) := Nat.mul_lt_mul_of_pos_left
              (ZMod.val_lt _) (by positivity)
        _ = 2 ^ m := by rw [← pow_add]; congr 1; omega
    apply BitVec.eq_of_toNat_eq
    rw [enc_toNat hrw, BitVec.toNat_ushiftRight, enc_toNat hmw,
      hscaleVal, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow,
      Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ (s + s))]
  have hscale := truncBV_shl_shr_enc_scale_repr hm1 hmw h2s rfl
      (scaleLift (by omega : s + s ≤ m)
        (root * half (exactDivPowTwo h2s x)))
  rw [exactDivPowTwo_scaleLift] at hscale
  change truncBV w m (((product <<< (s + s + e)) >>> (s + s + e)) <<< s) = _
  rw [show s + s + e = w - (m - (s + s)) from hphys,
    shl_shr_eq_truncBV (by omega : w - (m - (s + s)) ≤ w),
    hresWidth, hproduct, hscaledSource]
  exact hscale

/-- A physical-width multiplication followed by the checker shift pair is
exactly multiplication in the active ring. This isolates the arithmetic
bridge used by the diagonal checker from its RAM-state proof. -/
theorem shiftedValue_eq_iff {w e : ℕ} (he : e < w)
    (x z : BitVec w) (a c : Rw (w - e))
    (hx : truncBV w (w - e) x = enc w a)
    (hz : z = enc w c) :
    ((x <<< e) >>> e = z) ↔ a = c := by
  have hm1 : 1 ≤ w - e := by omega
  have hmw : w - e ≤ w := by omega
  rw [shl_shr_eq_truncBV (by omega : e ≤ w), hx, hz]
  constructor
  · intro h
    exact enc_eq_of_toNat_eq hmw _ _ h
  · intro h
    rw [h]

/-- A physical-width multiplication followed by the checker shift pair is
exactly multiplication in the active ring. This isolates the arithmetic
bridge used by the diagonal checker from its RAM-state proof. -/
theorem shiftedProduct_eq_iff {w e : ℕ} (he : e < w)
    (x y z : BitVec w) (a b c : Rw (w - e))
    (hx : truncBV w (w - e) x = enc w a)
    (hy : truncBV w (w - e) y = enc w b)
    (hz : z = enc w c) :
    (((x * y) <<< e) >>> e = z) ↔ a * b = c := by
  have hm1 : 1 ≤ w - e := by omega
  have hmw : w - e ≤ w := by omega
  have hmul : truncBV w (w - e) (x * y) = enc w (a * b) := by
    rw [truncBV_mul_congr hm1 hmw, hx, hy, truncBV_enc_mul hm1 hmw]
  exact shiftedValue_eq_iff he (x * y) z (a * b) c hmul hz

/-- A two-product sum in physical words projects to the corresponding sum in
the active ring. This is the cross-coefficient arithmetic used by the
off-diagonal checker arm. -/
theorem truncBV_crossSum_eq_enc {w m : ℕ} (hm1 : 1 ≤ m) (hmw : m ≤ w)
    (x₁ x₂ y₁ y₂ : BitVec w) (a₁ a₂ b₁ b₂ : Rw m)
    (hx₁ : truncBV w m x₁ = enc w a₁)
    (hx₂ : truncBV w m x₂ = enc w a₂)
    (hy₁ : truncBV w m y₁ = enc w b₁)
    (hy₂ : truncBV w m y₂ = enc w b₂) :
    truncBV w m (x₁ * x₂ + y₁ * y₂) =
      enc w (a₁ * a₂ + b₁ * b₂) := by
  have hmul₁ : truncBV w m (x₁ * x₂) = enc w (a₁ * a₂) := by
    rw [truncBV_mul_congr hm1 hmw, hx₁, hx₂, truncBV_enc_mul hm1 hmw]
  have hmul₂ : truncBV w m (y₁ * y₂) = enc w (b₁ * b₂) := by
    rw [truncBV_mul_congr hm1 hmw, hy₁, hy₂, truncBV_enc_mul hm1 hmw]
  calc
    truncBV w m (x₁ * x₂ + y₁ * y₂) =
        truncBV w m (truncBV w m (x₁ * x₂) + truncBV w m (y₁ * y₂)) :=
      truncBV_add_congr hm1 hmw (x₁ * x₂) (y₁ * y₂)
    _ = truncBV w m (enc w (a₁ * a₂) + enc w (b₁ * b₂)) := by
      rw [hmul₁, hmul₂]
    _ = enc w (a₁ * a₂ + b₁ * b₂) :=
      truncBV_enc_add hm1 hmw (a₁ * a₂) (b₁ * b₂)

end Dyadic.RankOne
