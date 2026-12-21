module

public import Dyadic.RankOne.RamProgram2
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-! ## Logical-width representation

A logical `k`-bit value (`1 ≤ k ≤ w`) is represented by a physical `w`-bit
word holding its canonical low `k` bits: the word's `toNat` is `< 2 ^ k`.
`truncBV w k x` projects a word to its low `k` bits by a safe shift pair
(shift amounts `w - k < w` when `k ≥ 1`; for `k = w` it is the identity).
Wraparound `w`-bit arithmetic followed by projection agrees with modular
arithmetic modulo `2 ^ k`, which is the bridge between the machine's total
`addD`/`subD`/`mulD` instructions and `ZMod (2 ^ k)` scalar arithmetic. -/

/-- Projection to the low `k` bits by a shift pair. -/
def truncBV (w k : ℕ) (x : BitVec w) : BitVec w :=
  (x <<< (w - k)) >>> (w - k)

/-- A nat division/modulo identity for the shift-pair projection. -/
theorem div_pow_mul_pow_mod (a s k : ℕ) :
    ((a * 2 ^ s) % 2 ^ (s + k)) / 2 ^ s = a % 2 ^ k := by
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hdecomp : a * 2 ^ s = (a % 2 ^ k) * 2 ^ s + (a / 2 ^ k) * 2 ^ (s + k) := by
    have h := Nat.mod_add_div a (2 ^ k)
    rw [pow_add]
    have h2 : a * 2 ^ s = ((a % 2 ^ k) + 2 ^ k * (a / 2 ^ k)) * 2 ^ s := by
      conv_lhs => rw [← h]
    rw [h2]
    ring
  rw [hdecomp, Nat.add_mul_mod_self_right]
  have hlt : (a % 2 ^ k) * 2 ^ s < 2 ^ (s + k) := by
    have hlt0 := Nat.mul_lt_mul_of_lt_of_le (Nat.mod_lt a (Nat.two_pow_pos k))
      (le_refl (2 ^ s)) (Nat.two_pow_pos s)
    rw [pow_add, Nat.mul_comm (2 ^ s) (2 ^ k)]
    exact hlt0
  rw [Nat.mod_eq_of_lt hlt]
  exact Nat.mul_div_cancel _ hpos

theorem truncBV_toNat {w k : ℕ} (_hk : 1 ≤ k) (hkw : k ≤ w) (x : BitVec w) :
    (truncBV w k x).toNat = x.toNat % 2 ^ k := by
  have hs : w - k + k = w := by omega
  unfold truncBV
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h1 := div_pow_mul_pow_mod x.toNat (w - k) k
  rw [hs] at h1
  exact h1

/-- Encoding of a logical `k`-bit scalar as a physical `w`-bit word. -/
def enc (w : ℕ) {k : ℕ} (x : ZMod (2 ^ k)) : BitVec w :=
  BitVec.ofNat w x.val

theorem enc_toNat {w k : ℕ} (hkw : k ≤ w) (x : ZMod (2 ^ k)) :
    (enc w x).toNat = x.val := by
  unfold enc
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  exact lt_of_lt_of_le (ZMod.val_lt x) (pow_le_pow_right₀ (by norm_num) hkw)

theorem enc_eq_of_toNat_eq {w k : ℕ} (hkw : k ≤ w) (x y : ZMod (2 ^ k))
    (h : enc w x = enc w y) : x = y := by
  have hv : x.val = y.val := by
    have h2 := congrArg BitVec.toNat h
    rwa [enc_toNat hkw, enc_toNat hkw] at h2
  exact ZMod.val_injective _ hv

theorem truncBV_enc_add {w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w)
    (x y : ZMod (2 ^ k)) :
    truncBV w k (enc w x + enc w y) = enc w (x + y) := by
  apply BitVec.eq_of_toNat_eq
  rw [truncBV_toNat hk hkw, BitVec.toNat_add, enc_toNat hkw, enc_toNat hkw,
    enc_toNat hkw, ZMod.val_add]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hkw)

theorem truncBV_enc_mul {w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w)
    (x y : ZMod (2 ^ k)) :
    truncBV w k (enc w x * enc w y) = enc w (x * y) := by
  apply BitVec.eq_of_toNat_eq
  rw [truncBV_toNat hk hkw, BitVec.toNat_mul, enc_toNat hkw, enc_toNat hkw,
    enc_toNat hkw, ZMod.val_mul]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hkw)

theorem truncBV_enc_sub {w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w)
    (x y : ZMod (2 ^ k)) :
    truncBV w k (enc w x - enc w y) = enc w (x - y) := by
  apply BitVec.eq_of_toNat_eq
  have hval : (x - y).val = (x.val + 2 ^ k - y.val) % 2 ^ k := by
    have hx : ((x.val : ℕ) : ZMod (2 ^ k)) = x := ZMod.natCast_zmod_val x
    have hy : ((y.val : ℕ) : ZMod (2 ^ k)) = y := ZMod.natCast_zmod_val y
    have hle : y.val ≤ x.val + 2 ^ k := by
      have hy2 := ZMod.val_lt y
      omega
    have hcast : (((x.val + 2 ^ k - y.val : ℕ)) : ZMod (2 ^ k)) = x - y := by
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : ((2 : ZMod (2 ^ k)) ^ k) = 0 := by
        rw [show ((2 : ZMod (2 ^ k)) ^ k) = ((2 ^ k : ℕ) : ZMod (2 ^ k)) by
          rw [Nat.cast_pow, Nat.cast_ofNat], ZMod.natCast_self]
      rw [hpow, ← hx, ← hy]
      simp
    have h2 := congrArg ZMod.val hcast
    rw [ZMod.val_natCast] at h2
    exact h2.symm
  rw [truncBV_toNat hk hkw, BitVec.toNat_sub, enc_toNat hkw, enc_toNat hkw,
    enc_toNat hkw, hval]
  have hsub_eq : (2 ^ w - y.val + x.val) % 2 ^ w % 2 ^ k =
      (2 ^ w - y.val + x.val) % 2 ^ k :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hkw)
  rw [hsub_eq]
  have hdecomp : 2 ^ w - y.val + x.val =
      (x.val + 2 ^ k - y.val) + (2 ^ (w - k) - 1) * 2 ^ k := by
    have hpow : 2 ^ w = 2 ^ k * 2 ^ (w - k) := by
      rw [← pow_add]
      congr 1
      omega
    have hy2 := ZMod.val_lt y
    have hx2 := ZMod.val_lt x
    have hle2 : y.val ≤ 2 ^ w :=
      le_trans hy2.le (pow_le_pow_right₀ (by norm_num) hkw)
    have hpowle : 2 ^ k ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hkw
    calc 2 ^ w - y.val + x.val = (x.val + 2 ^ k - y.val) + (2 ^ w - 2 ^ k) := by
          omega
      _ = (x.val + 2 ^ k - y.val) + (2 ^ (w - k) - 1) * 2 ^ k := by
          congr 1
          rw [hpow, Nat.mul_comm (2 ^ k) (2 ^ (w - k)),
            Nat.mul_comm (2 ^ (w - k) - 1) (2 ^ k), Nat.mul_sub_left_distrib,
            Nat.mul_one, Nat.mul_comm (2 ^ (w - k)) (2 ^ k)]
  rw [hdecomp, Nat.add_mul_mod_self_right]

theorem enc_one {w k : ℕ} (hk : 1 ≤ k) :
    enc w (1 : ZMod (2 ^ k)) = BitVec.ofNat w 1 := by
  have h2k : (1 : ℕ) < 2 ^ k :=
    lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hk)
  unfold enc
  congr 1
  rw [ZMod.val_one_eq_one_mod]
  exact Nat.mod_eq_of_lt h2k

theorem enc_and_one {w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w) (x : ZMod (2 ^ k)) :
    (enc w x &&& BitVec.ofNat w 1) = enc w ((x.val % 2 : ℕ) : ZMod (2 ^ k)) := by
  have h2w : (1 : ℕ) < 2 ^ w :=
    lt_of_lt_of_le (by norm_num)
      (pow_le_pow_right₀ (by norm_num) (le_trans hk hkw))
  have h2k : (2 : ℕ) ≤ 2 ^ k := by
    rw [← pow_one (2 : ℕ)]
    exact pow_le_pow_right₀ (by norm_num) hk
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, enc_toNat hkw, BitVec.toNat_ofNat]
  have h1 : (1 : ℕ) % 2 ^ w = 1 := Nat.mod_eq_of_lt h2w
  rw [h1, enc_toNat hkw, ZMod.val_natCast, Nat.and_one_is_mod]
  exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) h2k)).symm

theorem truncBV_two_sub_enc {w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w)
    (y : ZMod (2 ^ k)) :
    truncBV w k (BitVec.ofNat w 2 - enc w y) = enc w ((2 : ZMod (2 ^ k)) - y) := by
  have hcong : truncBV w k (BitVec.ofNat w 2 - enc w y) =
      truncBV w k (enc w (2 : ZMod (2 ^ k)) - enc w y) := by
    apply BitVec.eq_of_toNat_eq
    rw [truncBV_toNat hk hkw, truncBV_toNat hk hkw, BitVec.toNat_sub,
      BitVec.toNat_sub, BitVec.toNat_ofNat, enc_toNat hkw, enc_toNat hkw]
    have hval2 : (2 : ZMod (2 ^ k)).val = 2 % 2 ^ k := by
      show (((2 : ℕ) : ZMod (2 ^ k))).val = 2 % 2 ^ k
      exact ZMod.val_natCast _ _
    rw [hval2]
    have e1 : (2 ^ w - y.val + 2 % 2 ^ w) % 2 ^ w % 2 ^ k =
        (2 ^ w - y.val + 2 % 2 ^ w) % 2 ^ k :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hkw)
    have e2 : (2 ^ w - y.val + 2 % 2 ^ k) % 2 ^ w % 2 ^ k =
        (2 ^ w - y.val + 2 % 2 ^ k) % 2 ^ k :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hkw)
    rw [e1, e2]
    have ha : (2 % 2 ^ w) % 2 ^ k = (2 % 2 ^ k) % 2 ^ k := by
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hkw), Nat.mod_mod]
    simp only [show 2 ^ w - y.val + 2 % 2 ^ w = 2 % 2 ^ w + (2 ^ w - y.val) by omega,
      show 2 ^ w - y.val + 2 % 2 ^ k = 2 % 2 ^ k + (2 ^ w - y.val) by omega,
      Nat.add_mod, ha, Nat.mod_mod]
  rw [hcong]
  exact truncBV_enc_sub hk hkw (2 : ZMod (2 ^ k)) y
end Dyadic.RankOne
