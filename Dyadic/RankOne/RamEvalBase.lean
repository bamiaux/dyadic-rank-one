module

public import Dyadic.RankOne.RamCenterTrace
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-! ## Truncation helpers for candidate evaluation

RAM arithmetic is performed in `BitVec w`; logical values live in
`ZMod (2 ^ (w - e))` embedded by `enc`. The projection `truncBV w k` is a
ring homomorphism for the operations below, which is how the segment proofs
track values modulo `2 ^ k`. -/

theorem cast_two_pow_eq_zero {k w : ℕ} (hkw : k ≤ w) :
    ((2 ^ w : ℕ) : ZMod (2 ^ k)) = 0 := by
  rw [show (2 ^ w : ℕ) = 2 ^ k * 2 ^ (w - k) by
    rw [← pow_add]; congr 1; omega, Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem cast_mod_two_pow {k w : ℕ} (hkw : k ≤ w) (a : ℕ) :
    ((a % 2 ^ w : ℕ) : ZMod (2 ^ k)) = (a : ZMod (2 ^ k)) := by
  have h := congrArg (Nat.cast (R := ZMod (2 ^ k))) (Nat.div_add_mod a (2 ^ w))
  simp only [Nat.cast_add, Nat.cast_mul, cast_two_pow_eq_zero hkw, zero_mul,
    zero_add] at h
  exact h

theorem truncBV_eq_of_cast_eq {w k : ℕ} {x y : BitVec w}
    (h : ((x.toNat : ℕ) : ZMod (2 ^ k)) = ((y.toNat : ℕ) : ZMod (2 ^ k))) :
    x.toNat % 2 ^ k = y.toNat % 2 ^ k := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast] at hv

theorem truncBV_mul_congr {w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w) (x y : BitVec w) :
    truncBV w k (x * y) = truncBV w k (truncBV w k x * truncBV w k y) := by
  apply BitVec.eq_of_toNat_eq
  rw [truncBV_toNat hk hkw, truncBV_toNat hk hkw]
  apply truncBV_eq_of_cast_eq
  rw [BitVec.toNat_mul, BitVec.toNat_mul, truncBV_toNat hk hkw x,
    truncBV_toNat hk hkw y, cast_mod_two_pow hkw, cast_mod_two_pow hkw,
    Nat.cast_mul, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod]

theorem truncBV_add_congr {w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w) (x y : BitVec w) :
    truncBV w k (x + y) = truncBV w k (truncBV w k x + truncBV w k y) := by
  apply BitVec.eq_of_toNat_eq
  rw [truncBV_toNat hk hkw, truncBV_toNat hk hkw]
  apply truncBV_eq_of_cast_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, truncBV_toNat hk hkw x,
    truncBV_toNat hk hkw y, cast_mod_two_pow hkw, cast_mod_two_pow hkw,
    Nat.cast_add, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod]

theorem truncBV_sub_congr {w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w) (x y : BitVec w) :
    truncBV w k (x - y) = truncBV w k (truncBV w k x - truncBV w k y) := by
  apply BitVec.eq_of_toNat_eq
  rw [truncBV_toNat hk hkw, truncBV_toNat hk hkw]
  apply truncBV_eq_of_cast_eq
  have hx : x.toNat < 2 ^ w := x.isLt
  have hy : y.toNat < 2 ^ w := y.isLt
  have h1 : ((x - y).toNat : ZMod (2 ^ k)) =
      (x.toNat : ZMod (2 ^ k)) - (y.toNat : ZMod (2 ^ k)) := by
    rw [BitVec.toNat_sub, cast_mod_two_pow hkw, Nat.cast_add,
      Nat.cast_sub (by omega), cast_two_pow_eq_zero hkw, zero_sub]
    ring
  have h2 : ((truncBV w k x - truncBV w k y).toNat : ZMod (2 ^ k)) =
      (x.toNat : ZMod (2 ^ k)) - (y.toNat : ZMod (2 ^ k)) := by
    rw [BitVec.toNat_sub, truncBV_toNat hk hkw x, truncBV_toNat hk hkw y,
      cast_mod_two_pow hkw, Nat.cast_add,
      Nat.cast_sub (le_trans (Nat.mod_le _ _) hy.le), cast_two_pow_eq_zero hkw,
      ZMod.natCast_mod, ZMod.natCast_mod, zero_sub]
    ring
  rw [h1, h2]

theorem truncBV_enc_id {w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w) (x : ZMod (2 ^ k)) :
    truncBV w k (enc w x) = enc w x := by
  apply BitVec.eq_of_toNat_eq
  rw [truncBV_toNat hk hkw, enc_toNat hkw]
  exact Nat.mod_eq_of_lt (ZMod.val_lt x)
theorem truncBV_shr_one_enc {w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w)
    (x : ZMod (2 ^ k)) :
    truncBV w k (enc w x >>> 1) = enc w (half x) := by
  apply BitVec.eq_of_toNat_eq
  rw [truncBV_toNat hk hkw, BitVec.toNat_ushiftRight, enc_toNat hkw, enc_toNat hkw]
  unfold half
  rw [ZMod.val_natCast, Nat.shiftRight_eq_div_pow, pow_one,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt x))]

theorem shl_shr_eq_truncBV {w e : ℕ} (he : e ≤ w) (x : BitVec w) :
    (x <<< e) >>> e = truncBV w (w - e) x := by
  unfold truncBV
  rw [show w - (w - e) = e by omega]

end Dyadic.RankOne
