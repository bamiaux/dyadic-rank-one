module

public import Dyadic.RankOne.RamRootFreeCells
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

set_option maxRecDepth 4096 in
private theorem block195 :
    prog 195 = .mulD 7 0 3 ∧
    prog 196 = .mulD 3 2 3 ∧
    prog 197 = .mulD 2 2 1 ∧
    prog 198 = .mulD 1 1 0 ∧
    prog 199 = .cmpEQC 12 3 4 ∧
    prog 200 = .jumpIfC 12 204 ∧
    prog 201 = .addD 7 7 2 ∧
    prog 202 = .addD 3 3 3 ∧
    prog 203 = .addD 1 1 1 ∧
    prog 204 = .mulD 7 7 5 ∧
    prog 205 = .mulD 3 3 4 ∧
    prog 206 = .mulD 1 1 6 ∧
    prog 207 = .subD 7 7 3 ∧
    prog 208 = .subD 7 7 1 ∧
    prog 209 = .mulD 0 4 6 ∧
    prog 210 = .addD 0 0 0 ∧
    prog 211 = .addD 0 0 0 ∧
    prog 212 = .mulD 1 5 5 ∧
    prog 213 = .subD 0 1 0 := by decide

def polarWord (x : RamState n w) : BitVec w :=
  let v := x.data
  let diag := x.ctrl 3 = x.ctrl 4
  let prod := fun (a b : Fin 8) =>
    if diag then v a * v (b+1) else v a * v (b+1) + v b * v (a+1)
  prod 0 2 * v 5 - prod 2 2 * v 4 - prod 0 0 * v 6

theorem polar_correct (x : RamState n w) (hp : x.pc = 195) (hs : x.st = .running) :
    let y := runStepsAt prog (if x.ctrl 3 = x.ctrl 4 then 16 else 19) x
    y.pc = 214 ∧ y.st = .running ∧ y.data 7 = polarWord x ∧
    y.data 0 = x.data 5 * x.data 5 - ((x.data 4 * x.data 6 + x.data 4 * x.data 6) +
      (x.data 4 * x.data 6 + x.data 4 * x.data 6)) ∧
    y.data 4 = x.data 4 ∧ y.data 5 = x.data 5 ∧ y.data 6 = x.data 6 ∧
    ∀ r, r ≠ 12 → y.ctrl r = x.ctrl r := by
  obtain ⟨f195, f196, f197, f198, f199, f200, f201, f202, f203, f204, f205, f206, f207, f208, f209, f210, f211, f212, f213⟩ := block195
  by_cases h : x.ctrl 3 = x.ctrl 4 <;>
    simp +decide only [runStepsAt, stepAt, ramNextPc, hp, hs, Nat.reduceAdd,
    Function.update_apply, ↓reduceIte, f195, f196, f197, f198, f199, f200, f201, f202, f203, f204, f205, f206, f207, f208, f209, f210, f211, f212, f213, h, polarWord, true_and]
  all_goals
    refine ⟨?_, fun r hr => by simp [hr]⟩
    · rw [show (2:Fin 8)+1 = 3 by decide, show (0:Fin 8)+1 = 1 by decide]
      rw [BitVec.mul_comm (x.data 1) (x.data 0)]


def residue (m : ℕ) (u : BitVec w) : ZMod (2^m) := u.toNat

theorem residue_ops {m : ℕ} (hm : m ≤ w) :
    (∀ a b : BitVec w, residue m (a + b) = residue m a + residue m b) ∧
    (∀ a b : BitVec w, residue m (a * b) = residue m a * residue m b) ∧
    (∀ a b : BitVec w, residue m (a - b) = residue m a - residue m b) := by
  have hz : ((2^w : ℕ) : ZMod (2^m)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 2 hm)
  have reduce (a : ℕ) : ((a % 2^w : ℕ) : ZMod (2^m)) = a := by
    conv => rhs; rw [← Nat.mod_add_div a (2^w)]
    rw [Nat.cast_add, Nat.cast_mul, hz, zero_mul, add_zero]
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · simp only [residue, BitVec.toNat_add, reduce, Nat.cast_add]
  · simp only [residue, BitVec.toNat_mul, reduce, Nat.cast_mul]
  · simp only [residue, BitVec.toNat_sub, reduce, Nat.cast_add,
      Nat.cast_sub b.isLt.le, hz]
    ring

theorem polar_residue {m : ℕ} (hm : m ≤ w) (P : FormalQuadraticForm n m)
    (i j k l : Fin n) (x : RamState n w)
    (hp : x.pc = 195) (hs : x.st = .running)
    (hk : x.ctrl 3 = k.val) (hl : x.ctrl 4 = l.val)
    (d0 : residue m (x.data 0) = doubledEntry P i k)
    (d1 : residue m (x.data 1) = doubledEntry P i l)
    (d2 : residue m (x.data 2) = doubledEntry P j k)
    (d3 : residue m (x.data 3) = doubledEntry P j l)
    (a : residue m (x.data 4) = P s(i,i))
    (b : residue m (x.data 5) = P s(i,j))
    (c : residue m (x.data 6) = P s(j,j)) :
    let y := runStepsAt prog (if k = l then 16 else 19) x
    residue m (y.data 7) = RootFree.polarRhs P i j s(k,l) ∧
    residue m (y.data 0) = P s(i,j)^2 - 4 * P s(i,i) * P s(j,j) := by
  obtain ⟨add,mul,sub⟩ := residue_ops hm
  obtain ⟨_,_,rhs,det,_⟩ := polar_correct x hp hs
  simp only [hk, hl, Fin.val_inj] at rhs det
  dsimp only
  rw [rhs,det]
  simp only [polarWord, hk, hl, Fin.val_inj, show (2:Fin 8)+1 = 3 by decide,
    show (0:Fin 8)+1 = 1 by decide, RootFree.polarRhs, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, formalProduct_apply]
  by_cases h : k = l
  · subst l
    simp only [↓reduceIte, add,mul,sub,d0,d1,d2,d3,a,b,c]
    constructor <;> ring
  · simp only [h, ↓reduceIte, add,mul,sub,d0,d1,d2,d3,a,b,c]
    constructor <;> ring
set_option maxRecDepth 4096 in
private theorem block779 :
    prog 779 = .mulD 0 0 7 ∧
    prog 780 = .mulD 5 5 6 ∧
    prog 781 = .cmpEQC 12 3 4 ∧
    prog 782 = .jumpIfC 12 784 ∧
    prog 783 = .addD 5 5 5 ∧
    prog 784 = .subD 0 0 5 := by decide

theorem square_residue {r : ℕ} (hr : r ≤ w) (T : FormalQuadraticForm n r)
    (j k l : Fin n) (x : RamState n w)
    (hp : x.pc = 779) (hs : x.st = .running)
    (hk : x.ctrl 3 = k.val) (hl : x.ctrl 4 = l.val)
    (d0 : residue r (x.data 0) = T s(k,l))
    (d5 : residue r (x.data 5) = RootFree.squareRow T j k)
    (d6 : residue r (x.data 6) = RootFree.squareRow T j l)
    (d7 : residue r (x.data 7) = T s(j,j)) :
    let y := runStepsAt prog (if k = l then 5 else 6) x
    y.pc = 785 ∧ y.st = .running ∧ y.data 7 = x.data 7 ∧
    residue r (y.data 0) = T s(j,j) * T s(k,l) -
      formalProduct (RootFree.squareRow T j) (RootFree.squareRow T j) s(k,l) := by
  obtain ⟨add,mul,sub⟩ := residue_ops hr
  obtain ⟨f779, f780, f781, f782, f783, f784⟩ := block779
  by_cases h : k = l <;>
    simp +decide only [runStepsAt, stepAt, ramNextPc, hp, hs, Nat.reduceAdd,
    Function.update_apply, ↓reduceIte, f779, f780, f781, f782, f783, f784, hk, hl, Fin.val_inj, h, true_and, d0,d5,d6,d7, add,mul,sub,formalProduct_apply]
  · subst l; ring
  · ring

theorem low_bits (v : BitVec w) {e : ℕ} (he : e ≤ w) :
    ((v <<< e) >>> e).toNat = v.toNat % 2^(w-e) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, show 2^w = 2^(w-e) * 2^e by rw [← pow_add, Nat.sub_add_cancel he],
    Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

theorem low_zero (v : BitVec w) {e : ℕ} (he : e ≤ w) :
    ((v <<< e) >>> e) = BitVec.ofNat w 0 ↔ residue (w-e) v = 0 := by
  rw [residue, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, ← low_bits v he]
  exact ⟨fun h => by rw [h]; simp, fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩
set_option maxRecDepth 4096 in
private theorem block231 :
    prog 231 = .shlD 0 0 13 ∧
    prog 232 = .shrD 0 0 13 ∧
    prog 233 = .constD 1 0 ∧
    prog 234 = .eqD 12 0 1 ∧
    prog 235 = .cmpLTC 12 12 2 ∧
    prog 236 = .jumpIfC 12 42 := by decide

theorem compare231 (x : RamState n w) (hp : x.pc = 231) (hs : x.st = .running)
    (ho : x.ctrl 2 = 1) (he : x.ctrl 13 < w) :
    let y := runStepsAt prog 6 x
    y.st = .running ∧ y.pc =
      if residue (w - x.ctrl 13) (x.data 0) = 0 then 237 else 42 := by
  simp only [← low_zero _ he.le]
  obtain ⟨f231, f232, f233, f234, f235, f236⟩ := block231
  by_cases h : ((x.data 0 <<< x.ctrl 13) >>> x.ctrl 13) = BitVec.ofNat w 0 <;>
    simp +decide only [runStepsAt, stepAt, ramNextPc, hp, hs, Nat.reduceAdd,
    Function.update_apply, ↓reduceIte, f231, f232, f233, f234, f235, f236, he, ho, h, true_and]
set_option maxRecDepth 4096 in
private theorem block785 :
    prog 785 = .shlD 0 0 11 ∧
    prog 786 = .shrD 0 0 11 ∧
    prog 787 = .constD 4 0 ∧
    prog 788 = .eqD 12 0 4 ∧
    prog 789 = .cmpLTC 12 12 2 ∧
    prog 790 = .jumpIfC 12 42 := by decide

theorem compare785 (x : RamState n w) (hp : x.pc = 785) (hs : x.st = .running)
    (ho : x.ctrl 2 = 1) (he : x.ctrl 11 < w) :
    let y := runStepsAt prog 6 x
    y.st = .running ∧ y.pc =
      if residue (w - x.ctrl 11) (x.data 0) = 0 then 791 else 42 := by
  simp only [← low_zero _ he.le]
  obtain ⟨f785, f786, f787, f788, f789, f790⟩ := block785
  by_cases h : ((x.data 0 <<< x.ctrl 11) >>> x.ctrl 11) = BitVec.ofNat w 0 <;>
    simp +decide only [runStepsAt, stepAt, ramNextPc, hp, hs, Nat.reduceAdd,
    Function.update_apply, ↓reduceIte, f785, f786, f787, f788, f789, f790, he, ho, h, true_and]

structure TargetCode (p : ℕ) : Prop where
  mul : prog p = .mulD 1 1 3
  sub : prog (p+1) = .subD 0 0 1
  left : prog (p+2) = .shlD 0 0 13
  right : prog (p+3) = .shrD 0 0 13

set_option maxRecDepth 4096 in
theorem targetSites : TargetCode 334 ∧
    TargetCode 429 ∧
    TargetCode 516 ∧
    TargetCode 580 ∧
    TargetCode 647 ∧
    TargetCode 711 ∧
    TargetCode 774 := by
  repeat' constructor

theorem target_correct (x : RamState n w) (hc : TargetCode x.pc)
    (hs : x.st = .running) (he : x.ctrl 13 < w)
    (P : FormalQuadraticForm n (w-x.ctrl 13)) (i k l : Fin n)
    (h0 : residue (w-x.ctrl 13) (x.data 0) =
      formalProduct (centerVector P i) (centerVector P i) s(k,l))
    (h1 : residue (w-x.ctrl 13) (x.data 1) = P s(k,l))
    (h3 : residue (w-x.ctrl 13) (x.data 3) = P s(i,i)) :
    let y := runStepsAt prog 4 x
    y.pc = x.pc + 4 ∧ y.st = .running ∧ y.ctrl = x.ctrl ∧
    y.data 3 = x.data 3 ∧ y.data 5 = x.data 5 ∧ y.data 6 = x.data 6 ∧
    y.data 7 = x.data 7 ∧ (y.data 0).toNat = (squareTarget P i s(k,l)).val := by
  obtain ⟨a,b,c,d⟩ := hc
  simp +decide only [runStepsAt, stepAt, ramNextPc, hs, Nat.reduceAdd, Nat.add_assoc,
    Function.update_apply, ↓reduceIte, a,b,c,d,he,true_and,low_bits _ he.le]
  obtain ⟨_,mul,sub⟩ := residue_ops (Nat.sub_le w (x.ctrl 13))
  have h : residue (w-x.ctrl 13) (x.data 0 - x.data 1 * x.data 3) =
      squareTarget P i s(k,l) := by
    rw [sub,mul,h0,h1,h3,_root_.mul_comm (P s(k,l)) (P s(i,i))]
    rfl
  simpa only [residue, ZMod.val_natCast] using congrArg ZMod.val h

set_option maxRecDepth 4096 in
private theorem block229 :
    prog 229 = .mulD 0 0 1 ∧
    prog 230 = .subD 0 0 7 := by decide

theorem polar_finish (x : RamState n w) (hp : x.pc = 229) (hs : x.st = .running)
    (ho : x.ctrl 2 = 1) (he : x.ctrl 13 < w) :
    let y := runStepsAt prog 8 x
    y.st = .running ∧ y.pc =
      if residue (w-x.ctrl 13) (x.data 0) * residue (w-x.ctrl 13) (x.data 1) =
        residue (w-x.ctrl 13) (x.data 7) then 237 else 42 := by
  obtain ⟨_,mul,sub⟩ := residue_ops (Nat.sub_le w (x.ctrl 13))
  let z := runStepsAt prog 2 x
  have hz : z.pc = 231 ∧ z.st = .running ∧ z.ctrl = x.ctrl ∧
      z.data 0 = x.data 0 * x.data 1 - x.data 7 := by
    obtain ⟨a,b⟩ := block229
    simp +decide only [z, runStepsAt, stepAt, ramNextPc, hs, hp, Nat.reduceAdd,
      Function.update_apply, ↓reduceIte, a,b,true_and]
  obtain ⟨p,s,c,d⟩ := hz
  have h := compare231 z p s (by rw [c]; exact ho) (by rw [c]; exact he)
  have equiv : residue (w-z.ctrl 13) (z.data 0) = 0 ↔
      residue (w-x.ctrl 13) (x.data 0) * residue (w-x.ctrl 13) (x.data 1) =
        residue (w-x.ctrl 13) (x.data 7) := by
    rw [d]
    have eq : w - z.ctrl 13 = w - x.ctrl 13 := by rw [c]
    exact (show ∀ m, m = w - x.ctrl 13 → (residue m (x.data 0 * x.data 1 - x.data 7) = 0 ↔ residue (w-x.ctrl 13) (x.data 0) * residue (w-x.ctrl 13) (x.data 1) = residue (w-x.ctrl 13) (x.data 7)) from by
      intro m hm; subst m; rw [sub,mul,sub_eq_zero]) _ eq
  simp only [equiv] at h
  exact h

end Dyadic.RamRootFree
