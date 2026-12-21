module

public import Dyadic.RankOne.RamRootFreeArithmetic
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}


structure OrderCode (p : ℕ) (u v : Fin 16) : Prop where
  a : prog p = .movC 7 u
  b : prog (p+1) = .movC 8 v
  c : prog (p+2) = .cmpLTC 12 7 8
  d : prog (p+3) = .jumpIfC 12 (p+6)
  e : prog (p+4) = .movC 7 v
  f : prog (p+5) = .movC 8 u
  hu : u.val < 7
  hv : v.val < 7

set_option maxRecDepth 4096 in
theorem orderSites :
    OrderCode 51 3 4 ∧
    OrderCode 73 5 5 ∧
    OrderCode 88 6 6 ∧
    OrderCode 119 5 3 ∧
    OrderCode 138 5 4 ∧
    OrderCode 157 6 3 ∧
    OrderCode 176 6 4 ∧
    OrderCode 214 3 4 ∧
    OrderCode 246 3 3 ∧
    OrderCode 280 5 3 ∧
    OrderCode 299 5 4 ∧
    OrderCode 319 3 4 ∧
    OrderCode 375 5 3 ∧
    OrderCode 394 5 3 ∧
    OrderCode 414 3 3 ∧
    OrderCode 462 5 6 ∧
    OrderCode 481 5 3 ∧
    OrderCode 501 6 3 ∧
    OrderCode 526 5 3 ∧
    OrderCode 545 5 3 ∧
    OrderCode 565 3 3 ∧
    OrderCode 593 5 6 ∧
    OrderCode 612 5 4 ∧
    OrderCode 632 6 4 ∧
    OrderCode 657 5 4 ∧
    OrderCode 676 5 4 ∧
    OrderCode 696 4 4 ∧
    OrderCode 720 5 3 ∧
    OrderCode 739 5 4 ∧
    OrderCode 759 3 4 := by
  repeat' first | exact Nat.lt_succ_self _ | constructor

theorem order_correct (x : RamState n w) (u v : Fin 16) (hc : OrderCode x.pc u v)
    (hs : x.st = .running) :
    let y := runStepsAt prog (if x.ctrl u < x.ctrl v then 4 else 6) x
    y.pc = x.pc + 6 ∧ y.st = .running ∧ y.data = x.data ∧ y.input = x.input ∧
    y.ctrl 7 = min (x.ctrl u) (x.ctrl v) ∧ y.ctrl 8 = max (x.ctrl u) (x.ctrl v) ∧
    ∀ r, r ≠ 7 → r ≠ 8 → r ≠ 12 → y.ctrl r = x.ctrl r := by
  obtain ⟨a,b,c,d,e,f,hu,hv⟩ := hc
  have u7 : u ≠ 7 := by omega
  have u8 : u ≠ 8 := by omega
  have u12 : u ≠ 12 := by omega
  have v7 : v ≠ 7 := by omega
  have v8 : v ≠ 8 := by omega
  have v12 : v ≠ 12 := by omega
  by_cases h : x.ctrl u < x.ctrl v
  · rw [min_eq_left h.le, max_eq_right h.le]
    simp +decide only [runStepsAt, stepAt, ramNextPc, hs, Nat.add_assoc, Nat.reduceAdd,
      Function.update_apply, ↓reduceIte, a,b,c,d,h,v7,true_and]
    intro r r7 r8 r12
    simp [r7,r8,r12]
  · have hl := le_of_not_gt h
    rw [min_eq_right hl, max_eq_left hl]
    simp +decide only [runStepsAt, stepAt, ramNextPc, hs, Nat.add_assoc, Nat.reduceAdd,
      Function.update_apply, ↓reduceIte, a,b,c,d,e,f,h,v7,v8,v12,u7,u8,u12,true_and]
    intro r r7 r8 r12
    simp [r7,r8,r12]

theorem packed_read (x : RamState n w) (Q : FormalQuadraticForm n w)
    (u v : Fin 16) (d : Fin 8) (i j : Fin n)
    (hc : OrderCode x.pc u v) (hd : ReadCode (x.pc + 6) d)
    (hs : x.st = .running) (hi : x.input = packedInput Q)
    (hn : x.ctrl 0 = n) (ho : x.ctrl 2 = 1)
    (ha : x.ctrl u = i.val) (hb : x.ctrl v = j.val) (he : x.ctrl 13 < w) :
    let y := runStepsAt prog ((if i.val < j.val then 4 else 6) + 9) x
    y.pc = x.pc + 15 ∧ y.st = .running ∧
    y.data = Function.update x.data d (coeffData Q s(i,j) >>> x.ctrl 13) ∧
    y.ctrl 9 = triAddr n i.val j.val ∧
    ∀ r, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 12 → y.ctrl r = x.ctrl r := by
  have h := order_correct x u v hc hs
  rw [ha,hb] at h
  dsimp only
  rw [runStepsAt_add]
  generalize runStepsAt prog (if i.val < j.val then 4 else 6) x = z at *
  obtain ⟨p,s,data,inp,lo,hi',frame⟩ := h
  have ze : z.ctrl 13 = x.ctrl 13 := frame 13 (by decide) (by decide) (by decide)
  have hc' : ReadCode z.pc d := by rw [p]; exact hd
  have pair : s(min i j,max i j) = s(i,j) := by
    rcases le_total i j with hij | hij
    · rw [min_eq_left hij, max_eq_right hij]
    · rw [min_eq_right hij, max_eq_left hij, Sym2.eq_swap]
  obtain ⟨p',s',data',addr,f,_⟩ := read_correct z Q (min i j) (max i j)
    (show min i j ≤ max i j from (min_le_left i j).trans (le_max_left i j)) d hc' s
    (inp.trans hi) ((frame 0 (by decide) (by decide) (by decide)).trans hn)
    ((frame 2 (by decide) (by decide) (by decide)).trans ho) lo hi' (by rw [ze]; exact he)
  rw [pair, ze] at data'
  exact ⟨p'.trans (congrArg (· + 9) p), s', data'.trans (by rw [show z.data = x.data from data]),
    addr, fun r h7 h8 h9 h12 => (f r h8 h9).trans (frame r h7 h8 h12)⟩

structure CenterCode (p : ℕ) (u v : Fin 16) : Prop where
  a : prog p = .mulD 0 0 1
  b : prog (p+1) = .cmpEQC 12 u v
  c : prog (p+2) = .jumpIfC 12 (p+4)
  d : prog (p+3) = .addD 0 0 0

set_option maxRecDepth 4096 in
theorem centerSites :
    CenterCode 315 3 4 ∧
    CenterCode 410 3 3 ∧
    CenterCode 497 6 3 ∧
    CenterCode 561 3 3 ∧
    CenterCode 628 6 4 ∧
    CenterCode 692 4 4 ∧
    CenterCode 755 3 4 := by
  repeat' constructor

theorem center_correct {m : ℕ} (hm : m ≤ w) (P : FormalQuadraticForm n m)
    (i k l : Fin n) (x : RamState n w) (u v : Fin 16)
    (hc : CenterCode x.pc u v) (hs : x.st = .running)
    (hk : x.ctrl u = k.val) (hl : x.ctrl v = l.val)
    (a : residue m (x.data 0) = centerVector P i k)
    (b : residue m (x.data 1) = centerVector P i l) :
    let y := runStepsAt prog (if k = l then 3 else 4) x
    y.pc = x.pc + 4 ∧ y.st = .running ∧ y.data 3 = x.data 3 ∧ y.data 7 = x.data 7 ∧
    residue m (y.data 0) =
      formalProduct (centerVector P i) (centerVector P i) s(k,l) := by
  obtain ⟨f,g,h,j⟩ := hc
  obtain ⟨add,mul,_⟩ := residue_ops hm
  by_cases eq : k = l <;>
    simp +decide only [runStepsAt, stepAt, ramNextPc, hs, Nat.add_assoc, Nat.reduceAdd,
      Function.update_apply, ↓reduceIte, f,g,h,j,hk,hl,Fin.val_inj,eq,true_and,
      add,mul,a,b,formalProduct_apply]
  ring

theorem shifted_value {e : ℕ} (he : e ≤ w) (Q : FormalQuadraticForm n w)
    (p : CoefficientIndex n) :
    residue (w-e) (coeffData Q p >>> e) = activeFormAt Q e he p := by
  rw [residue, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, coeffData_toNat]
  rfl

theorem target_shifted {m e : ℕ} (he : e ≤ m) (S : FormalQuadraticForm n m)
    (p : CoefficientIndex n) (v : BitVec w) (hv : v.toNat = (S p).val) :
    residue (m-e) (v >>> e) = activeFormAt S e he p := by
  rw [residue, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hv]
  rfl

theorem half_shifted {m : ℕ} (a : Rw m) (v : BitVec w) (hv : v.toNat = a.val) :
    residue m (v >>> 1) = half a := by
  rw [residue, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hv]
  rfl

set_option maxRecDepth 4096 in
private theorem orSite : prog 338 = .orD 7 0 := by decide

theorem target_or {m : ℕ} (S : FormalQuadraticForm n m) (p : CoefficientIndex n)
    (x : RamState n w) (hp : x.pc = 338) (hs : x.st = .running)
    (hv : (x.data 0).toNat = (S p).val) :
    (stepAt prog x).pc = 339 ∧ (stepAt prog x).st = .running ∧
    ((stepAt prog x).data 7).toNat = ((x.data 7).toNat ||| (S p).val) := by
  simp only [stepAt, hs, ↓reduceIte, hp, orSite, ramNextPc, Function.update_self,
    BitVec.toNat_or, hv, true_and]

end Dyadic.RamRootFree
