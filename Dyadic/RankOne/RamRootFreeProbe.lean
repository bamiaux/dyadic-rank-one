module

public import Dyadic.RankOne.RamRootFreePolarSweep

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

theorem valShift (Q : FormalQuadraticForm n w) (he : e < w) (p : CoefficientIndex n) :
    (coeffData Q p >>> e).toNat = (activeFormAt Q e he.le p).val := by
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,coeffData_toNat,
    activeFormAt,exactDivPowTwo,ZMod.val_natCast,Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,Nat.sub_add_cancel he.le]
  exact ZMod.val_lt _

theorem odd_bit (v : BitVec w) (hw : 1 ≤ w) :
    BitVec.ofNat w 1 &&& v = BitVec.ofNat w 0 ↔ ¬ v.toNat % 2 = 1 := by
  have one : (BitVec.ofNat w 1).toNat = 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
  have m : (BitVec.ofNat w 1 &&& v).toNat = v.toNat % 2 := by rw [BitVec.toNat_and,one,Nat.one_and_eq_mod_two]
  have zero : (BitVec.ofNat w 0).toNat = 0 := rfl
  constructor
  · intro h; rw [h,zero] at m; omega
  · intro h; apply BitVec.eq_of_toNat_eq; rw [m,zero]; omega

structure OddCode (p stop : ℕ) (d : Fin 8) : Prop where
  a : prog p = .constD 4 1
  b : prog (p+1) = .andD 4 4 d
  c : prog (p+2) = .constD 2 0
  f : prog (p+3) = .eqD 12 4 2
  g : prog (p+4) = .jumpIfC 12 stop
  ne : d ≠ 4

set_option maxRecDepth 4096 in
theorem oddSites : OddCode 66 109 5 ∧ OddCode 261 269 3 ∧ OddCode 434 447 0 := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,by decide⟩,⟨rfl,rfl,rfl,rfl,rfl,by decide⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩⟩

theorem probe {p stop : ℕ} {d : Fin 8} (h : Live Q e p x) (c : OddCode p stop d) :
    ∃ y, Path x y 5 ∧ Keep x y ∧
      (∀ r, r ≠ 2 → r ≠ 4 → y.data r = x.data r) ∧
      Live Q e (if (x.data d).toNat % 2 = 1 then p+5 else stop) y := by
  obtain ⟨a,b,c,f,g,ne⟩ := c
  have hw : 1 ≤ w := Nat.le_trans (Nat.succ_pos _) h.lt
  have q : let y := runStepsAt prog 5 x
           y.pc = (if (x.data d).toNat % 2 = 1 then p+5 else stop) ∧
           y.st = .running ∧ Keep x y ∧ ∀ r, r ≠ 2 → r ≠ 4 → y.data r = x.data r := by
    by_cases test : (x.data d).toNat % 2 = 1 <;>
      simp +decide [stepAt,runStepsAt,h.pc,h.st,a,b,c,f,g,ramNextPc,ne,test,odd_bit _ hw] <;>
      constructor
    all_goals first
      | intro r hr; simp [show r ≠ 12 by omega]
      | intro r hr hr'; simp [hr,hr']
  have t : Path x (runStepsAt prog 5 x) 5 := ⟨5,le_rfl,rfl⟩
  obtain ⟨p,s,k,d⟩ := q
  exact ⟨_,t,k,d,h.move t p s k⟩

end Dyadic.RamRootFree
