module

public import Dyadic.RankOne.RamRootFreeCrossScan

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}
set_option maxRecDepth 4096 in
private theorem block71 :
    prog 71 = .movC 5 3 ∧
    prog 72 = .movC 6 4 := by decide
set_option maxRecDepth 4096 in
private theorem block103 :
    prog 103 = .andD 0 4 6 ∧
    prog 104 = .constD 1 1 ∧
    prog 105 = .andD 0 0 1 ∧
    prog 106 = .eqD 12 0 1 ∧
    prog 107 = .jumpIfC 12 42 ∧
    prog 108 = .jump 113 := by decide

theorem bothOdd (a b : BitVec w) (hw : 1 ≤ w) :
    (a &&& b &&& BitVec.ofNat w 1) = BitVec.ofNat w 1 ↔
      a.toNat % 2 = 1 ∧ b.toNat % 2 = 1 := by
  have one : (BitVec.ofNat w 1).toNat = 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
  rw [← Nat.and_mod_two_eq_one]
  have v : (a &&& b &&& BitVec.ofNat w 1).toNat = (a.toNat &&& b.toNat) % 2 := by
    rw [BitVec.toNat_and,one,Nat.and_one_is_mod,BitVec.toNat_and]
  exact ⟨fun h => by rw [← v,h,one],fun h => BitVec.eq_of_toNat_eq (by rw [v,h,one])⟩

theorem found_finish {he : e < w} (found : Found Q e x) :
    ∃ y, Path x y (41+n*7+triangular n*122) ∧
      Answer (IsFormalRankOne (activeFormAt Q e he.le)) y := by
  obtain ⟨h,i,j,ne,hi,hj,unit,bval⟩ := found
  let P := activeFormAt Q e he.le
  let u := runStepsAt prog 2 x
  have q : u.pc = 73 ∧ u.st = .running ∧ u.ctrl 5 = i.val ∧ u.ctrl 6 = j.val ∧
      u.ctrl 0 = n ∧ u.ctrl 2 = 1 ∧ u.ctrl 13 = e ∧ u.data = x.data := by
    obtain ⟨a,b⟩ := block71
    simp +decide [u,runStepsAt,stepAt,h.pc,h.st,a,b,ramNextPc,hi,hj,h.dim,h.one,h.shift]
  have tu : Path x u 2 := ⟨2,le_rfl,rfl⟩
  generalize u = z at q tu
  obtain ⟨p,s,ri,rj,dim,one,shift,data⟩ := q
  have l : Live Q e 73 z := ⟨p,s,tu.input.trans h.mem,dim,one,shift,he⟩
  obtain ⟨v,t,l1,f,d⟩ := loadWord l 5 5 4 i i orderSites.2.1 readSites.2.1 ri ri
  have rj' := (f 6 (by decide)).trans rj
  obtain ⟨m,r,l2,g,d'⟩ := loadWord l1 6 6 6 j j orderSites.2.2.1 readSites.2.2.1 rj' rj'
  have a : m.data 4 = coeffData Q s(i,i) >>> e := by simp +decide [d',d]
  have c : m.data 6 = coeffData Q s(j,j) >>> e := by simp [d']
  have b : m.data 5 = x.data 5 := by simp +decide [d',d,data]
  let bad := (P s(i,i)).val % 2 = 1 ∧ (P s(j,j)).val % 2 = 1
  have mask : (m.data 4 &&& m.data 6 &&& BitVec.ofNat w 1) = BitVec.ofNat w 1 ↔ bad := by
    rw [bothOdd _ _ (by omega),a,c,valShift Q he,valShift Q he]
  let steps := if bad then 5 else 6
  have micro : let y := runStepsAt prog steps m
               y.pc = (if bad then 42 else 113) ∧ y.st = .running ∧
                 Keep m y ∧ y.data 4 = m.data 4 ∧ y.data 5 = m.data 5 ∧ y.data 6 = m.data 6 := by
    obtain ⟨a,b,c,d,e,f⟩ := block103
    have pc : m.pc = 103 := l2.pc
    by_cases test : bad <;>
      simp +decide only [steps,runStepsAt,stepAt,ramNextPc,pc,l2.st,Nat.reduceAdd,
        Function.update_apply, ↓reduceIte,a,b,c,d,e,f,mask,test,true_and,and_true] <;>
      intro r hr <;> simp [show r ≠ 12 by omega]
  have pt : Path m (runStepsAt prog steps m) 6 := ⟨steps,by unfold steps; split <;> decide,rfl⟩
  generalize runStepsAt prog steps m = y at *
  obtain ⟨pc,st,k,a',b',c'⟩ := micro
  have pre := ((tu.chain t).chain r).chain pt
  have spec := crossSpec (show 1 ≤ w-e by omega) P i j ne unit
  split at pc
  next yes =>
    exact ⟨y,pre.weaken (by omega),st,Or.inr ⟨fun rank => (spec.mp rank).1 yes,pc⟩⟩
  next no =>
    have keep := (f.trans g).trans k
    have inv : Polar P i j y := ⟨(keep 5 (by decide)).trans ri,(keep 6 (by decide)).trans rj,
      by rw [a',a]; exact shifted_value he.le Q _,by rw [b',b]; exact bval,
      by rw [c',c]; exact shifted_value he.le Q _⟩
    obtain ⟨out,path,ans⟩ := polarSweep (l2.move pt pc st k) i j inv
    exact ⟨out,(pre.chain path).weaken (by omega),
      ans.congr ⟨fun ok => spec.mpr ⟨no,ok⟩,fun rank => (spec.mp rank).2⟩⟩

end Dyadic.RamRootFree
