module

public import Dyadic.RankOne.RamRootFreePath

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

structure DerivCode (p : ℕ) (u v : Fin 16) (d : Fin 8) : Prop where
  order : OrderCode p u v
  read : ReadCode (p+6) d
  a : prog (p+15) = .cmpEQC 12 u v
  b : prog (p+16) = .cmpLTC 12 12 2
  c : prog (p+17) = .jumpIfC 12 (p+19)
  f : prog (p+18) = .addD d d d

set_option maxRecDepth 4096 in
theorem derivSites : DerivCode 119 5 3 0 ∧ DerivCode 138 5 4 1 ∧
    DerivCode 157 6 3 2 ∧ DerivCode 176 6 4 3 := by
  obtain ⟨_,_,_,a,b,c,d,_⟩ := orderSites
  obtain ⟨_,_,_,i,j,k,l,_⟩ := readSites
  exact ⟨⟨a,i,rfl,rfl,rfl,rfl⟩,⟨b,j,rfl,rfl,rfl,rfl⟩,
    ⟨c,k,rfl,rfl,rfl,rfl⟩,⟨d,l,rfl,rfl,rfl,rfl⟩⟩

theorem derivative {p : ℕ} (h : Live Q e p x) {u v : Fin 16} {d : Fin 8}
    (i j : Fin n) (cd : DerivCode p u v d)
    (a : x.ctrl u = i.val) (b : x.ctrl v = j.val) :
    ∃ z, Path x z 19 ∧ Live Q e (p+19) z ∧ Keep x z ∧
      residue (w-e) (z.data d) = doubledEntry (activeFormAt Q e h.lt.le) i j ∧
      ∀ r, r ≠ d → z.data r = x.data r := by
  obtain ⟨o,r,f,g,l,m⟩ := cd
  obtain ⟨y,t,live,k,dy⟩ := loadWord h u v d i j o r a b
  have hu := (k u (Or.inl o.hu)).trans a
  have hv := (k v (Or.inl o.hv)).trans b
  have base : residue (w-e) (y.data d) = activeFormAt Q e h.lt.le s(i,j) := by
    rw [dy,Function.update_self]
    exact shifted_value h.lt.le Q _
  let steps := if i = j then 4 else 3
  have micro : let z := runStepsAt prog steps y
               z.pc = p+19 ∧ z.st = .running ∧ Keep y z ∧
               z.data = if i = j then Function.update y.data d (y.data d + y.data d)
                 else y.data := by
    have hp := live.pc
    have hs := live.st
    have ho := live.one
    by_cases q : i = j <;>
      simp +decide only [steps,runStepsAt,stepAt,ramNextPc,hp,hs,hu,hv,ho,
        Function.update_self,Function.update_of_ne (by decide : (2:Fin 16) ≠ 12),
        Nat.add_assoc,Nat.reduceAdd,Fin.val_inj,q,↓reduceIte,f,g,l,m,true_and,and_true] <;>
      intro a ha <;> simp [show a ≠ 12 by omega]
  have sub : Path y (runStepsAt prog steps y) 4 := ⟨steps,by unfold steps; split <;> decide,rfl⟩
  generalize runStepsAt prog steps y = z at *
  obtain ⟨pc,st,fr,data⟩ := micro
  refine ⟨z,t.chain sub,live.move sub pc st fr,k.trans fr,?_,?_⟩
  · rw [data,doubledEntry]
    split
    · subst j
      rw [Function.update_self,(residue_ops (Nat.sub_le w e)).1,base,two_mul]
    · exact base
  · intro r hr
    rw [data]
    split <;> simp [hr,dy]

end Dyadic.RamRootFree
