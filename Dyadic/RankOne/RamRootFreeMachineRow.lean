module

public import Dyadic.RankOne.RamRootFreeReduced

import all Dyadic.RankOne.Constructive
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

/-- The RAM uses the full diagonal word at the pivot, whereas the source
halves its doubled value. Only their formal squares need agree. -/
def machineRow {m : ℕ} (T : FormalQuadraticForm n m) (j : Fin n) : CoeffVector n m :=
  fun k => if m = 1 ∨ j = k then T s(k,k) else half (T s(j,k))

theorem machineSquare {m : ℕ} (hm : 1 ≤ m) (T : FormalQuadraticForm n m) (j : Fin n) :
    formalProduct (machineRow T j) (machineRow T j) =
    formalProduct (RootFree.squareRow T j) (RootFree.squareRow T j) := by
  by_cases h : m = 1
  · have eq : machineRow T j = RootFree.squareRow T j := by
      funext k; simp [machineRow,RootFree.squareRow,h]
    rw [eq]
  let a := machineRow T j
  let b := RootFree.squareRow T j
  have dbl (k : Fin n) : 2 * a k = 2 * b k := by
    by_cases q : j = k
    · subst k; simp [a,b,machineRow,RootFree.squareRow,h,doubledEntry,half_double_mul hm]
    · simp [a,b,machineRow,RootFree.squareRow,h,doubledEntry,q]
  change formalProduct a a = formalProduct b b
  funext p
  induction p using Sym2.ind with
  | _ k l =>
    rw [formalProduct_apply,formalProduct_apply]
    split
    · have eq : 2 * (a k - b k) = 0 := by rw [mul_sub,dbl,sub_self]
      have sq := square_eq_zero_of_double_eq_zero (by omega : 2 ≤ m) eq
      apply sub_eq_zero.mp
      calc
        _ = (a k - b k)^2 + 2 * (a k - b k) * b k := by ring
        _ = 0 := by rw [sq,eq]; ring
    · calc
        _ = 2 * a k * a l := by ring
        _ = 2 * b k * a l := by rw [dbl]
        _ = 2 * a l * b k := by ring
        _ = 2 * b l * b k := by rw [dbl]
        _ = _ := by ring

structure RowCode (p : ℕ) (u : Fin 16) : Prop where
  a : prog p = .cmpEQC 12 14 2
  b : prog (p+1) = .jumpIfC 12 (p+68)
  c : prog (p+2) = .cmpEQC 12 6 u
  f : prog (p+3) = .jumpIfC 12 (p+68)
  off : SquareCode (p+4) 6 u
  so : prog (p+65) = .shrD 0 0 15
  half : prog (p+66) = .shrD 0 0 2
  jump : prog (p+67) = .jump (p+130)
  diag : SquareCode (p+68) u u
  sd : prog (p+129) = .shrD 0 0 15

set_option maxRecDepth 4096 in
theorem rowCodes : RowCode 455 3 ∧ RowCode 586 4 := by
  obtain ⟨_,_,a,b,c,d,_⟩ := squareSites
  obtain ⟨_,i,j,k,l,_⟩ := shifts
  exact ⟨⟨rfl,rfl,rfl,rfl,a,i,rfl,rfl,b,j⟩,⟨rfl,rfl,rfl,rfl,c,k,rfl,rfl,d,l⟩⟩

theorem rowRead {p d : ℕ} {u : Fin 16} {i : Fin n} (hw : 1 < w) (hd : d < w-e)
    (h : Live Q e p x) (r : Ready Q h.lt i d x) (code : RowCode p u)
    (j k : Fin n) (hj : x.ctrl 6 = j.val) (hk : x.ctrl u = k.val) :
    ∃ z, Path x z 68 ∧ Live Q e (p+130) z ∧ Ready Q h.lt i d z ∧ Keep x z ∧
      residue (w-e-d) (z.data 0) = machineRow (Reduced Q h.lt i hd) j k ∧
      z.data 5 = x.data 5 ∧ z.data 6 = x.data 6 ∧ z.data 7 = x.data 7 := by
  obtain ⟨a,b,c,f,off,so,halfCode,jump,diag,sd⟩ := code
  let steps := if w-e-d = 1 then 2 else 4
  have gate : let y := runStepsAt prog steps x
              y.pc = (if w-e-d = 1 ∨ j = k then p+68 else p+4) ∧ y.st = .running ∧
              Keep x y ∧ y.data = x.data := by
    have ne : u ≠ 12 := by have := off.order.hv; omega
    by_cases q : w-e-d = 1
    · simp +decide [steps,q,stepAt,ramNextPc,runStepsAt,h.st,h.pc,h.one,r.width,a,b]
      intro t ht; simp [show t ≠ 12 by omega]
    · by_cases eq : j = k <;>
        simp +decide [steps,q,eq,stepAt,ramNextPc,runStepsAt,h.st,h.pc,h.one,r.width,
          a,b,c,f,Nat.add_assoc,hj,hk,ne,Fin.val_inj] <;> intro t ht <;> simp [show t ≠ 12 by omega]
  have pre : Path x (runStepsAt prog steps x) 4 := ⟨steps,by unfold steps; split <;> decide,rfl⟩
  generalize runStepsAt prog steps x = y at *
  obtain ⟨pc,st,fr,data⟩ := gate
  have ry := r.move fr (by rw [data])
  have yk := (fr u (Or.inl off.order.hv)).trans hk
  split at pc
  next yes =>
    obtain ⟨v,t,l,rv,keep,val,d5,d6,d7⟩ :=
      reducedRead hw hd (h.move pre pc st fr) ry diag sd k k yk yk
    refine ⟨v,(pre.chain t).weaken (by decide),l,rv,fr.trans keep,?_,?_,?_,?_⟩
    · rw [machineRow,ite_eq_left yes,residue,val,ZMod.natCast_zmod_val]
    all_goals rw [data] at d5 d6 d7; assumption
  next no =>
    obtain ⟨v,t,l,rv,keep,val,d5,d6,d7⟩ :=
      reducedRead hw hd (h.move pre pc st fr) ry off so j k
        ((fr 6 (by decide)).trans hj) yk
    have micro : let z := runStepsAt prog 2 v
                 z.pc = p+130 ∧ z.st = .running ∧ z.ctrl = v.ctrl ∧
                 z.data = Function.update v.data 0 (v.data 0 >>> 1) := by
      simp only [runStepsAt,stepAt,ramNextPc,l.st,l.pc,halfCode,jump,Nat.add_assoc,
        Nat.reduceAdd,l.one,hw,↓reduceIte,true_and]
    have tail : Path v (runStepsAt prog 2 v) 2 := ⟨2,le_rfl,rfl⟩
    generalize runStepsAt prog 2 v = z at *
    obtain ⟨pz,sz,cz,dz⟩ := micro
    have kz : Keep v z := fun a _ => by rw [cz]
    refine ⟨z,(pre.chain t).chain tail,l.move tail pz sz kz,rv.move kz
      (by simp +decide [dz]),(fr.trans keep).trans kz,?_,?_,?_,?_⟩
    · rw [machineRow,ite_eq_right no,dz,Function.update_self]
      exact half_shifted _ _ val
    all_goals simp +decide [dz,d5,d6,d7,data]

end Dyadic.RamRootFree
