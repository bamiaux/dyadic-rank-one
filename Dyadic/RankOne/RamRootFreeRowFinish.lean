module

public import Dyadic.RankOne.RamRootFreeMachineRow

import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}
set_option maxRecDepth 4096 in
private theorem block779 :
    prog 779 = .mulD 0 0 7 ∧
    prog 780 = .mulD 5 5 6 ∧
    prog 781 = .cmpEQC 12 3 4 ∧
    prog 782 = .jumpIfC 12 784 ∧
    prog 783 = .addD 5 5 5 ∧
    prog 784 = .subD 0 0 5 := by decide
set_option maxRecDepth 4096 in
private theorem block785 :
    prog 785 = .shlD 0 0 11 ∧
    prog 786 = .shrD 0 0 11 ∧
    prog 787 = .constD 4 0 ∧
    prog 788 = .eqD 12 0 4 ∧
    prog 789 = .cmpLTC 12 12 2 ∧
    prog 790 = .jumpIfC 12 42 := by decide

theorem compare_live (h : Live Q e 785 x) (lt : x.ctrl 11 < w) :
    let y := runStepsAt prog 6 x
    Keep x y ∧ y.data 3 = x.data 3 ∧ y.data 7 = x.data 7 := by
  obtain ⟨a,b,c,d,f,g⟩ := block785
  simp +decide only [runStepsAt,stepAt,ramNextPc,h.pc,h.st,a,b,c,d,f,g,
    ↓reduceIte,Nat.reduceAdd,Function.update_apply,lt]
  split_ifs <;> refine ⟨?_,rfl,rfl⟩ <;> intro r hr <;> simp [show r ≠ 12 by omega]

theorem row_residue {r : ℕ} (hr : r ≤ w) (T : FormalQuadraticForm n r)
    (j k l : Fin n) (x : RamState n w)
    (hp : x.pc = 779) (hs : x.st = .running)
    (hk : x.ctrl 3 = k.val) (hl : x.ctrl 4 = l.val)
    (d0 : residue r (x.data 0) = T s(k,l))
    (d5 : residue r (x.data 5) = machineRow T j k)
    (d6 : residue r (x.data 6) = machineRow T j l)
    (d7 : residue r (x.data 7) = T s(j,j)) :
    let y := runStepsAt prog (if k = l then 5 else 6) x
    y.pc = 785 ∧ y.st = .running ∧ Keep x y ∧ y.data 3 = x.data 3 ∧ y.data 7 = x.data 7 ∧
    residue r (y.data 0) = T s(j,j) * T s(k,l) -
      formalProduct (machineRow T j) (machineRow T j) s(k,l) := by
  obtain ⟨add,mul,sub⟩ := residue_ops hr
  obtain ⟨f779, f780, f781, f782, f783, f784⟩ := block779
  by_cases h : k = l <;>
    simp +decide only [runStepsAt, stepAt, ramNextPc, hp, hs, Nat.reduceAdd,
    Function.update_apply, ↓reduceIte, f779, f780, f781, f782, f783, f784, hk, hl, Fin.val_inj, h, true_and, d0,d5,d6,d7, add,mul,sub,formalProduct_apply]
  all_goals refine ⟨?_,?_⟩
  all_goals first | intro r hr; simp [show r ≠ 12 by omega] | (try subst l); ring


def SquareOK {m : ℕ} (T : FormalQuadraticForm n m) (j k l : Fin n) : Prop :=
  T s(j,j) * T s(k,l) = formalProduct (RootFree.squareRow T j) (RootFree.squareRow T j) s(k,l)

theorem row_finish {r : ℕ} (hr : r ≤ w) (hm : 1 ≤ r) (T : FormalQuadraticForm n r)
    (j k l : Fin n) (h : Live Q e 779 x)
    (hk : x.ctrl 3 = k.val) (hl : x.ctrl 4 = l.val)
    (d0 : residue r (x.data 0) = T s(k,l))
    (d5 : residue r (x.data 5) = machineRow T j k)
    (d6 : residue r (x.data 6) = machineRow T j l)
    (d7 : residue r (x.data 7) = T s(j,j))
    (hw : w - x.ctrl 11 = r) :
    ∃ y, Path x y 12 ∧ Keep x y ∧ y.data 3 = x.data 3 ∧ y.data 7 = x.data 7 ∧
      ((SquareOK T j k l ∧ Live Q e 791 y) ∨ (¬ SquareOK T j k l ∧ Live Q e 42 y)) := by
  obtain ⟨p,s,f,a,b,val⟩ := row_residue hr T j k l x h.pc h.st hk hl d0 d5 d6 d7
  have t : Path x (runStepsAt prog (if k = l then 5 else 6) x) 6 :=
    ⟨(if k = l then 5 else 6),by split <;> decide,rfl⟩
  generalize runStepsAt prog (if k = l then 5 else 6) x = z at *
  have lz := h.move t p s f
  have eq11 := f 11 (by decide)
  have he : z.ctrl 11 < w := by omega
  have fin := compare785 z p s lz.one he
  have fr := compare_live lz he
  have t' : Path z (runStepsAt prog 6 z) 6 := ⟨6,le_rfl,rfl⟩
  dsimp only at fin fr
  generalize runStepsAt prog 6 z = y at *
  obtain ⟨g,c,d⟩ := fr
  obtain ⟨st,pc⟩ := fin
  have eq : residue (w-z.ctrl 11) (z.data 0) = 0 ↔ SquareOK T j k l := by
    have e : w-z.ctrl 11 = r := by omega
    subst r
    rw [e,val,sub_eq_zero,machineSquare hm]; rfl
  refine ⟨y,t.chain t',f.trans g,c.trans a,d.trans b,?_⟩
  split at pc
  next v => exact Or.inl ⟨eq.mp v,lz.move t' pc st g⟩
  next v => exact Or.inr ⟨mt eq.mpr v,lz.move t' pc st g⟩

end Dyadic.RamRootFree
