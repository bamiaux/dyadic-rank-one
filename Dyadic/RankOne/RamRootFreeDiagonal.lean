module

public import Dyadic.RankOne.RamRootFreePrimitive

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

theorem diagonalRun (hw : 1 < w) (h : Live Q e 243 x) (width : x.ctrl 14 = w-e)
    (noneFound : firstOddCrossExec? (activeFormAt Q e h.lt.le) = none) :
    ∃ y, Path x y (39+n*109+triangular n*282+11*Nat.clog 2 w) ∧
      Answer (RootFree.primitiveTest (activeFormAt Q e h.lt.le) = true) y := by
  obtain ⟨z,t,res⟩ := diagScan h width
  simp only [RootFree.primitiveTest,noneFound]
  rcases res with ⟨no,l⟩ | ⟨i,yes,l,wid,hi,a⟩
  · rw [no]
    exact ⟨z,t.weaken (by omega),l.st,Or.inr ⟨by simp,l.pc⟩⟩
  simp only [yes,RootFree.squareTest]
  obtain ⟨u,p,hu,row,wu,au,zero⟩ := enterTarget l i hi
  obtain ⟨v,q,hv,dv,endv⟩ := orSweep hw i hu ⟨row,by rw [au]; exact a,wu.trans wid⟩ zero
  let S := Target Q h.lt i
  obtain ⟨k,b,seg,le,after⟩ := target_exit S v endv
  have ct : Path v b (18+11*Nat.clog 2 w) :=
    ⟨k,le.trans (by have := Nat.clog_mono_right 2 (Nat.sub_le w e); omega),seg.run⟩
  have path := ((t.chain p).chain q).chain ct
  unfold AfterTarget at after
  dsimp only at after
  obtain ⟨st,exit⟩ := after
  change ∃ y, _ ∧ Answer ((if formContent S = w-e then true else
    decide (formContent S % 2 = 0) && RootFree.primitiveSquare (activeFormAt S _ (formContent_le_width S))) = true) y
  split at exit
  next full => exact ⟨b,path.weaken (by omega),st,Or.inl ⟨ite_eq_left full,exit⟩⟩
  next ne =>
    simp only [ne,↓reduceIte]
    obtain ⟨off,dim,_,one,piv,sh,db,exit⟩ := exit
    split at exit
    next odd => exact ⟨b,path.weaken (by omega),st,Or.inr ⟨by simp [odd],exit⟩⟩
    next even =>
      have hd := lt_of_le_of_ne (formContent_le_width S) ne
      have live : Live Q e 369 b := ⟨exit.1,st,ct.input.trans hv.mem,dim.trans hv.dim,one,
        sh.trans hv.shift,h.lt⟩
      have ready : Ready Q h.lt i (formContent S) b :=
        ⟨piv.trans dv.row,by rw [db]; exact dv.a,off,exit.2.1,by rw [exit.2.2,hv.shift]⟩
      obtain ⟨y,ty,ans⟩ := primitiveRun hw hd live ready
      simp only [show formContent S % 2 = 0 by omega,decide_true,Bool.true_and]
      exact ⟨y,(path.chain ty).weaken (by omega),ans⟩
end Dyadic.RamRootFree
