module

public import Dyadic.RankOne.RamRootFreeSquareValue

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

structure Diag (P : FormalQuadraticForm n (w-e)) (i : Fin n) (x : RamState n w) : Prop where
  row : x.ctrl 5 = i.val
  a : residue (w-e) (x.data 3) = P s(i,i)
  width : x.ctrl 14 = w-e

theorem Diag.frozen {P : FormalQuadraticForm n (w-e)} {i : Fin n}
    (h : Diag P i x) (f : Frozen x y) : Diag P i y :=
  ⟨(f.2 5 (by decide) (by decide) (by decide)).trans h.row,
    by rw [f.1]; exact h.a,(f.2 14 (by decide) (by decide) (by decide)).trans h.width⟩

abbrev accumulate {m : ℕ} (S : FormalQuadraticForm n m) (a : ℕ) (i j : Fin n) :=
  a ||| (S s(i,j)).val

set_option maxRecDepth 4096 in
theorem orInstruction : prog 338 = .orD 7 0 := by decide

theorem orCell (hw : 1 < w) (h : Live Q e 277 x) (i k l : Fin n)
    (inv : Diag (activeFormAt Q e h.lt.le) i x) (hk : x.ctrl 3 = k.val) (hl : x.ctrl 4 = l.val) :
    let P := activeFormAt Q e h.lt.le
    ∃ z, Path x z 62 ∧ Live Q e 339 z ∧ Diag P i z ∧ Keep x z ∧
      (z.data 7).toNat = accumulate (squareTarget P i) (x.data 7).toNat k l := by
  obtain ⟨y,t,b,c,d,a,_,_,g⟩ := squareValue hw h squareSites.1 i k l inv.row hk hl inv.a
  obtain ⟨pc,st,acc⟩ := target_or _ _ y b.pc b.st d
  have last : Path y (stepAt prog y) 1 := ⟨1,le_rfl,rfl⟩
  have step : stepAt prog y = {ramNextPc y with data := Function.update y.data 7 (y.data 7 ||| y.data 0)} := stepAt_orD b.st (by rw [b.pc]; exact orInstruction)
  have f : Keep y (stepAt prog y) := by rw [step]; intro _ _; rfl
  have keep := c.trans f
  rw [g] at acc
  exact ⟨_,t.chain last,b.move last pc st f,
    ⟨(keep 5 (by decide)).trans inv.row,by rw [step]; change residue _ (y.data 3) = _; rw [a]; exact inv.a,
     (keep 14 (by decide)).trans inv.width⟩,keep,acc⟩

theorem orRow (hw : 1 < w) (i j : Fin n) (r : ℕ) :
    ∀ x (h : Live Q e 275 x) (col : ℕ) (len : col+r = n),
    Diag (activeFormAt Q e h.lt.le) i x → x.ctrl 3 = j.val → x.ctrl 4 = col →
    let P := activeFormAt Q e h.lt.le
    ∃ y, Path x y (r*66+2) ∧ Live Q e 341 y ∧ Diag P i y ∧ y.ctrl 3 = j.val ∧
      (y.data 7).toNat = triangleRowLoop (accumulate (squareTarget P i)) j r col len (x.data 7).toNat := by
  have code := sweeps.2.2.1.col
  induction r with
  | zero =>
    intro x h col len inv row cl
    obtain ⟨y,t,f,k,l⟩ := code.enter h
    rw [ite_eq_left (by omega)] at l
    exact ⟨y,t,l,inv.frozen f,(k 3 (by decide)).trans row,by rw [f.1,triangleRowLoop]⟩
  | succ r ih =>
    intro x h col len inv row cl
    obtain ⟨u,t,f,g,l⟩ := code.enter h
    rw [ite_eq_right (by omega)] at l
    let m : Fin n := ⟨col,by omega⟩
    obtain ⟨v,p,lv,fv,k,acc⟩ := orCell hw l i j m (inv.frozen f)
      ((g 3 (by decide)).trans row) ((g 4 (by decide)).trans cl)
    have vc := ((k 4 (by decide)).trans (g 4 (by decide))).trans cl
    obtain ⟨z,b,fr,st,inc,pr⟩ := code.advance lv (by omega)
    have zr := (((pr 3 (by decide)).trans (k 3 (by decide))).trans (g 3 (by decide))).trans row
    obtain ⟨y,q,ly,fy,ry,val⟩ := ih z st (col+1) (by omega) (fv.frozen fr) zr (by omega)
    refine ⟨y,(((t.chain p).chain b).chain q).weaken (by omega),ly,fy,ry,?_⟩
    rw [val,fr.1,acc,f.1]; conv => rhs; rw [triangleRowLoop]

theorem orRows (hw : 1 < w) (i : Fin n) (r : ℕ) :
    ∀ x (h : Live Q e 272 x) (row : ℕ) (len : row+r = n),
    Diag (activeFormAt Q e h.lt.le) i x → x.ctrl 3 = row →
    let P := activeFormAt Q e h.lt.le
    ∃ y, Path x y (r*7+triangular r*66) ∧ Live Q e 272 y ∧ Diag P i y ∧ y.ctrl 3 = n ∧
      (y.data 7).toNat = triangleRowsLoop (accumulate (squareTarget P i)) r row len (x.data 7).toNat := by
  have code := sweeps.2.2.1
  induction r with
  | zero =>
    intro x h row len inv cr
    exact ⟨x,⟨0,Nat.zero_le _,rfl⟩,h,inv,by omega,by rw [triangleRowsLoop]⟩
  | succ r ih =>
    intro x h row len inv cr
    obtain ⟨u,t,f,g,l⟩ := code.outer.enter h
    rw [ite_eq_right (by omega)] at l
    obtain ⟨v,p,lv,fv,rv,cv⟩ := startRow code l
    let j : Fin n := ⟨row,by omega⟩
    have rr := (g 3 (by decide)).trans cr
    obtain ⟨m,q,lm,fm,rm,acc⟩ := orRow hw i j (n-row) v lv row (by omega)
      ((inv.frozen f).frozen fv) (rv.trans rr) (cv.trans rr)
    obtain ⟨z,b,fr,st,inc,_⟩ := code.outer.advance lm (rm.trans_lt j.isLt)
    obtain ⟨y,path,ly,fy,ry,val⟩ := ih z st (row+1) (by omega) (fm.frozen fr)
      (by rw [inc,rm])
    refine ⟨y,((((t.chain p).chain q).chain b).chain path).weaken (by rw [triangular_succ]; omega),
      ly,fy,ry,?_⟩
    rw [val,fr.1,acc,fv.1,f.1]; conv => rhs; rw [triangleRowsLoop]
    rfl

theorem orSweep (hw : 1 < w) (i : Fin n) (h : Live Q e 271 x)
    (inv : Diag (activeFormAt Q e h.lt.le) i x) (zero : (x.data 7).toNat = 0) :
    let P := activeFormAt Q e h.lt.le
    ∃ y, Path x y (1+n*7+triangular n*66) ∧ Live Q e 272 y ∧ Diag P i y ∧
      TargetEnd (squareTarget P i) y := by
  obtain ⟨z,t,l,f,row⟩ := initIndex h sweeps.2.2.1.init
  obtain ⟨y,q,a,b,c,d⟩ := orRows hw i n z l 0 (by omega) (inv.frozen f) row
  rw [f.1,zero] at d
  have lt := h.lt
  exact ⟨y,(t.chain q).weaken (by omega),a,b,a.pc,a.st,c.trans a.dim.symm,a.one,b.width,
    by rw [a.shift]; omega,d⟩

end Dyadic.RamRootFree
