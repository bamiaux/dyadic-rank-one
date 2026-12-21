module

public import Dyadic.RankOne.RamRootFreeDiagScan

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

variable {d : ℕ} {i : Fin n}
abbrev Target (Q : FormalQuadraticForm n w) (he : e < w) (i : Fin n) :=
  squareTarget (activeFormAt Q e he.le) i

abbrev Reduced (Q : FormalQuadraticForm n w) (he : e < w) (i : Fin n) (hd : d < w-e) :=
  activeFormAt (Target Q he i) d hd.le

structure Ready (Q : FormalQuadraticForm n w) (he : e < w) (i : Fin n) (d : ℕ)
    (x : RamState n w) : Prop where
  row : x.ctrl 5 = i.val
  a : residue (w-e) (x.data 3) = activeFormAt Q e he.le s(i,i)
  shift : x.ctrl 15 = d
  width : x.ctrl 14 = w-e-d
  total : x.ctrl 11 = e+d

theorem Ready.move {he : e < w} (r : Ready Q he i d x) (k : Keep x y)
    (a : y.data 3 = x.data 3) : Ready Q he i d y :=
  ⟨(k 5 (by decide)).trans r.row,by rw [a]; exact r.a,(k 15 (by decide)).trans r.shift,
    (k 14 (by decide)).trans r.width,(k 11 (by decide)).trans r.total⟩

theorem readyStable (he : e < w) : Stable (Ready Q he i d) := by
  rintro x y r ⟨f,g⟩
  exact ⟨(g 5 (by decide) (by decide) (by decide)).trans r.row,by rw [f]; exact r.a,
    (g 15 (by decide) (by decide) (by decide)).trans r.shift,
    (g 14 (by decide) (by decide) (by decide)).trans r.width,
    (g 11 (by decide) (by decide) (by decide)).trans r.total⟩

set_option maxRecDepth 4096 in
theorem shifts : prog 433 = .shrD 0 0 15 ∧
    prog 520 = .shrD 0 0 15 ∧
    prog 584 = .shrD 0 0 15 ∧
    prog 651 = .shrD 0 0 15 ∧
    prog 715 = .shrD 0 0 15 ∧
    prog 778 = .shrD 0 0 15 := by decide

theorem reducedRead {p : ℕ} {u v : Fin 16} (hw : 1 < w) (hd : d < w-e)
    (h : Live Q e p x) (r : Ready Q h.lt i d x)
    (code : SquareCode p u v) (shift : prog (p+61) = .shrD 0 0 15)
    (k l : Fin n) (hk : x.ctrl u = k.val) (hl : x.ctrl v = l.val) :
    ∃ z, Path x z 62 ∧ Live Q e (p+62) z ∧ Ready Q h.lt i d z ∧ Keep x z ∧
      (z.data 0).toNat = (Reduced Q h.lt i hd s(k,l)).val ∧
      z.data 5 = x.data 5 ∧ z.data 6 = x.data 6 ∧ z.data 7 = x.data 7 := by
  obtain ⟨y,t,b,c,val,a,f,g,j⟩ := squareValue hw h code i k l r.row hk hl r.a
  have ry := r.move c a
  have step : stepAt prog y = { y with pc := y.pc+1, data := Function.update y.data 0 (y.data 0 >>> d) } := by
    have q := stepAt_shrD (prog := prog) (dd := 0) (ds := 0) (cs := 15) b.st
      (by rw [b.pc]; exact shift) (by rw [ry.shift]; omega)
    rw [q,ry.shift]
  have next : Path y (stepAt prog y) 1 := ⟨1,le_rfl,rfl⟩
  have keep : Keep y (stepAt prog y) := by rw [step]; intro _ _; rfl
  refine ⟨_,t.chain next,b.move next (by rw [step]; exact congrArg (· + 1) b.pc)
    (by rw [step]; exact b.st) keep,ry.move keep (by rw [step]; rfl),c.trans keep,?_,?_,?_,?_⟩
  · rw [step]; simp only [Function.update_self,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,val]
    rw [Reduced,activeFormAt,exactDivPowTwo,ZMod.val_natCast,Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,Nat.sub_add_cancel hd.le]
    exact ZMod.val_lt _
  all_goals simp +decide [step,f,g,j]

theorem pivotScan (hw : 1 < w) (hd : d < w-e) (h : Live Q e 369 x)
    (r : Ready Q h.lt i d x) :
    let T := Reduced Q h.lt i hd
    ∃ y, Path x y (3+n*71) ∧ ((firstOddDiagonalExec? T = none ∧ Live Q e 42 y) ∨
      ∃ j, firstOddDiagonalExec? T = some j ∧ Live Q e 439 y ∧
        Ready Q h.lt i d y ∧ y.ctrl 3 = j.val ∧ (y.data 0).toNat = (T s(j,j)).val) := by
  let T := Reduced Q h.lt i hd
  apply firstScan (found := 439) (cost := 67) (by omega) T h
    diagInit.2 scanSites.2.2.2.2.2.2.2.1 (readyStable h.lt) r
    (fun j y => Ready Q h.lt i d y ∧ y.ctrl 3 = j.val ∧ (y.data 0).toNat = (T s(j,j)).val)
  intro u j l a b
  obtain ⟨v,t,l',r',k,val,_⟩ := reducedRead hw hd l a squareSites.2.1 shifts.1 j j b b
  obtain ⟨z,p,f,g,m⟩ := probe l' oddSites.2.2
  rw [val] at m
  have wide := r'.move f (g 3 (by decide) (by decide))
  have row := ((k.trans f) 3 (by decide)).trans b
  refine ⟨z,t.chain p,?_⟩
  split
  next yes =>
    rw [ite_eq_left yes] at m
    exact ⟨m,wide,row,by rw [g 0 (by decide) (by decide)]; exact val⟩
  next no => rw [ite_eq_right no] at m; exact ⟨m,wide,row⟩

end Dyadic.RamRootFree
