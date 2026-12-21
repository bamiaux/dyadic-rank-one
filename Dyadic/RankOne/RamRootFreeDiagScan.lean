module

public import Dyadic.RankOne.RamRootFreeFirst

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}
set_option maxRecDepth 4096 in
private theorem block266 :
    prog 266 = .movC 5 3 ∧
    prog 267 = .constD 7 0 ∧
    prog 268 = .jump 271 := by decide

set_option maxRecDepth 4096 in
theorem diagInit : prog 243 = .constC 3 0 ∧ prog 369 = .constC 3 0 := by decide

theorem diagScan (h : Live Q e 243 x) (width : x.ctrl 14 = w-e) :
    let P := activeFormAt Q e h.lt.le
    ∃ y, Path x y (3+n*24) ∧ ((firstOddDiagonalExec? P = none ∧ Live Q e 42 y) ∨
      ∃ i, firstOddDiagonalExec? P = some i ∧ Live Q e 266 y ∧
        y.ctrl 14 = w-e ∧ y.ctrl 3 = i.val ∧ residue (w-e) (y.data 3) = P s(i,i)) := by
  let P := activeFormAt Q e h.lt.le
  apply firstScan (found := 266) (cost := 20) (F := fun z => z.ctrl 14 = w-e) (by have := h.lt; omega) P h
    diagInit.1 scanSites.2.2.2.2.1 (fun _ _ a b => (b.2 14 (by decide) (by decide) (by decide)).trans a) width
    (fun i y => y.ctrl 14 = w-e ∧ y.ctrl 3 = i.val ∧ residue (w-e) (y.data 3) = P s(i,i))
  intro u i l wid a
  obtain ⟨_,_,_,_,_,_,_,_,o,_⟩ := orderSites
  obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := readSites
  obtain ⟨v,t,b,k,d⟩ := loadWord l 3 3 3 i i o r a a
  obtain ⟨z,p,f,g,m⟩ := probe b oddSites.2.1
  have v3 : v.data 3 = coeffData Q s(i,i) >>> e := by rw [d,Function.update_self]
  rw [v3,valShift Q h.lt] at m
  have row := ((k.trans f) 3 (by decide)).trans a
  have wide := ((k.trans f) 14 (by decide)).trans wid
  refine ⟨z,t.chain p,?_⟩
  split
  next yes =>
    rw [ite_eq_left yes] at m
    exact ⟨m,wide,row,by rw [g 3 (by decide) (by decide),v3]; exact shifted_value h.lt.le Q _⟩
  next no => rw [ite_eq_right no] at m; exact ⟨m,wide,row⟩

theorem enterTarget (h : Live Q e 266 x) (i : Fin n)
    (hi : x.ctrl 3 = i.val) :
    ∃ y, Path x y 3 ∧ Live Q e 271 y ∧ y.ctrl 5 = i.val ∧
      y.ctrl 14 = x.ctrl 14 ∧ y.data 3 = x.data 3 ∧ (y.data 7).toNat = 0 := by
  obtain ⟨a,b,c⟩ := block266
  let y := runStepsAt prog 3 x
  have t : Path x y 3 := ⟨3,le_rfl,rfl⟩
  refine ⟨y,t,⟨?_,?_,t.input.trans h.mem,?_,?_,?_,h.lt⟩,?_,?_,?_,?_⟩ <;>
    simp +decide [y,stepAt,runStepsAt,h.pc,h.st,a,b,c,ramNextPc,h.dim,h.one,h.shift,hi]

end Dyadic.RamRootFree
