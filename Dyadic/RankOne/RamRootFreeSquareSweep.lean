module

public import Dyadic.RankOne.RamRootFreeRowFinish

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

variable {d : ℕ} {i : Fin n}

private theorem saveRow {p : ℕ} {u : Fin 8} (h : Live Q e p x) (pc : prog p = .movD u 0) :
    ∃ y, Path x y 1 ∧ Live Q e (p+1) y ∧ Keep x y ∧ y.data = Function.update x.data u (x.data 0) := by
  have t : Path x (stepAt prog x) 1 := ⟨1,le_rfl,rfl⟩
  have a : (stepAt prog x).pc = p+1 ∧ (stepAt prog x).st = .running ∧ Keep x (stepAt prog x) ∧
      (stepAt prog x).data = Function.update x.data u (x.data 0) := by
    simp [stepAt,h.pc,h.st,pc,ramNextPc,Keep]
  exact ⟨_,t,h.move t a.1 a.2.1 a.2.2.1,a.2.2⟩

set_option maxRecDepth 4096 in
private theorem moves : prog 585 = .movD 5 0 ∧ prog 716 = .movD 6 0 := by decide

theorem squareSweep (hw : 1 < w) (hd : d < w-e) (h : Live Q e 449 x)
    (r : Ready Q h.lt i d x) (j : Fin n) (hj : x.ctrl 6 = j.val)
    (v : residue (w-e-d) (x.data 7) = Reduced Q h.lt i hd s(j,j)) :
    let T := Reduced Q h.lt i hd
    ∃ y, Path x y (3+n*7+triangular n*216) ∧
      Answer (∀ k l : Fin n, k.val ≤ l.val → SquareOK T j k l) y := by
  let T := Reduced Q h.lt i hd
  let ok := ∀ k l : Fin n, k.val ≤ l.val → SquareOK T j k l
  let F : RamState n w → Prop := fun u => Ready Q h.lt i d u ∧ u.ctrl 6 = j.val ∧
    residue (w-e-d) (u.data 7) = T s(j,j)
  have stable : Stable F := by
    rintro u z ⟨a,b,c⟩ fr
    exact ⟨readyStable h.lt a fr,(fr.2 6 (by decide) (by decide) (by decide)).trans b,
      by rw [fr.1]; exact c⟩
  have body : Cell Q e 453 791 212 F (Answer ok) (SquareOK T j) := by
    rintro u k l hu ⟨a,b,c⟩ hk hl le
    obtain ⟨z,t,hz,rz,f,vk,_,_,z7⟩ := rowRead hw hd hu a rowCodes.1 j k b hk
    obtain ⟨m,tm,hm,g,dm⟩ := saveRow (p := 585) hz moves.1
    have rm := rz.move g (by simp +decide [dm])
    have fg := f.trans g
    obtain ⟨o,to',ho,ro,fo,vl,o5,_,o7⟩ := rowRead (p := 586) hw hd hm rm rowCodes.2 j l
      ((fg 6 (by decide)).trans b) ((fg 4 (by decide)).trans hl)
    obtain ⟨p,tp,hp,gp,dp⟩ := saveRow (p := 716) ho moves.2
    have rp := ro.move gp (by simp +decide [dp])
    have fp := (fg.trans fo).trans gp
    obtain ⟨q,tq,hq,rq,gq,val,q5,q6,q7⟩ := reducedRead (p := 717) hw hd hp rp squareSites.2.2.2.2.2.2
      shifts.2.2.2.2.2 k l ((fp 3 (by decide)).trans hk) ((fp 4 (by decide)).trans hl)
    have fq := fp.trans gq
    have last : residue (w-e-d) (q.data 7) = T s(j,j) := by
      simp +decide [q7,dp,o7,dm,z7]; exact c
    obtain ⟨y,ty,fy,y3,y7,res⟩ := row_finish (r := w-e-d) (by omega) (by omega) T j k l hq
      ((fq 3 (by decide)).trans hk) ((fq 4 (by decide)).trans hl)
      (by rw [residue,val,ZMod.natCast_zmod_val])
      (by simp +decide [q5,dp,o5,dm]; exact vk)
      (by simp +decide [q6,dp]; exact vl) last (by rw [rq.total]; omega)
    have ff := fq.trans fy
    refine ⟨y,(((((t.chain tm).chain to').chain tp).chain tq).chain ty),?_⟩
    rcases res with ⟨yes,p'⟩ | ⟨no,p'⟩
    · exact Or.inr ⟨p',⟨rq.move fy y3,(ff 6 (by decide)).trans b,by rw [y7]; exact last⟩,
        (ff 3 (by decide)).trans hk,(ff 4 (by decide)).trans hl,yes⟩
    · exact Or.inl ⟨p'.st,Or.inr ⟨fun g => no (g k l le),p'.pc⟩⟩
  obtain ⟨y,t,res⟩ := sweep sweeps.2.2.2 stable body h ⟨r,hj,v⟩
  refine ⟨y,t,?_⟩
  rcases res with res | ⟨l,_,g⟩
  · exact res
  exact ⟨l.st,Or.inl ⟨g,l.pc⟩⟩
end Dyadic.RamRootFree
