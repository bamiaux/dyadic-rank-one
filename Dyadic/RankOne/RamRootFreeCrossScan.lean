module

public import Dyadic.RankOne.RamRootFreeProbe

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}
set_option maxRecDepth 4096 in
private theorem block49 :
    prog 49 = .cmpEQC 12 3 4 ∧
    prog 50 = .jumpIfC 12 109 := by decide

def Found (Q : FormalQuadraticForm n w) (e : ℕ) (x : RamState n w) : Prop :=
  ∃ (h : Live Q e 71 x) (i j : Fin n), i ≠ j ∧ x.ctrl 3 = i.val ∧ x.ctrl 4 = j.val ∧
    IsUnit (activeFormAt Q e h.lt.le s(i,j)) ∧
    residue (w-e) (x.data 5) = activeFormAt Q e h.lt.le s(i,j)

theorem crossScan (h : Live Q e 43 x) :
    ∃ y, Path x y (3+n*7+triangular n*26) ∧ (Found Q e y ∨
      (Live Q e 241 y ∧ y.ctrl 1 = x.ctrl 1 ∧ y.ctrl 14 = x.ctrl 14 ∧
        ∀ i j : Fin n, i ≠ j → ¬ IsUnit (activeFormAt Q e h.lt.le s(i,j)))) := by
  let F := fun y : RamState n w => y.ctrl 1 = x.ctrl 1 ∧ y.ctrl 14 = x.ctrl 14
  let P := activeFormAt Q e h.lt.le
  let Good := fun i j : Fin n => i ≠ j → ¬ IsUnit (P s(i,j))
  have stable : Stable F := fun _ _ a b => ⟨(b.2 1 (by decide) (by decide) (by decide)).trans a.1,
    (b.2 14 (by decide) (by decide) (by decide)).trans a.2⟩
  have cell : Cell Q e 47 109 22 F (Found Q e) Good := by
    intro z i j l f hi hj _
    have gate : let u := runStepsAt prog 2 z
                u.pc = (if i = j then 109 else 51) ∧ u.st = .running ∧ Keep z u := by
      obtain ⟨a,b⟩ := block49
      by_cases eq : i = j <;>
        simp +decide only [runStepsAt,stepAt,ramNextPc,l.pc,l.st,a,b,hi,hj,Fin.val_inj,
          Nat.reduceAdd,eq,↓reduceIte,Function.update_self,true_and] <;>
        intro r hr <;> simp [show r ≠ 12 by omega]
    have t : Path z (runStepsAt prog 2 z) 2 := ⟨2,le_rfl,rfl⟩
    generalize runStepsAt prog 2 z = u at *
    obtain ⟨pc,st,k⟩ := gate
    split at pc
    next eq =>
      exact ⟨u,t.weaken (by decide),Or.inr ⟨l.move t pc st k,⟨(k 1 (by decide)).trans f.1,(k 14 (by decide)).trans f.2⟩,
        (k 3 (by decide)).trans hi,(k 4 (by decide)).trans hj,fun ne => (ne eq).elim⟩⟩
    next ne =>
      obtain ⟨v,a,b,c,d⟩ := loadWord (l.move t pc st k) 3 4 5 i j orderSites.1 readSites.1
        ((k 3 (by decide)).trans hi) ((k 4 (by decide)).trans hj)
      obtain ⟨r,p,q,w',s'⟩ := probe b oddSites.1
      have fr := (k.trans c).trans q
      have val : v.data 5 = coeffData Q s(i,j) >>> e := by rw [d,Function.update_self]
      rw [val,valShift Q h.lt] at s'
      have odd := isUnit_iff_odd_val (show 1 ≤ w-e from by have := h.lt; omega) (P s(i,j))
      rw [Nat.odd_iff] at odd
      refine ⟨r,(t.chain a).chain p,?_⟩
      split at s'
      next yes =>
        refine Or.inl ⟨s',i,j,ne,(fr 3 (by decide)).trans hi,(fr 4 (by decide)).trans hj,odd.mpr yes,?_⟩
        rw [w' 5 (by decide) (by decide),val]; exact shifted_value h.lt.le Q _
      next no => exact Or.inr ⟨s',⟨(fr 1 (by decide)).trans f.1,(fr 14 (by decide)).trans f.2⟩,(fr 3 (by decide)).trans hi,
        (fr 4 (by decide)).trans hj,fun _ => mt odd.mp no⟩
  obtain ⟨y,t,d⟩ := sweep sweeps.1 stable cell h ⟨rfl,rfl⟩
  refine ⟨y,t,?_⟩
  rcases d with d | ⟨l,f,g⟩
  · exact Or.inl d
  refine Or.inr ⟨l,f.1,f.2,?_⟩
  intro i j ne
  rcases le_total i.val j.val with h | h
  · exact g i j h ne
  · rw [Sym2.eq_swap]; exact g j i h ne.symm

end Dyadic.RamRootFree
