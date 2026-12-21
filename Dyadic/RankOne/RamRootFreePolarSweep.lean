module

public import Dyadic.RankOne.RamRootFreeSweep

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

def Answer (yes : Prop) (x : RamState n w) : Prop :=
  x.st = .running ∧ ((yes ∧ x.pc = 41) ∨ (¬yes ∧ x.pc = 42))

theorem Answer.congr {P R : Prop} (h : Answer P x) (eq : P ↔ R) : Answer R x := by
  rwa [← propext eq]

theorem polarSweep (h : Live Q e 113 x) (i j : Fin n)
    (inv : Polar (activeFormAt Q e h.lt.le) i j x) :
    let P := activeFormAt Q e h.lt.le
    ∃ y, Path x y (3+n*7+triangular n*122) ∧
      Answer (∀ k l : Fin n, k.val ≤ l.val → PolarOK P i j k l) y := by
  let P := activeFormAt Q e h.lt.le
  let ok := ∀ k l : Fin n, k.val ≤ l.val → PolarOK P i j k l
  let F : RamState n w → Prop := Polar P i j
  have stable : Stable F := by
    intro u v a b
    obtain ⟨d,c⟩ := b
    exact ⟨(c 5 (by decide) (by decide) (by decide)).trans a.row,
      (c 6 (by decide) (by decide) (by decide)).trans a.col,
      by rw [d]; exact a.a,by rw [d]; exact a.b,by rw [d]; exact a.c⟩
  have body : Cell Q e 117 237 118 F (Answer ok) (PolarOK P i j) := by
    intro u k l hu a hk hl le
    obtain ⟨v,t,f,b,d⟩ := polarCell hu i j k l a hk hl
    refine ⟨v,t,?_⟩
    rcases d with ⟨yes,p⟩ | ⟨no,p⟩
    · exact Or.inr ⟨p,b,(f 3 (by decide)).trans hk,(f 4 (by decide)).trans hl,yes⟩
    · exact Or.inl ⟨p.st,Or.inr ⟨fun g => no (g k l le),p.pc⟩⟩
  obtain ⟨y,t,d⟩ := sweep sweeps.2.1 stable body h inv
  refine ⟨y,t,?_⟩
  rcases d with d | ⟨l,_,g⟩
  · exact d
  exact ⟨l.st,Or.inl ⟨g,l.pc⟩⟩

theorem crossSpec {m : ℕ} (hm : 1 ≤ m) (P : FormalQuadraticForm n m)
    (i j : Fin n) (hij : i ≠ j) (hb : IsUnit (P s(i,j))) :
    IsFormalRankOne P ↔ ¬ ((P s(i,i)).val % 2 = 1 ∧ (P s(j,j)).val % 2 = 1) ∧
      ∀ k l : Fin n, k.val ≤ l.val → PolarOK P i j k l := by
  rw [← RootFree.crossTest_iff hm P i j hij hb]
  simp only [RootFree.crossTest,RootFree.same,Bool.and_eq_true,decide_eq_true_eq,
    triangleFold_all_iff,Pi.smul_apply,smul_eq_mul,PolarOK]
  simp only [eq_comm]

end Dyadic.RamRootFree
