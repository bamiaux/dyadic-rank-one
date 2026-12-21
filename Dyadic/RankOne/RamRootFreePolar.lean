module

public import Dyadic.RankOne.RamRootFreeDerivative

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}
set_option maxRecDepth 4096 in
private theorem block229 :
    prog 229 = .mulD 0 0 1 ∧
    prog 230 = .subD 0 0 7 ∧
    prog 231 = .shlD 0 0 13 ∧
    prog 232 = .shrD 0 0 13 ∧
    prog 233 = .constD 1 0 ∧
    prog 234 = .eqD 12 0 1 ∧
    prog 235 = .cmpLTC 12 12 2 ∧
    prog 236 = .jumpIfC 12 42 := by decide

theorem finish_frame (h : Live Q e 229 x) :
    let y := runStepsAt prog 8 x
    Keep x y ∧ y.data 4 = x.data 4 ∧ y.data 5 = x.data 5 ∧ y.data 6 = x.data 6 := by
  obtain ⟨a,b,c,d,f,g,i,j⟩ := block229
  have lt : x.ctrl 13 < w := h.shift.trans_lt h.lt
  simp +decide only [runStepsAt,stepAt,ramNextPc,h.pc,h.st,a,b,c,d,f,g,i,j,
    ↓reduceIte,Nat.reduceAdd,Function.update_apply,lt]
  split_ifs <;> refine ⟨?_,rfl,rfl,rfl⟩ <;> intro r hr <;> simp [show r ≠ 12 by omega]

structure Polar (P : FormalQuadraticForm n (w-e)) (i j : Fin n) (x : RamState n w) : Prop where
  row : x.ctrl 5 = i.val
  col : x.ctrl 6 = j.val
  a : residue (w-e) (x.data 4) = P s(i,i)
  b : residue (w-e) (x.data 5) = P s(i,j)
  c : residue (w-e) (x.data 6) = P s(j,j)

def PolarOK {m : ℕ} (P : FormalQuadraticForm n m) (i j k l : Fin n) : Prop :=
  (P s(i,j)^2 - 4 * P s(i,i) * P s(j,j)) * P s(k,l) = RootFree.polarRhs P i j s(k,l)

theorem polarCell (h : Live Q e 119 x) (i j k l : Fin n)
    (inv : Polar (activeFormAt Q e h.lt.le) i j x)
    (hk : x.ctrl 3 = k.val) (hl : x.ctrl 4 = l.val) :
    let P := activeFormAt Q e h.lt.le
    ∃ y, Path x y 118 ∧ Keep x y ∧ Polar P i j y ∧
      ((PolarOK P i j k l ∧ Live Q e 237 y) ∨ (¬ PolarOK P i j k l ∧ Live Q e 42 y)) := by
  let P := activeFormAt Q e h.lt.le
  obtain ⟨a,b,c,d⟩ := derivSites
  obtain ⟨x1,t1,l1,k1,v1,f1⟩ := derivative h i k a inv.row hk
  obtain ⟨x2,t2,l2,k2,v2,f2⟩ := derivative l1 i l b
    ((k1 5 (by decide)).trans inv.row) ((k1 4 (by decide)).trans hl)
  have r2 := k1.trans k2
  obtain ⟨x3,t3,l3,k3,v3,f3⟩ := derivative l2 j k c
    ((r2 6 (by decide)).trans inv.col) ((r2 3 (by decide)).trans hk)
  have r3 := r2.trans k3
  obtain ⟨x4,t4,l4,k4,v4,f4⟩ := derivative l3 j l d
    ((r3 6 (by decide)).trans inv.col) ((r3 4 (by decide)).trans hl)
  have r4 := r3.trans k4
  have m3 := (r4 3 (by decide)).trans hk
  have m4 := (r4 4 (by decide)).trans hl
  have vals := polar_residue (Nat.sub_le w e) P i j k l x4 l4.pc l4.st m3 m4
    (by rw [f4 0 (by decide),f3 0 (by decide),f2 0 (by decide)]; exact v1)
    (by rw [f4 1 (by decide),f3 1 (by decide)]; exact v2)
    (by rw [f4 2 (by decide)]; exact v3) v4
    (by rw [f4 4 (by decide),f3 4 (by decide),f2 4 (by decide),f1 4 (by decide)]; exact inv.a)
    (by rw [f4 5 (by decide),f3 5 (by decide),f2 5 (by decide),f1 5 (by decide)]; exact inv.b)
    (by rw [f4 6 (by decide),f3 6 (by decide),f2 6 (by decide),f1 6 (by decide)]; exact inv.c)
  have ar := polar_correct x4 l4.pc l4.st
  simp only [m3,m4,Fin.val_inj] at ar
  dsimp only at vals
  have t5 : Path x4 (runStepsAt prog (if k = l then 16 else 19) x4) 19 :=
    ⟨(if k = l then 16 else 19),by split <;> decide,rfl⟩
  generalize runStepsAt prog (if k = l then 16 else 19) x4 = x5 at *
  obtain ⟨p5,s5,_,_,a5,b5,c5,fr5⟩ := ar
  have k5 : Keep x4 x5 := fun r hr => fr5 r (by omega)
  have r5 := r4.trans k5
  obtain ⟨_,_,_,_,_,_,_,o,_⟩ := orderSites
  obtain ⟨_,_,_,_,_,_,_,r,_⟩ := readSites
  obtain ⟨x6,t6,l6,k6,d6⟩ := loadWord (l4.move t5 p5 s5 k5) 3 4 1 k l o r
    ((r5 3 (by decide)).trans hk) ((r5 4 (by decide)).trans hl)
  have fin := polar_finish x6 l6.pc l6.st l6.one (l6.shift.trans_lt l6.lt)
  have last := finish_frame l6
  have t7 : Path x6 (runStepsAt prog 8 x6) 8 := ⟨8,le_rfl,rfl⟩
  dsimp only at fin last
  generalize runStepsAt prog 8 x6 = y at *
  obtain ⟨k7,a7,b7,c7⟩ := last
  have allK := (r5.trans k6).trans k7
  refine ⟨y,((((((t1.chain t2).chain t3).chain t4).chain t5).chain t6).chain t7),
    allK,⟨(allK 5 (by decide)).trans inv.row,(allK 6 (by decide)).trans inv.col,?_,?_,?_⟩,?_⟩
  · rw [a7,d6,Function.update_of_ne (by decide : (4:Fin 8) ≠ 1),a5,f4 4 (by decide),f3 4 (by decide),f2 4 (by decide),f1 4 (by decide)]; exact inv.a
  · rw [b7,d6,Function.update_of_ne (by decide : (5:Fin 8) ≠ 1),b5,f4 5 (by decide),f3 5 (by decide),f2 5 (by decide),f1 5 (by decide)]; exact inv.b
  · rw [c7,d6,Function.update_of_ne (by decide : (6:Fin 8) ≠ 1),c5,f4 6 (by decide),f3 6 (by decide),f2 6 (by decide),f1 6 (by decide)]; exact inv.c
  · obtain ⟨st,pc⟩ := fin
    have same : ∀ m, m = w-e → (residue m (x6.data 0) * residue m (x6.data 1) =
        residue m (x6.data 7) ↔ PolarOK P i j k l) := by
      intro m hm
      subst m
      simp +decide only [d6, Function.update_apply, ↓reduceIte, vals.1, vals.2,
        shifted_value h.lt.le, PolarOK, P]
    split at pc
    next test => exact Or.inl ⟨(same _ (by rw [l6.shift])).mp test,l6.move t7 pc st k7⟩
    next test => exact Or.inr ⟨mt (same _ (by rw [l6.shift])).mpr test,l6.move t7 pc st k7⟩

end Dyadic.RamRootFree
