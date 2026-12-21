module

public import Dyadic.RankOne.RamRootFreeOrRow

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

private theorem retained (hit : Fin n → Bool) (a : Fin n) (k : ℕ) :
    ∀ i (h : i+k=n), diagonalFoldLoop (diagonalFindStep hit) k i h (some a) = some a := by
  induction k with
  | zero => intro i h; rw [diagonalFoldLoop]
  | succ k ih => intro i h; rw [diagonalFoldLoop]; exact ih _ _

theorem firstScan {m start inc found cost : ℕ} (hm : 1 ≤ m)
    (T : FormalQuadraticForm n m) (h : Live Q e start x)
    (init : prog start = .constC 3 0) (code : ScanCode (start+1) inc 42 3)
    {F : RamState n w → Prop} (stable : Stable F) (inv : F x)
    (post : Fin n → RamState n w → Prop)
    (cell : ∀ u (i : Fin n), Live Q e (start+1+2) u → F u → u.ctrl 3 = i.val →
      ∃ v, Path u v cost ∧ (if (T s(i,i)).val % 2 = 1 then Live Q e found v ∧ post i v
        else Live Q e inc v ∧ F v ∧ v.ctrl 3 = i.val)) :
    ∃ y, Path x y (3+n*(cost+4)) ∧
      ((firstOddDiagonalExec? T = none ∧ Live Q e 42 y) ∨
       ∃ i, firstOddDiagonalExec? T = some i ∧ Live Q e found y ∧ post i y) := by
  let hit := fun i : Fin n => decide ((T s(i,i)).val % 2 = 1)
  have aux : ∀ r j (len : j+r=n) z, Live Q e (start+1) z → F z → z.ctrl 3 = j →
      let result := diagonalFoldLoop (diagonalFindStep hit) r j len none
      ∃ y, Path z y (2+r*(cost+4)) ∧ ((result = none ∧ Live Q e 42 y) ∨
        ∃ i, result = some i ∧ Live Q e found y ∧ post i y) := by
    intro r
    induction r with
    | zero =>
      intro j len z l a b
      obtain ⟨y,t,_,_,s⟩ := code.enter l
      rw [ite_eq_left (by omega)] at s
      exact ⟨y,t.weaken (by omega),Or.inl ⟨by rw [diagonalFoldLoop],s⟩⟩
    | succ r ih =>
      intro j len z l a b
      obtain ⟨u,t,f,g,s⟩ := code.enter l
      rw [ite_eq_right (by omega)] at s
      let i : Fin n := ⟨j,by omega⟩
      obtain ⟨v,p,d⟩ := cell u i s (stable a f) ((g 3 (by decide)).trans b)
      dsimp only
      rw [Nat.succ_mul,diagonalFoldLoop]
      split at d
      next yes =>
        refine ⟨v,(t.chain p).weaken (by omega),Or.inr ⟨i,?_,d⟩⟩
        have hhit : diagonalFindStep hit none i = some i := by simp [diagonalFindStep,hit,yes]
        change diagonalFoldLoop _ _ _ _ (diagonalFindStep hit none i) = _
        rw [hhit,retained]
      next no =>
        obtain ⟨lv,fv,cv⟩ := d
        obtain ⟨o,q,fo,lo,io,_⟩ := code.advance lv (cv.trans_lt i.isLt)
        obtain ⟨y,r',out⟩ := ih (j+1) (by omega) o lo (stable fv fo) (by rw [io,cv])
        have miss : diagonalFindStep hit none ⟨j,by omega⟩ = none := by
          change diagonalFindStep hit none i = none
          simp [diagonalFindStep,hit,no]
        rw [miss]
        exact ⟨y,(((t.chain p).chain q).chain r').weaken (by omega),out⟩
  obtain ⟨z,t,l,f,b⟩ := initIndex h init
  obtain ⟨y,p,d⟩ := aux n 0 (by omega) z l (stable inv f) b
  rw [firstOddDiagonalExec_eq,← firstOddDiagonalFast_eq hm,firstOddDiagonalFast?,
    triangleFindDiagonal_eq_diagonalFold]
  exact ⟨y,(t.chain p).weaken (by omega),d⟩

end Dyadic.RamRootFree
