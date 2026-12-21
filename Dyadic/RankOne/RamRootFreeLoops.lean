module

public import Dyadic.RankOne.RamRootFreePivot

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}


/-- Sequential composition with an invariant and a decreasing iteration budget.
The exit may be an early reject. Costs charge only the executed prefix. -/
theorem boundedLoop (I : ℕ → RamState n w → Prop) (Done : RamState n w → Prop)
    (step read exit extra : ℕ)
    (body : ∀ k x, I k x →
      (∃ t y, Segment x y t extra ∧ t ≤ exit ∧ Done y) ∨
      (∃ j t y, j < k ∧ Segment x y t read ∧ t ≤ step ∧ I j y)) :
    ∀ k x, I k x → ∃ t y, Segment x y t (k*read+extra) ∧ t ≤ k*step+exit ∧ Done y := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hx
    rcases body k x hx with ⟨t,y,h,ht,d⟩ | ⟨j,t,y,hj,h,ht,i⟩
    · exact ⟨t,y,⟨h.run,h.loads.trans (by omega),h.running⟩,by omega,d⟩
    obtain ⟨s,z,g,hs,d⟩ := ih j hj y i
    have q := h.thenRun g
    have a := Nat.mul_le_mul_right read (show j+1 ≤ k from hj)
    have b := Nat.mul_le_mul_right step (show j+1 ≤ k from hj)
    rw [Nat.succ_mul] at a b
    exact ⟨t+s,z,⟨q.run,q.loads.trans (by omega),q.running⟩,by omega,d⟩

/-- Count a triangular traversal by charging each row once and each cell once. -/
theorem triangleLoop (I : ℕ → RamState n w → Prop) (Done : RamState n w → Prop)
    (row cell reads : ℕ)
    (body : ∀ k x, I (k+1) x → ∃ t y, Segment x y t ((k+1)*reads) ∧
      t ≤ row+(k+1)*cell ∧ (I k y ∨ Done y)) :
    ∀ k x, I k x → ∃ t y, Segment x y t (triangular k*reads) ∧
      t ≤ k*row+triangular k*cell ∧ (I 0 y ∨ Done y) := by
  intro k
  induction k with
  | zero =>
    intro x h
    exact ⟨0,x,⟨rfl,Nat.zero_le _,by simp⟩,Nat.zero_le _,Or.inl h⟩
  | succ k ih =>
    intro x h
    rw [triangular_succ, Nat.add_mul (triangular k) _ reads, Nat.add_mul (triangular k) _ cell, Nat.succ_mul k row]
    obtain ⟨t,y,a,b,h'⟩ := body k x h
    rcases h' with c | c
    · obtain ⟨s,z,d,e,f⟩ := ih y c
      exact ⟨t+s,z,by rw [Nat.add_comm (triangular k*reads)]; exact a.thenRun d,by omega,f⟩
    · exact ⟨t,y,⟨a.run,a.loads.trans (by omega),a.running⟩,by omega,Or.inr c⟩

end Dyadic.RamRootFree
