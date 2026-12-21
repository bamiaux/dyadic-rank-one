module

public import Dyadic.RankOne.RamRootFreeLoops

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}


structure ScanCode (head inc stop : ℕ) (idx : Fin 16) : Prop where
  check : prog head = .cmpEQC 12 idx 0
  branch : prog (head+1) = .jumpIfC 12 stop
  incr : prog inc = .addC idx idx 2
  back : prog (inc+1) = .jump head
  index : idx = 3 ∨ idx = 4

set_option maxRecDepth 4096 in
theorem scanSites :
    ScanCode 44 111 241 3 ∧
    ScanCode 47 109 111 4 ∧
    ScanCode 114 239 41 3 ∧
    ScanCode 117 237 239 4 ∧
    ScanCode 244 269 42 3 ∧
    ScanCode 272 341 343 3 ∧
    ScanCode 275 339 341 4 ∧
    ScanCode 370 447 42 3 ∧
    ScanCode 450 793 41 3 ∧
    ScanCode 453 791 793 4 := by
  repeat' first | exact Or.inl rfl | exact Or.inr rfl | constructor

variable {head inc stop : ℕ} {idx : Fin 16}

theorem ScanCode.test (code : ScanCode head inc stop idx)
    (x : RamState n w) (hp : x.pc = head) (hs : x.st = .running) :
    let y := runStepsAt prog 2 x
    Segment x y 2 0 ∧ y.st = .running ∧
    y.pc = (if x.ctrl idx = x.ctrl 0 then stop else head+2) ∧
    y.ctrl = Function.update x.ctrl 12 (if x.ctrl idx = x.ctrl 0 then 1 else 0) ∧
    y.data = x.data := by
  obtain ⟨a,b,_⟩ := code
  by_cases h : x.ctrl idx = x.ctrl 0 <;>
    refine ⟨Segment.of_running _ _ _ ?_ ?_,?_⟩ <;>
    simp [stepAt,runStepsAt,loadAddrsAt,hp,hs,h,a,b]

theorem ScanCode.next (code : ScanCode head inc stop idx)
    (x : RamState n w) (hp : x.pc = inc) (hs : x.st = .running)
    (ho : x.ctrl 2 = 1) (hi : x.ctrl idx < n) :
    let y := runStepsAt prog 2 x
    Segment x y 2 0 ∧ y.st = .running ∧ y.pc = head ∧
    y.ctrl = Function.update x.ctrl idx (x.ctrl idx + 1) ∧ y.data = x.data := by
  obtain ⟨_,_,a,b,_⟩ := code
  have bound : x.ctrl idx + 1 < ctrlBound n w := lt_of_le_of_lt hi (n_lt_ctrlBound n w)
  refine ⟨Segment.of_running _ _ _ ?_ ?_,?_⟩ <;>
    simp [stepAt,runStepsAt,loadAddrsAt,hp,hs,ho,bound,a,b]

def AtIndex (x : RamState n w) (idx : Fin 16) (remaining : ℕ) : Prop :=
  x.st = .running ∧ x.ctrl 0 = n ∧ x.ctrl 2 = 1 ∧ x.ctrl idx + remaining = n

/-- Only the cell between the guard and the increment is supplied by the
caller. The guard, increment, back edge and early exit are charged here. -/
theorem ScanCode.loop (code : ScanCode head inc stop idx)
    (I : ℕ → RamState n w → Prop) (Done : RamState n w → Prop) (cost reads : ℕ)
    (cell : ∀ k x, I (k+1) x → AtIndex x idx (k+1) → x.pc = head →
      let u := runStepsAt prog 2 x
      u.pc = head+2 → AtIndex u idx (k+1) →
      ∃ s v, Segment u v s reads ∧ s ≤ cost ∧ (Done v ∨
        (v.pc = inc ∧ AtIndex v idx (k+1) ∧ I k (runStepsAt prog 2 v)))) :
    ∀ k x, I k x → AtIndex x idx k → x.pc = head →
      ∃ t y, Segment x y t (k*reads) ∧ t ≤ k*(cost+4)+2 ∧
        (Done y ∨ (y.pc = stop ∧ AtIndex y idx 0 ∧
          ∃ z, I 0 z ∧ y = runStepsAt prog 2 z)) := by
  intro k
  induction k with
  | zero =>
    rintro x h ⟨s,a,b,c⟩ p
    obtain ⟨seg,st,pc,ctrl,_⟩ := code.test x p s
    rw [Nat.zero_mul]
    refine ⟨2,_,seg,by omega,Or.inr ⟨?_,⟨st,?_,?_,?_⟩,x,h,rfl⟩⟩
    · rw [pc,ite_eq_left (by omega)]
    all_goals rcases code.index with rfl | rfl <;> simp +decide [ctrl,a,b,c]
  | succ k ih =>
    intro x h hx p
    obtain ⟨s,a,b,c⟩ := hx
    obtain ⟨seg,st,pc,ctrl,_⟩ := code.test x p s
    rw [ite_eq_right (by omega)] at pc
    have hu : AtIndex (runStepsAt prog 2 x) idx (k+1) := by
      refine ⟨st,?_,?_,?_⟩
      all_goals rcases code.index with rfl | rfl <;> simp +decide [ctrl,a,b,c]
    obtain ⟨t,v,q,ht,d⟩ := cell k x h ⟨s,a,b,c⟩ p pc hu
    have first := seg.thenRun q
    rw [zero_add] at first
    rw [Nat.succ_mul,Nat.succ_mul]
    rcases d with d | ⟨pv,⟨sv,av,bv,cv⟩,inv⟩
    · exact ⟨_,_,⟨first.run,first.loads.trans (by omega),first.running⟩,by omega,Or.inl d⟩
    obtain ⟨back,st',p',cu,_⟩ := code.next v pv sv bv (by omega)
    have hw : AtIndex (runStepsAt prog 2 v) idx k := by
      refine ⟨st',?_,?_,?_⟩
      all_goals rcases code.index with rfl | rfl <;> simp +decide [cu,av,bv] <;> omega
    obtain ⟨t',y,q',ht',out⟩ := ih _ inv hw p'
    have full := (first.thenRun back).thenRun q'
    rw [add_zero, Nat.add_comm reads] at full
    exact ⟨_,_,full,by omega,out⟩

end Dyadic.RamRootFree
