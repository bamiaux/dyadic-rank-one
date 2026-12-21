module

public import Dyadic.RankOne.RamRootFreeActive

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

def stepBudget (n w : ℕ) := 63 + 125*n + 314*triangular n + 22*Nat.clog 2 w

def verdict (Q : FormalQuadraticForm n w) : RamStatus :=
  if decideRankOne Q then .exitZero else .exitActive

set_option maxRecDepth 4096 in
private theorem halts : prog 41 = .haltZ ∧ prog 42 = .haltA := by decide

private theorem finish (a : Answer (decideRankOne Q = true) x) :
    (stepAt prog x).st = verdict Q := by
  obtain ⟨st,⟨yes,p⟩|⟨no,p⟩⟩ := a
  · rw [stepAt_haltZ st (by rw [p]; exact halts.1),verdict,ite_eq_left yes]
  · rw [stepAt_haltA st (by rw [p]; exact halts.2),verdict,ite_eq_right no]

theorem terminalPath (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w) :
    ∃ y, Path (ramInitState n w (packedInput Q)) y (stepBudget n w) ∧ y.st = verdict Q := by
  obtain ⟨t,z,le,run,_,mem,_,res⟩ := front_correct hn hw Q
  have p : Path (ramInitState n w (packedInput Q)) z
      (18+9*n+6*triangular n+11*Nat.clog 2 w) := ⟨t,le,run⟩
  unfold stepBudget
  split at res
  next => exact ⟨z,p.weaken (by omega),by rw [verdict,ite_eq_left res.2,res.1]⟩
  next ne =>
    obtain ⟨pc,st,m,e,dim,width,one⟩ := res
    have h : Live Q (formContent Q) 43 z :=
      ⟨pc,st,mem,dim,one,e,lt_of_le_of_ne (formContent_le_width Q) ne⟩
    obtain ⟨y,q,a⟩ := activeRun hn hw h width m
    have halt : Path y (stepAt prog y) 1 := ⟨1,le_rfl,rfl⟩
    exact ⟨_,((p.chain q).chain halt).weaken (by omega),finish a⟩

private theorem reads (x : RamState n w) (t : ℕ) : (loadAddrsAt prog t x).length ≤ t := by
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih =>
    rw [loadAddrsAt_succ,List.length_append]
    specialize ih (x := stepAt prog x)
    split <;> try split <;> simp only [List.length_cons,List.length_nil] <;> omega
    simpa using ih.trans (Nat.le_succ t)

/-- First halt of the independent Boolean program. The status encodes a bit,
not a witness. All costs and frame guarantees refer to the same execution. -/
theorem ramRootFree_correct (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w) :
    let init := ramInitState n w (packedInput Q)
    let run := fun k => runStepsAt prog k init
    ∃ t, t ≤ stepBudget n w ∧ t ≤ 502*(n*n+Nat.clog 2 w) ∧
      (run t).st = verdict Q ∧
      ((run t).st = .exitZero ↔ IsFormalRankOne Q) ∧
      ((run t).st = .exitActive ↔ ¬ IsFormalRankOne Q) ∧
      (loadAddrsAt prog t init).length ≤ t ∧ storeAddrsAt prog t init = [] ∧
      ramAuxWords = 25 ∧ (∀ k < t, (run k).st = .running) ∧
      ∀ k ≤ t, CtrlBounded (run k) ∧ (run k).pc ≤ 795 ∧
        ramControlWord (run k) < ctrlBound n w ∧ (run k).input = packedInput Q ∧
        (run k).output = [] ∧ (run k).st ≠ .faulted := by
  intro init run
  obtain ⟨_,⟨u,le,rfl⟩,stop⟩ := terminalPath hn hw Q
  have ex : ∃ t, (run t).st = verdict Q := ⟨u,stop⟩
  let t := Nat.find ex
  have endt : (run t).st = verdict Q := Nat.find_spec ex
  have bound : t ≤ stepBudget n w := (Nat.find_min' ex (m := u) stop).trans le
  have before : ∀ k < t, (run k).st = .running := by
    intro k lt
    by_contra ne
    have eq : run t = run k := by
      change runStepsAt prog t init = _
      rw [← Nat.add_sub_of_le lt.le,runStepsAt_add]
      exact runStepsAt_of_not_running ne _
    exact Nat.find_min ex lt (eq ▸ endt)
  refine ⟨t,bound,?_,endt,?_,?_,reads init t,noStores init t,rfl,before,?_⟩
  · unfold stepBudget at bound
    have := triangular_le_sq n
    have : n ≤ n*n := Nat.le_mul_of_pos_right n hn
    omega
  · rw [endt,← decideRankOne_iff hn hw Q,verdict]
    cases decideRankOne Q <;> simp
  · rw [endt,← decideRankOne_iff hn hw Q,verdict]
    cases decideRankOne Q <;> simp
  · intro k hk
    obtain ⟨a,b,c,d,f,_⟩ := storage (n := n) (packedInput Q) k
    refine ⟨a,b,c,d,f,?_⟩
    rcases hk.eq_or_lt with rfl | lt
    · rw [endt,verdict]; split <;> decide
    · rw [before k lt]; decide

structure FirstTerminalRun (Q : FormalQuadraticForm n w) (t : ℕ)
    (y : RamState n w) : Prop where
  run_eq : runStepsAt prog t (ramInitState n w (packedInput Q)) = y
  positive : 0 < t
  terminal : y.st = verdict Q
  strict_prefix_running : ∀ k < t,
    (runStepsAt prog k (ramInitState n w (packedInput Q))).st = .running

theorem ramRootFree_firstTerminal (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    let init := ramInitState n w (packedInput Q)
    let run := fun k => runStepsAt prog k init
    ∃ t y, FirstTerminalRun Q t y ∧
      t ≤ stepBudget n w ∧ t ≤ 502*(n*n+Nat.clog 2 w) ∧
      (y.st = .exitZero ↔ IsFormalRankOne Q) ∧
      (y.st = .exitActive ↔ ¬ IsFormalRankOne Q) ∧
      (loadAddrsAt prog t init).length ≤ t ∧ storeAddrsAt prog t init = [] ∧
      ramAuxWords = 25 ∧ ∀ k ≤ t, CtrlBounded (run k) ∧ (run k).pc ≤ 795 ∧
        ramControlWord (run k) < ctrlBound n w ∧ (run k).input = packedInput Q ∧
        (run k).output = [] ∧ (run k).st ≠ .faulted := by
  obtain ⟨t, hbound, hsteps, hend, hzero, hactive, hloads, hstores, hwords,
    hprefix, hsafety⟩ := ramRootFree_correct hn hw Q
  let init := ramInitState n w (packedInput Q)
  let run := fun k => runStepsAt prog k init
  let y := run t
  have hend' : y.st = verdict Q := by simpa [y] using hend
  have hprefix' : ∀ k < t, (runStepsAt prog k init).st = .running := by
    simpa [run, init] using hprefix
  have hpos : 0 < t := by
    by_contra hnpos
    have ht : t = 0 := by omega
    subst t
    have hz : init.st = verdict Q := by simpa [y, run, init, runStepsAt] using hend
    have hinit : init.st = .running := rfl
    rw [hinit] at hz
    have hv : verdict Q ≠ .running := by
      unfold verdict
      split <;> decide
    exact hv hz.symm
  have hzero' : y.st = .exitZero ↔ IsFormalRankOne Q := by
    simpa [y] using hzero
  have hactive' : y.st = .exitActive ↔ ¬ IsFormalRankOne Q := by
    simpa [y] using hactive
  have hsafety' : ∀ k ≤ t, CtrlBounded (run k) ∧ (run k).pc ≤ 795 ∧
      ramControlWord (run k) < ctrlBound n w ∧ (run k).input = packedInput Q ∧
      (run k).output = [] ∧ (run k).st ≠ .faulted := by
    simpa [run, init] using hsafety
  exact ⟨t, y, ⟨⟨by rfl, hpos, hend', hprefix'⟩, hbound, hsteps, hzero',
    hactive', hloads, hstores, hwords, hsafety'⟩⟩

theorem firstTerminalRun_unique (Q : FormalQuadraticForm n w)
    {t₁ t₂ : ℕ} {y₁ y₂ : RamState n w}
    (h₁ : FirstTerminalRun Q t₁ y₁) (h₂ : FirstTerminalRun Q t₂ y₂) :
    t₁ = t₂ ∧ y₁ = y₂ := by
  have htime : t₁ = t₂ := by
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · have hrun := h₂.strict_prefix_running t₁ hlt
      rw [h₁.run_eq, h₁.terminal] at hrun
      have hnot : verdict Q ≠ .running := by
        unfold verdict
        split <;> decide
      exact (hnot hrun).elim
    · exact heq
    · have hrun := h₁.strict_prefix_running t₂ hgt
      rw [h₂.run_eq, h₂.terminal] at hrun
      have hnot : verdict Q ≠ .running := by
        unfold verdict
        split <;> decide
      exact (hnot hrun).elim
  refine ⟨htime, ?_⟩
  subst t₂
  calc
    y₁ = runStepsAt prog t₁ (ramInitState n w (packedInput Q)) := h₁.run_eq.symm
    _ = y₂ := h₂.run_eq

theorem firstTerminalRun_absorbs (Q : FormalQuadraticForm n w)
    {t : ℕ} {y : RamState n w} (h : FirstTerminalRun Q t y) (k : ℕ) :
    runStepsAt prog (t + k) (ramInitState n w (packedInput Q)) = y := by
  rw [runStepsAt_add, h.run_eq]
  have hnot : y.st ≠ .running := by
    rw [h.terminal]
    unfold verdict
    split <;> decide
  exact runStepsAt_of_not_running hnot k
end Dyadic.RamRootFree
