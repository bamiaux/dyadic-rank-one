module

public import Dyadic.RankOne.RamMachine
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-! ## Ghost Newton-entry counter and fetch simulation

`newtonEntriesAt prog t s` counts, over the strict execution prefixes
`0 ≤ i < t`, the states that are running at the coupled-Newton entry
label 71. It is a proof-only ghost quantity (the machine state stores
no counter): a jump landing on 71 contributes nothing for that endpoint,
while a Newton segment starting at 71 counts its first state once. The
counter is additive under trace concatenation, invariant under
fetch-similar program replacement, and transported by the finite-prefix
simulation lemma below. -/

def newtonEntriesAt {n w : ℕ} (prog : ℕ → Instr) : ℕ → RamState n w → ℕ
  | 0, _ => 0
  | t + 1, s =>
      (if s.st = RamStatus.running ∧ s.pc = 71 then 1 else 0) +
        newtonEntriesAt prog t (stepAt prog s)

theorem newtonEntriesAt_succ {n w : ℕ} (prog : ℕ → Instr) (t : ℕ)
    (s : RamState n w) :
    newtonEntriesAt prog (t + 1) s =
      (if s.st = RamStatus.running ∧ s.pc = 71 then 1 else 0) +
        newtonEntriesAt prog t (stepAt prog s) :=
  rfl

theorem newtonEntriesAt_zero_state {n w : ℕ} (prog : ℕ → Instr)
    (s : RamState n w) : newtonEntriesAt prog 0 s = 0 :=
  rfl

theorem newtonEntriesAt_add {n w : ℕ} (prog : ℕ → Instr) (a b : ℕ)
    (s : RamState n w) :
    newtonEntriesAt prog (a + b) s =
      newtonEntriesAt prog a s +
        newtonEntriesAt prog b (runStepsAt prog a s) := by
  induction a generalizing s with
  | zero => simp [newtonEntriesAt, runStepsAt]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 from by omega,
        newtonEntriesAt_succ, newtonEntriesAt_succ, ih, runStepsAt_succ]
      omega

/-! ## General strict-prefix PC observations

The monitor counts actual running states visited before a cut. As with the
Newton counter above, the state carries no event field; this is a ghost view
of the same deterministic `runStepsAt` execution. -/

/-- Number of strict-prefix states that are running at `pc`. The endpoint at
time `t` is excluded, so observations compose without double counting. -/
def runningPcVisitsAt {n w : ℕ} (prog : ℕ → Instr) (pc : ℕ) :
    ℕ → RamState n w → ℕ
  | 0, _ => 0
  | t + 1, s =>
      (if s.st = RamStatus.running ∧ s.pc = pc then 1 else 0) +
        runningPcVisitsAt prog pc t (stepAt prog s)

/-- Finite over-approximation of the PC outcomes of one fetched instruction;
current PC is included for faults and terminal states. -/
def ramPcSuccessors (pc : ℕ) : Instr → Finset ℕ
  | .jump target => {pc, target}
  | .jumpIfC _ target => {pc, pc + 1, target}
  | .haltZ | .haltA | .faultI => {pc}
  | _ => {pc, pc + 1}

theorem stepAt_pc_mem {n w : ℕ} (prog : ℕ → Instr) (s : RamState n w) :
    (stepAt prog s).pc ∈ ramPcSuccessors s.pc (prog s.pc) := by
  cases hst : s.st with
  | running =>
      cases hinst : prog s.pc <;>
        simp only [stepAt, hst, hinst] <;> split_ifs <;>
        simp [ramPcSuccessors, ramNextPc_pc, ramFaultedState_pc]
  | faulted => cases prog s.pc <;> simp [stepAt, hst, ramPcSuccessors]
  | exitZero => cases prog s.pc <;> simp [stepAt, hst, ramPcSuccessors]
  | exitActive => cases prog s.pc <;> simp [stepAt, hst, ramPcSuccessors]

theorem runningPcVisitsAt_succ {n w : ℕ} (prog : ℕ → Instr) (pc t : ℕ)
    (s : RamState n w) :
    runningPcVisitsAt prog pc (t + 1) s =
      (if s.st = RamStatus.running ∧ s.pc = pc then 1 else 0) +
        runningPcVisitsAt prog pc t (stepAt prog s) :=
  rfl

theorem runningPcVisitsAt_add {n w : ℕ} (prog : ℕ → Instr) (pc a b : ℕ)
    (s : RamState n w) :
    runningPcVisitsAt prog pc (a + b) s =
      runningPcVisitsAt prog pc a s +
        runningPcVisitsAt prog pc b (runStepsAt prog a s) := by
  induction a generalizing s with
  | zero => simp [runningPcVisitsAt, runStepsAt]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 from by omega,
        runningPcVisitsAt_succ, runningPcVisitsAt_succ, ih,
        runStepsAt_succ]
      omega

theorem runningPcVisitsAt_zero_state {n w : ℕ} (prog : ℕ → Instr)
    (pc : ℕ) (s : RamState n w) :
    runningPcVisitsAt prog pc 0 s = 0 := rfl

/-- A strict-prefix exclusion for one program counter. This is kept separate
from machine state: it is a ghost fact about the exact `runStepsAt` trace. -/
def runningPcAvoids {n w : ℕ} (prog : ℕ → Instr) (pc steps : ℕ)
    (s : RamState n w) : Prop :=
  ∀ q, q < steps → (runStepsAt prog q s).pc ≠ pc

/-- Strict-prefix PC exclusions compose at a trace cutpoint. -/
theorem runningPcAvoids_add {n w : ℕ} (prog : ℕ → Instr) (pc a b : ℕ)
    (s : RamState n w)
    (hleft : runningPcAvoids prog pc a s)
    (hright : runningPcAvoids prog pc b (runStepsAt prog a s)) :
    runningPcAvoids prog pc (a + b) s := by
  intro q hq
  by_cases hqa : q < a
  · exact hleft q hqa
  · have hdecomp : q = a + (q - a) := by omega
    rw [hdecomp, runStepsAt_add]
    exact hright (q - a) (by omega)

/-- A strict-prefix invariant that excludes a program counter gives a zero
visit count on the same execution trace. -/
theorem runningPcVisitsAt_eq_zero_of_pc_ne {n w : ℕ} (prog : ℕ → Instr)
    (pc : ℕ) : ∀ (t : ℕ) (s : RamState n w),
      (∀ q, q < t → (runStepsAt prog q s).pc ≠ pc) →
      runningPcVisitsAt prog pc t s = 0 := by
  intro t
  induction t with
  | zero => intro s _; rfl
  | succ t ih =>
      intro s hne
      rw [runningPcVisitsAt_succ]
      have hzero : ¬ (s.st = RamStatus.running ∧ s.pc = pc) := by
        intro h
        exact hne 0 (by omega) h.2
      rw [ite_eq_right hzero, zero_add]
      apply ih
      intro q hq
      have h := hne (q + 1) (by omega)
      simpa [runStepsAt_succ] using h

/-- A strict-prefix event count is exactly one when the first state matches
and every state after its successor avoids the observed program counter. -/
theorem runningPcVisitsAt_eq_one_of_pc {n w : ℕ} (prog : ℕ → Instr)
    (pc : ℕ) {t : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = pc)
    (htail : ∀ q, q < t → (runStepsAt prog q (stepAt prog s)).pc ≠ pc) :
    runningPcVisitsAt prog pc (t + 1) s = 1 := by
  rw [runningPcVisitsAt_succ]
  have hfirst : (if s.st = RamStatus.running ∧ s.pc = pc then 1 else 0) = 1 := by
    simp [hrun, hpc]
  rw [hfirst]
  have hzero : runningPcVisitsAt prog pc t (stepAt prog s) = 0 := by
    apply runningPcVisitsAt_eq_zero_of_pc_ne
    exact htail
  simp [hzero]

theorem newtonEntriesAt_eq_zero_of_pc_ne {n w : ℕ} (prog : ℕ → Instr) :
    ∀ (t : ℕ) (s : RamState n w),
      (∀ u, u < t → (runStepsAt prog u s).pc ≠ 71) →
      newtonEntriesAt prog t s = 0 := by
  intro t
  induction t with
  | zero => intro s _; rfl
  | succ t ih =>
      intro s hpc
      rw [newtonEntriesAt_succ]
      have h0 : ¬ (s.st = RamStatus.running ∧ s.pc = 71) := by
        intro hh
        exact hpc 0 (by omega) hh.2
      rw [ite_eq_right h0, zero_add]
      apply ih
      intro u hu
      have e1 : runStepsAt prog u (stepAt prog s) =
          runStepsAt prog (u + 1) s := by
        rw [runStepsAt_succ]
      rw [e1]
      exact hpc (u + 1) (by omega)

theorem newtonEntriesAt_eq_one_of_pc {n w : ℕ} (prog : ℕ → Instr)
    {t : ℕ} {s : RamState n w} (ht : 1 ≤ t)
    (hpc : s.pc = 71) (hrun : s.st = RamStatus.running)
    (hne : ∀ u, u < t → u ≠ 0 → (runStepsAt prog u s).pc ≠ 71) :
    newtonEntriesAt prog t s = 1 := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [newtonEntriesAt_succ, ite_eq_left ⟨hrun, hpc⟩]
  have htail : newtonEntriesAt prog t' (stepAt prog s) = 0 := by
    apply newtonEntriesAt_eq_zero_of_pc_ne
    intro u hu
    have e1 : runStepsAt prog u (stepAt prog s) =
        runStepsAt prog (u + 1) s := by
      rw [runStepsAt_succ]
    rw [e1]
    exact hne (u + 1) (by omega) (by omega)
  rw [htail, add_zero]

theorem stepAt_eq_of_fetch_eq {n w : ℕ} {prog₁ prog₂ : ℕ → Instr}
    {s : RamState n w} (h : prog₁ s.pc = prog₂ s.pc) :
    stepAt prog₁ s = stepAt prog₂ s := by
  unfold stepAt
  rw [h]

theorem stepAt_st_eq_exitActive_iff {n w : ℕ} {prog : ℕ → Instr}
    {s : RamState n w} (hrun : s.st = RamStatus.running) :
    (stepAt prog s).st = RamStatus.exitActive ↔ prog s.pc = .haltA := by
  unfold stepAt
  rw [ite_eq_left hrun]
  cases h : prog s.pc <;> dsimp only [] <;> (try split) <;> (try split) <;>
    simp_all [ramNextPc, ramFaultedState]

theorem stepAt_pc_cases {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    (hrun : s.st = RamStatus.running) :
    (stepAt prog s).pc = s.pc + 1 ∨ (stepAt prog s).pc = s.pc ∨
    (∃ t, prog s.pc = .jump t ∧ (stepAt prog s).pc = t) ∨
    (∃ c t, prog s.pc = .jumpIfC c t ∧ (stepAt prog s).pc = t) := by
  cases h : prog s.pc
  case jump t =>
    exact Or.inr (Or.inr (Or.inl ⟨t, rfl, by rw [stepAt_jump hrun h]⟩))
  case jumpIfC c t =>
    by_cases hc : s.ctrl c ≠ 0
    · exact Or.inr (Or.inr (Or.inr ⟨c, t, rfl, by
        rw [stepAt_jumpIfC hrun h, ite_eq_left hc]⟩))
    · exact Or.inl (by rw [stepAt_jumpIfC hrun h, ite_eq_right hc])
  case haltA =>
    exact Or.inr (Or.inl (by rw [stepAt_haltA hrun h]))
  case haltZ =>
    exact Or.inr (Or.inl (by rw [stepAt_haltZ hrun h]))
  all_goals
    unfold stepAt
    rw [ite_eq_left hrun]
    dsimp only []
    split <;> (try split) <;> (try split) <;> simp_all [ramNextPc, ramFaultedState]

/-- Finite-prefix simulation: if two programs fetch the same instruction
at every visited PC before the cut, the states, load/store traces and
Newton-entry counters agree through the cut. Equality of the fetch at
the cutpoint PC itself is not required. -/
theorem runStepsAt_agree_of_fetch_agree {n w : ℕ} {prog₁ prog₂ : ℕ → Instr} :
    ∀ (t : ℕ) (s : RamState n w),
      (∀ u, u < t →
        prog₁ (runStepsAt prog₁ u s).pc = prog₂ (runStepsAt prog₁ u s).pc) →
      runStepsAt prog₁ t s = runStepsAt prog₂ t s ∧
      loadAddrsAt prog₁ t s = loadAddrsAt prog₂ t s ∧
      storeAddrsAt prog₁ t s = storeAddrsAt prog₂ t s ∧
      newtonEntriesAt prog₁ t s = newtonEntriesAt prog₂ t s := by
  intro t
  induction t with
  | zero =>
      intro s _
      exact ⟨rfl, rfl, rfl, rfl⟩
  | succ t ih =>
      intro s hfetch
      have h0 : prog₁ s.pc = prog₂ s.pc := hfetch 0 (by omega)
      have hstep : stepAt prog₁ s = stepAt prog₂ s :=
        stepAt_eq_of_fetch_eq h0
      have ih' := ih (stepAt prog₁ s) (fun u hu => by
        have e1 : runStepsAt prog₁ u (stepAt prog₁ s) =
            runStepsAt prog₁ (u + 1) s := by
          rw [runStepsAt_succ]
        rw [e1]
        exact hfetch (u + 1) (by omega))
      obtain ⟨hstate, hloads, hstores, hentries⟩ := ih'
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [runStepsAt_succ, runStepsAt_succ, hstate, hstep]
      · rw [loadAddrsAt_succ, loadAddrsAt_succ, hloads, hstep]
        by_cases hrun : s.st = RamStatus.running
        · rw [ite_eq_left hrun, ite_eq_left hrun, h0]
        · rw [ite_eq_right hrun, ite_eq_right hrun]
      · rw [storeAddrsAt_succ, storeAddrsAt_succ, hstores, hstep]
        by_cases hrun : s.st = RamStatus.running
        · rw [ite_eq_left hrun, ite_eq_left hrun, h0]
        · rw [ite_eq_right hrun, ite_eq_right hrun]
      · rw [newtonEntriesAt_succ, newtonEntriesAt_succ, hentries, hstep]

end Dyadic.RankOne
