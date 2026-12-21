module

public import Dyadic.RankOne.RamProgramEF
public import Dyadic.RankOne.RamLinked
public import Dyadic.RankOne.RamSolverContent
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

open Dyadic.RamFinish Dyadic.RamSolverContent

/-! ## Final-program composition: zero-form terminal path

This module extends the content trace to the final fetch
function. The zero-form case terminates inside the content program, so it is transported
through the linked and final programs by finite-prefix fetch simulation.
The active candidate path is handled by the later checker/emitter contracts.
-/

/-- Below the last label of the content program, the final solver fetch agrees with the content-to-parameter
linked fetch. The checker and emitter entries are outside this range. -/
theorem solverInstrAt_eq_linked_of_pc_lt {pc : ℕ} (hpc : pc < ramProgLen) :
    solverInstrAt pc = linkedInstrAt2 pc := by
  have hpc71 : pc < 71 := by simpa [ramProgLen] using hpc
  have h496 : pc ≠ 496 := by omega
  have h498 : pc ≠ 498 := by omega
  have h760 : ¬ 760 ≤ pc := by omega
  simp [solverInstrAt, h496, h498, h760]

/-- The zero-form execution is a genuine terminal run of the final uniform
solver program. It retains the exact content reads, zero output stores,
canonical result and all-prefix safety; no active halt or Newton entry is
reached. -/
theorem ramSolver_zero_case {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) (hzero : formContent Q = w) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 21 + 18 * n + 6 * triangular n + 11 * Nat.clog 2 w ∧
      runStepsAt solverInstrAt steps (ramInitState n w (packedInput Q)) = y ∧
      y.pc = pcZeroDone ∧ y.st = RamStatus.exitZero ∧
      y.output = zeroScalarPairs n w ∧ y.input = packedInput Q ∧
      loadAddrsAt solverInstrAt steps (ramInitState n w (packedInput Q)) =
        List.range (triangular n) ∧
      storeAddrsAt solverInstrAt steps (ramInitState n w (packedInput Q)) =
        List.range (2 * n) ∧
      orderedResultMap (factorRankOne? hn hw Q) =
        some (orderedPairs (canonicalFirstBasis n w) 0) ∧
      newtonEntriesAt solverInstrAt steps (ramInitState n w (packedInput Q)) = 0 ∧
      ∀ q, q ≤ steps →
        PcBounded (runStepsAt solverInstrAt q (ramInitState n w (packedInput Q))) ∧
        CtrlBounded (runStepsAt solverInstrAt q (ramInitState n w (packedInput Q))) ∧
        ramControlWord (runStepsAt solverInstrAt q (ramInitState n w (packedInput Q))) <
          ctrlBound n w ∧
        (runStepsAt solverInstrAt q (ramInitState n w (packedInput Q))).input =
          packedInput Q ∧
        (runStepsAt solverInstrAt q (ramInitState n w (packedInput Q))).st ≠
          RamStatus.faulted ∧
        ((runStepsAt solverInstrAt q (ramInitState n w (packedInput Q))).st =
          RamStatus.running ∨ q = steps) := by
  let init := ramInitState n w (packedInput Q)
  obtain ⟨steps, y, hfin, hbound, h45, hloads, hyE, hyterm,
    hzeroResult, _, hsafety⟩ := ramContent_trace_safe hn hw Q
  obtain ⟨hyst, hyout, hstores, hresult⟩ := hzeroResult hzero
  have hstepsPos : 0 < steps := by
    by_contra hpos
    have hsteps0 : steps = 0 := by omega
    subst steps
    rw [runStepsAt_zero] at hfin
    rw [← hfin] at hyst
    simp [ramInitState] at hyst
  have hrun : ∀ q, q < steps →
      (runStepsAt ramInstrAt q init).st = RamStatus.running := by
    intro q hq
    obtain ⟨_, _, _, _, _, hstatus⟩ := hsafety q (by omega)
    rcases hstatus with hrun | hqeq
    · exact hrun
    · omega
  have hpc : ∀ q, q ≤ steps →
      (runStepsAt ramInstrAt q init).pc < ramProgLen := by
    intro q hq
    exact (hsafety q hq).1
  have hlast : stepAt ramInstrAt
      (runStepsAt ramInstrAt (steps - 1) init) = y := by
    have hstepsEq : steps - 1 + 1 = steps := by omega
    rw [← hstepsEq, runStepsAt_succ'] at hfin
    exact hfin
  have hprevRun : (runStepsAt ramInstrAt (steps - 1) init).st =
      RamStatus.running := hrun (steps - 1) (by omega)
  have hhalt : ramInstrAt (runStepsAt ramInstrAt (steps - 1) init).pc =
      .haltZ := by
    apply (stepAt_st_eq_exitZero_iff hprevRun).mp
    rw [hlast]
    exact hyst
  have hprevZero : (runStepsAt ramInstrAt (steps - 1) init).pc = pcZeroDone :=
    ramInstrAt_eq_pcZeroDone_of_haltZ
      (hpc (steps - 1) (by omega)) hhalt
  have hyPc : y.pc = pcZeroDone := by
    rw [stepAt_haltZ hprevRun hhalt] at hlast
    have hp := congrArg RamState.pc hlast
    have hp' : (runStepsAt ramInstrAt (steps - 1) init).pc = y.pc := by
      simpa using hp
    exact hp'.symm.trans hprevZero
  have hnot40 : ∀ q, q < steps →
      (runStepsAt ramInstrAt q init).pc ≠ pcActiveHalt := by
    intro q hq
    exact pc_ne_activeHalt_of_running (prog := ramInstrAt) (by rfl)
      hrun hfin (Or.inr hyst) q hq
  have hfetch1 : ∀ q, q < steps →
      ramInstrAt (runStepsAt ramInstrAt q init).pc =
        linkedInstrAt2 (runStepsAt ramInstrAt q init).pc := by
    intro q hq
    let z := runStepsAt ramInstrAt q init
    calc
      ramInstrAt z.pc = ramInstrAt2 z.pc :=
        (ramInstrAt2_of_lt (by simpa [z] using hpc q (by omega))).symm
      _ = linkedInstrAt2 z.pc :=
        (linkedInstrAt2_of_ne (by simpa [z] using hnot40 q hq)).symm
  have hstate1 : ∀ q, q ≤ steps →
      runStepsAt ramInstrAt q init = runStepsAt linkedInstrAt2 q init := by
    intro q hq
    exact (runStepsAt_agree_of_fetch_agree (prog₁ := ramInstrAt)
      (prog₂ := linkedInstrAt2) q init
      (fun u hu => hfetch1 u (by omega))).1
  have hfetch2 : ∀ q, q < steps →
      linkedInstrAt2 (runStepsAt linkedInstrAt2 q init).pc =
        solverInstrAt (runStepsAt linkedInstrAt2 q init).pc := by
    intro q hq
    have hstates := hstate1 q (by omega)
    rw [← hstates]
    exact (solverInstrAt_eq_linked_of_pc_lt (hpc q (by omega))).symm
  have hstate2 : ∀ q, q ≤ steps →
      runStepsAt linkedInstrAt2 q init = runStepsAt solverInstrAt q init := by
    intro q hq
    exact (runStepsAt_agree_of_fetch_agree (prog₁ := linkedInstrAt2)
      (prog₂ := solverInstrAt) q init
      (fun u hu => hfetch2 u (by omega))).1
  have hloadsFinal : loadAddrsAt solverInstrAt steps init =
      List.range (triangular n) := by
    calc
      loadAddrsAt solverInstrAt steps init =
          loadAddrsAt linkedInstrAt2 steps init :=
        (runStepsAt_agree_of_fetch_agree (prog₁ := linkedInstrAt2)
          (prog₂ := solverInstrAt) steps init
          (fun u hu => hfetch2 u hu)).2.1.symm
      _ = loadAddrsAt ramInstrAt steps init :=
        (runStepsAt_agree_of_fetch_agree (prog₁ := ramInstrAt)
          (prog₂ := linkedInstrAt2) steps init
          (fun u hu => hfetch1 u hu)).2.1.symm
      _ = List.range (triangular n) := hloads
  have hstoresFinal : storeAddrsAt solverInstrAt steps init = List.range (2 * n) := by
    calc
      storeAddrsAt solverInstrAt steps init =
          storeAddrsAt linkedInstrAt2 steps init :=
        (runStepsAt_agree_of_fetch_agree (prog₁ := linkedInstrAt2)
          (prog₂ := solverInstrAt) steps init
          (fun u hu => hfetch2 u hu)).2.2.1.symm
      _ = storeAddrsAt ramInstrAt steps init :=
        (runStepsAt_agree_of_fetch_agree (prog₁ := ramInstrAt)
          (prog₂ := linkedInstrAt2) steps init
          (fun u hu => hfetch1 u hu)).2.2.1.symm
      _ = List.range (2 * n) := hstores
  have hnewtonRam : newtonEntriesAt ramInstrAt steps init = 0 := by
    apply newtonEntriesAt_eq_zero_of_pc_ne
    intro q hq
    have hqpc := hpc q (by omega)
    have hqpc71 : (runStepsAt ramInstrAt q init).pc < 71 := by
      simpa [ramProgLen] using hqpc
    omega
  have hsim1 := runStepsAt_agree_of_fetch_agree (prog₁ := ramInstrAt)
    (prog₂ := linkedInstrAt2) steps init hfetch1
  have hsim2 := runStepsAt_agree_of_fetch_agree (prog₁ := linkedInstrAt2)
    (prog₂ := solverInstrAt) steps init hfetch2
  have hnewton : newtonEntriesAt solverInstrAt steps init = 0 := by
    calc
      newtonEntriesAt solverInstrAt steps init =
          newtonEntriesAt linkedInstrAt2 steps init := hsim2.2.2.2.symm
      _ = newtonEntriesAt ramInstrAt steps init := hsim1.2.2.2.symm
      _ = 0 := hnewtonRam
  refine ⟨steps, y, hbound, ?_, ?_, hyst, hyout, ?_, hloadsFinal,
    hstoresFinal, hresult, hnewton, ?_⟩
  · calc
      runStepsAt solverInstrAt steps init = runStepsAt linkedInstrAt2 steps init :=
        (hstate2 steps (Nat.le_refl _)).symm
      _ = runStepsAt ramInstrAt steps init := (hstate1 steps (Nat.le_refl _)).symm
      _ = y := hfin
  · exact hyPc
  · have hstates : runStepsAt ramInstrAt steps init =
        runStepsAt solverInstrAt steps init :=
      (hstate1 steps (Nat.le_refl _)).trans (hstate2 steps (Nat.le_refl _))
    have hYFinal : y = runStepsAt solverInstrAt steps init := hfin.symm.trans hstates
    rw [hYFinal]
    rw [← hstates]
    exact (hsafety steps (Nat.le_refl _)).2.2.2.1
  · intro q hq
    have hram := hsafety q hq
    have hstates : runStepsAt ramInstrAt q init =
        runStepsAt solverInstrAt q init := (hstate1 q hq).trans (hstate2 q hq)
    rw [← hstates]
    exact hram

/-- The successful parameter cutpoint continues by executing the real
496→760 jump. It preserves all payload fields and performs no load, store or
Newton entry on this one-step handoff. -/
theorem ramSolver_candidate_handoff {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 496) :
    let s' : RamState n w := {s with pc := pcCheckerEntry}
    runStepsAt solverInstrAt 1 s = s' ∧
      s'.st = RamStatus.running ∧
      (CtrlBounded s → CtrlBounded s') ∧
      loadAddrsAt solverInstrAt 1 s = [] ∧
      storeAddrsAt solverInstrAt 1 s = [] ∧
      newtonEntriesAt solverInstrAt 1 s = 0 := by
  let s' : RamState n w := {s with pc := pcCheckerEntry}
  have hfetch : solverInstrAt s.pc = .jump pcCheckerEntry := by
    rw [hpc]
    exact solverInstrAt_496
  have hstep : stepAt solverInstrAt s = {s with pc := pcCheckerEntry} :=
    stepAt_jump hrun hfetch
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [runStepsAt, hstep]
  · simpa
  · intro hs
    exact hs
  · simp [loadAddrsAt, hrun, hfetch]
  · simp [storeAddrsAt, hrun, hfetch]
  · simp [newtonEntriesAt, hrun, hpc]

private theorem paramExit_pc496_of_some {n w e : ℕ}
    {Q : FormalQuadraticForm n w} {he : e ≤ w} {s : RamState n w}
    (hparam : ParamExit Q he s)
    (hparams : computeParamsAt Q e he ≠ none) : s.pc = 496 := by
  rcases hparam.hdisj with hcross | hdiagZero | hsquare | hnone
  · rcases hcross with ⟨_, _, _, _, _, hrest⟩
    exact hrest.1
  · rcases hdiagZero with ⟨_, _, _, hrest⟩
    exact hrest.1
  · rcases hsquare with ⟨_, _, _, _, _, _, _, hrest⟩
    exact hrest.1
  · exact (hparams hnone.1).elim

/-- A successful parameter result enters the actual checker block in one
charged instruction. The register file, input and output are retained exactly,
so the branch payload established by `ParamExit` is available at PC 760. -/
theorem ramSolver_candidate_entry {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) {s : RamState n w}
    (hparam : ParamExit Q he s)
    (hparams : computeParamsAt Q e he ≠ none) :
    let s' : RamState n w := {s with pc := pcCheckerEntry}
    runStepsAt solverInstrAt 1 s = s' ∧
      s'.pc = pcCheckerEntry ∧ s'.st = RamStatus.running ∧
      CtrlBounded s' ∧ s'.data = s.data ∧ s'.ctrl = s.ctrl ∧
      s'.input = s.input ∧ s'.output = s.output ∧
      loadAddrsAt solverInstrAt 1 s = [] ∧
      storeAddrsAt solverInstrAt 1 s = [] ∧
      newtonEntriesAt solverInstrAt 1 s = 0 := by
  let s' : RamState n w := {s with pc := pcCheckerEntry}
  have hpc := paramExit_pc496_of_some hparam hparams
  rcases ramSolver_candidate_handoff hparam.hst hpc with
    ⟨hstep, hst, hbd, hloads, hstores, hnewton⟩
  have hbd' := hbd hparam.hbd
  refine ⟨?_, ?_, hst, hbd', ?_, ?_, ?_, ?_, hloads, hstores, hnewton⟩
  · simpa using hstep
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem solverInstrAt_eq_linked_of_pc_lt760 {pc : ℕ}
    (hpc : pc < 760) (h496 : pc ≠ 496) (h498 : pc ≠ 498) :
    solverInstrAt pc = linkedInstrAt2 pc := by
  have h760 : ¬ 760 ≤ pc := by omega
  simp [solverInstrAt, h496, h498, h760]

private theorem linkedInstrAt2_jumpTarget_lt {pc : ℕ}
    (hpc : pc < progLen2) :
    (match linkedInstrAt2 pc with
      | .jump t => t
      | .jumpIfC _ t => t
      | _ => 0) < progLen2 := by
  by_cases h40 : pc = pcActiveHalt
  · rw [h40, linkedInstrAt2_activeHalt]
    decide
  · rw [linkedInstrAt2_of_ne h40]
    exact ramInstrAt2_jumpTarget_lt pc hpc

private theorem linkedInstrAt2_496_fault : linkedInstrAt2 496 = .faultI := by
  rw [linkedInstrAt2_of_ne (by decide : 496 ≠ pcActiveHalt),
    ramInstrAt2_of_ge (by decide : ramProgLen ≤ 496)]
  rfl

private theorem linkedInstrAt2_498_halt : linkedInstrAt2 498 = .haltA := by
  rw [linkedInstrAt2_of_ne (by decide : 498 ≠ pcActiveHalt),
    ramInstrAt2_of_ge (by decide : ramProgLen ≤ 498)]
  rfl

private theorem linkedInstrAt2_step_pc_lt {n w : ℕ}
    {s : RamState n w} (hrun : s.st = RamStatus.running)
    (hpc : s.pc < progLen2) :
    (stepAt linkedInstrAt2 s).pc < progLen2 := by
  have hlen : progLen2 = 760 := rfl
  rcases stepAt_pc_cases hrun with hnext | hsame | ⟨t, hfetch, htarget⟩ |
    ⟨c, t, hfetch, htarget⟩
  · by_cases hlast : s.pc = progLen2 - 1
    · have hlastPc : s.pc = 759 := by simpa [progLen2] using hlast
      have hbad : linkedInstrAt2 s.pc = .faultI := by
        rw [hlastPc, linkedInstrAt2_of_ne (by decide : 759 ≠ pcActiveHalt)]
        simpa [progLen2] using ramInstrAt2_last
      have hstep := congrArg RamState.pc (by
        simp [stepAt, hrun, hbad] :
          stepAt linkedInstrAt2 s = ramFaultedState s)
      rw [hnext] at hstep
      simp [ramFaultedState] at hstep
    · have hpc' : s.pc + 1 < progLen2 := by omega
      rw [hnext]
      exact hpc'
  · rw [hsame]
    exact hpc
  · rw [htarget]
    have ht := linkedInstrAt2_jumpTarget_lt hpc
    rw [hfetch] at ht
    exact ht
  · rw [htarget]
    have ht := linkedInstrAt2_jumpTarget_lt hpc
    rw [hfetch] at ht
    exact ht

theorem linkedInstrAt2_run_pc_lt {n w : ℕ} :
    ∀ (t : ℕ) (s : RamState n w), s.pc < progLen2 →
      (runStepsAt linkedInstrAt2 t s).pc < progLen2 := by
  intro t
  induction t with
  | zero => intro s hs; exact hs
  | succ t ih =>
      intro s hs
      rw [runStepsAt_succ]
      by_cases hrun : s.st = RamStatus.running
      · exact ih (stepAt linkedInstrAt2 s) (linkedInstrAt2_step_pc_lt hrun hs)
      · rw [stepAt_of_not_running hrun]
        exact ih s hs

private theorem runCtrlBounded_of_prefix {n w : ℕ}
    (prog : ℕ → Instr) (t : ℕ) (s : RamState n w)
    (hstart : CtrlBounded s)
    (hrun : ∀ q, q < t → (runStepsAt prog q s).st = RamStatus.running) :
    ∀ q, q ≤ t → CtrlBounded (runStepsAt prog q s) := by
  intro q
  induction q with
  | zero =>
      intro _
      simpa [runStepsAt] using hstart
  | succ q ih =>
      intro hq
      rw [runStepsAt_succ']
      exact stepAt_ctrlBounded (ih (by omega)) (hrun q (by omega))

theorem linked_prefix_avoids_496_498 {n w : ℕ}
    {steps : ℕ} {init y : RamState n w}
    (hfin : runStepsAt linkedInstrAt2 steps init = y)
    (hrun : ∀ q, q < steps →
      (runStepsAt linkedInstrAt2 q init).st = RamStatus.running)
    (hyRun : y.st = RamStatus.running) :
    ∀ q, q < steps →
      (runStepsAt linkedInstrAt2 q init).pc ≠ 496 ∧
      (runStepsAt linkedInstrAt2 q init).pc ≠ 498 := by
  have h496 := linkedInstrAt2_496_fault
  have h498 := linkedInstrAt2_498_halt
  intro q hq
  let z := runStepsAt linkedInstrAt2 q init
  have hzRun : z.st = RamStatus.running := hrun q hq
  have hzNextRun : (runStepsAt linkedInstrAt2 (q + 1) init).st =
      RamStatus.running := by
    by_cases hnext : q + 1 < steps
    · exact hrun (q + 1) hnext
    · have hEq : q + 1 = steps := by omega
      rw [hEq, hfin]
      exact hyRun
  have hstep : stepAt linkedInstrAt2 z =
      runStepsAt linkedInstrAt2 (q + 1) init := by
    dsimp [z]
    rw [runStepsAt_succ']
  constructor
  · intro hpc
    have hfetch : linkedInstrAt2 z.pc = .faultI := by rw [hpc]; exact h496
    have hfault : (stepAt linkedInstrAt2 z).st = RamStatus.faulted := by
      simp [stepAt, hzRun, hfetch]
    have hrunNext : (stepAt linkedInstrAt2 z).st = RamStatus.running := by
      rw [hstep]
      exact hzNextRun
    rw [hfault] at hrunNext
    cases hrunNext
  · intro hpc
    have hfetch : linkedInstrAt2 z.pc = .haltA := by rw [hpc]; exact h498
    have hexit : (stepAt linkedInstrAt2 z).st = RamStatus.exitActive :=
      (stepAt_st_eq_exitActive_iff hzRun).2 hfetch
    have hrunNext : (stepAt linkedInstrAt2 z).st = RamStatus.running := by
      rw [hstep]
      exact hzNextRun
    rw [hexit] at hrunNext
    cases hrunNext

private theorem paramExit_pc498_of_none {n w e : ℕ}
    {Q : FormalQuadraticForm n w} {y : RamState n w} {he : e ≤ w}
    (hparam : ParamExit Q he y)
    (hparams : computeParamsAt Q e he = none) : y.pc = 498 := by
  rcases hparam.hdisj with hcross | hdiagZero | hsquare | hnone
  · rcases hcross with ⟨_, _, _, _, hsome, hrest⟩
    rw [hparams] at hsome
    cases hsome
  · rcases hdiagZero with ⟨_, _, hsome, hrest⟩
    rw [hparams] at hsome
    cases hsome
  · rcases hsquare with ⟨_, _, _, _, _, _, hsome, hrest⟩
    rw [hparams] at hsome
    cases hsome
  · exact hnone.2.1

/-- Parameter-selection rejection at 498 is a real one-instruction terminal
suffix of the linked run. The same execution has no writes, preserves the
packed input, retains at most two Newton entries, and computes the exact
negative result. The linked prefix excludes 496/498; only the endpoint fetch
at 498 is replaced by the final charged `haltZ`. -/
theorem ramSolver_parameter_reject_498 {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    (hcontent : formContent Q ≠ w)
    (steps : ℕ) (y : RamState n w)
    (hbound : steps ≤ 2021 + 1018 * n + 506 * triangular n +
      511 * Nat.clog 2 w)
    (hfin : runStepsAt linkedInstrAt2 steps
      (ramInitState n w (packedInput Q)) = y)
    (hrun : ∀ q, q < steps →
      (runStepsAt linkedInstrAt2 q (ramInitState n w (packedInput Q))).st =
        RamStatus.running)
    (L : List ℕ)
    (hloads : loadAddrsAt linkedInstrAt2 steps
      (ramInitState n w (packedInput Q)) = L)
    (hstores : storeAddrsAt linkedInstrAt2 steps
      (ramInitState n w (packedInput Q)) = [])
    (hnewton : newtonEntriesAt linkedInstrAt2 steps
      (ramInitState n w (packedInput Q)) ≤ 2)
    (hparam : ParamExit Q (formContent_le_width Q) y)
    (hparams : computeParamsAt Q (formContent Q)
      (formContent_le_width Q) = none) :
    ∃ (final : RamState n w),
      runStepsAt solverInstrAt (steps + 1)
        (ramInitState n w (packedInput Q)) = final ∧
      final.pc = 498 ∧ final.st = RamStatus.exitZero ∧ final.output = [] ∧
      final.input = packedInput Q ∧
      loadAddrsAt solverInstrAt (steps + 1)
        (ramInitState n w (packedInput Q)) = L ∧
      storeAddrsAt solverInstrAt (steps + 1)
        (ramInitState n w (packedInput Q)) = [] ∧
      newtonEntriesAt solverInstrAt (steps + 1)
        (ramInitState n w (packedInput Q)) ≤ 2 ∧
      factorRankOne? hn hw Q = none ∧
      steps + 1 ≤ 2022 + 1018 * n + 506 * triangular n +
        511 * Nat.clog 2 w ∧
      ∀ q, q ≤ steps + 1 →
        (runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))) ∧
        ramControlWord (runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))) < ctrlBound n w ∧
        (runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))).input = packedInput Q ∧
        (runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))).st ≠ RamStatus.faulted ∧
        ((runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))).st = RamStatus.running ∨
          q = steps + 1) := by
  let init := ramInitState n w (packedInput Q)
  have hpcEnd : y.pc = 498 := paramExit_pc498_of_none hparam hparams
  have hparamRun : y.st = RamStatus.running := hparam.hst
  have havoid := linked_prefix_avoids_496_498 hfin hrun hparamRun
  have hfetch : ∀ q, q < steps →
      linkedInstrAt2 (runStepsAt linkedInstrAt2 q init).pc =
        solverInstrAt (runStepsAt linkedInstrAt2 q init).pc := by
    intro q hq
    have hinitPc : init.pc < progLen2 := by
      change 0 < progLen2
      decide
    have hpc := linkedInstrAt2_run_pc_lt q init hinitPc
    have hnot := havoid q hq
    exact (solverInstrAt_eq_linked_of_pc_lt760 hpc hnot.1 hnot.2).symm
  have hsim := runStepsAt_agree_of_fetch_agree
    (prog₁ := linkedInstrAt2) (prog₂ := solverInstrAt) steps init hfetch
  have hstateEnd : runStepsAt solverInstrAt steps init = y :=
    hsim.1.symm.trans hfin
  have hhalt : solverInstrAt y.pc = .haltZ := by
    rw [hpcEnd]
    exact solverInstrAt_498
  let final : RamState n w := {y with st := RamStatus.exitZero}
  have hlast : stepAt solverInstrAt y = final := by
    simpa [final] using stepAt_haltZ hparamRun hhalt
  have hfinFinal : runStepsAt solverInstrAt (steps + 1) init = final := by
    rw [runStepsAt_add, hstateEnd]
    simp [runStepsAt, hlast, final]
  have hloadsFinal : loadAddrsAt solverInstrAt (steps + 1) init =
      L := by
    rw [loadAddrsAt_add, hstateEnd,
      hsim.2.1.symm, hloads, loadAddrsAt_succ]
    simp [loadAddrsAt, hparamRun, hhalt]
  have hstoresFinal : storeAddrsAt solverInstrAt (steps + 1) init = [] := by
    rw [storeAddrsAt_add, hstateEnd, hsim.2.2.1.symm, hstores,
      storeAddrsAt_succ]
    simp [storeAddrsAt, hparamRun, hhalt]
  have hnewtonFinal : newtonEntriesAt solverInstrAt (steps + 1) init ≤ 2 := by
    rw [newtonEntriesAt_add, hstateEnd, hsim.2.2.2.symm]
    have hlastEntries : newtonEntriesAt solverInstrAt 1 y = 0 := by
      simp [newtonEntriesAt, hparamRun, hpcEnd]
    rw [hlastEntries, Nat.add_zero]
    exact hnewton
  have hfactor : factorRankOne? hn hw Q = none := by
    simp [factorRankOne?, hcontent, hparams]
  have hrunFinal : ∀ q, q < steps + 1 →
      (runStepsAt solverInstrAt q init).st = RamStatus.running := by
    intro q hq
    by_cases hqsteps : q < steps
    · have hqsim := runStepsAt_agree_of_fetch_agree
        (prog₁ := linkedInstrAt2) (prog₂ := solverInstrAt) q init
        (fun u hu => hfetch u (by omega))
      rw [← hqsim.1]
      exact hrun q hqsteps
    · have hqeq : q = steps := by omega
      subst q
      rw [hstateEnd]
      exact hparamRun
  have hctrl : ∀ q, q ≤ steps + 1 → CtrlBounded (runStepsAt solverInstrAt q init) :=
    runCtrlBounded_of_prefix solverInstrAt (steps + 1) init
      (ramInitState_ctrlBounded n w (packedInput Q)) hrunFinal
  have hinput : ∀ q, (runStepsAt solverInstrAt q init).input = packedInput Q := by
    intro q
    have h := runStepsAt_input solverInstrAt q init
    simpa [init, ramInitState] using h
  refine ⟨final, hfinFinal, ?_, ?_, ?_, ?_, hloadsFinal, hstoresFinal,
    hnewtonFinal, hfactor, by omega, ?_⟩
  · exact hpcEnd
  · exact rfl
  · exact hparam.houtput
  · exact hparam.hinput
  · intro q hq
    have hinitPc : init.pc < progLenSolver := by
      change 0 < progLenSolver
      decide
    have hpc := solverInstrAt_run_pc_lt q init hinitPc
    have hctrlq := hctrl q hq
    have hinputq := hinput q
    have hstatus : (runStepsAt solverInstrAt q init).st = RamStatus.running ∨
        q = steps + 1 := by
      by_cases hlt : q < steps + 1
      · exact Or.inl (hrunFinal q hlt)
      · right
        omega
    have hramCtrl : ramControlWord (runStepsAt solverInstrAt q init) < ctrlBound n w := by
      have hcode := statusCode_le (runStepsAt solverInstrAt q init).st
      have hbase : 8192 ≤ ctrlBound n w := le_max_left _ _
      have hlen : progLenSolver = 1261 := rfl
      unfold ramControlWord
      omega
    refine ⟨hpc, hctrlq, hramCtrl, hinputq,
      ?_, hstatus⟩
    rcases hstatus with hr | hqeq
    · intro hfault
      rw [hr] at hfault
      cases hfault
    · have hfinalState : runStepsAt solverInstrAt q init = final := by
        rw [hqeq]
        exact hfinFinal
      rw [hfinalState]
      simp [final]

/-- The parameter-rejection branch of the actual initial-state solver run.
The linked content-to-parameter execution reaches the running `none` cutpoint, and this
theorem executes the final charged reject halt on that same trace. -/
theorem ramSolver_parameter_reject_none {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    (hcontent : formContent Q ≠ w)
    (hparams : computeParamsAt Q (formContent Q)
      (formContent_le_width Q) = none) :
    ∃ (steps : ℕ) (final : RamState n w) (L : List ℕ),
      steps ≤ 2022 + 1018 * n + 506 * triangular n +
        511 * Nat.clog 2 w ∧
      runStepsAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) = final ∧
      final.pc = 498 ∧ final.st = RamStatus.exitZero ∧
      final.output = [] ∧ final.input = packedInput Q ∧
      loadAddrsAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) = L ∧
      (∃ suffix, L = List.range (triangular n) ++ suffix ∧
        suffix.length ≤ triangular n + 100 * n ∧
        ∀ x ∈ suffix, ∃ i j : Fin n, x = triAddr n i.val j.val) ∧
      storeAddrsAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) = [] ∧
      newtonEntriesAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) ≤ 2 ∧
      factorRankOne? hn hw Q = none ∧
      ∀ q, q ≤ steps →
        (runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))) ∧
        ramControlWord (runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))) < ctrlBound n w ∧
        (runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))).input = packedInput Q ∧
        (runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))).st ≠ RamStatus.faulted ∧
        ((runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))).st = RamStatus.running ∨
          q = steps) := by
  obtain ⟨linkedSteps, y, hlinkedFin, hlinkedInput, hlinkedCtrl,
      hlinkedRun, hcases⟩ := ramLinked_correct hn hw Q
  rcases hcases with hzero | hactive
  · exact (hcontent hzero.1).elim
  · rcases hactive with ⟨hneq, hlinkedBound, hparamInfo, _, hlinkedStores,
      hloadInfo, _⟩
    rcases hparamInfo with ⟨hparam, hnewtonInfo⟩
    rcases hloadInfo with ⟨suffix, hloadShape, hloadLength, hloadCoord⟩
    let L := List.range (triangular n) ++ suffix
    have hloads : loadAddrsAt linkedInstrAt2 linkedSteps
        (ramInitState n w (packedInput Q)) = L := by
      simpa [L] using hloadShape
    have hreject := ramSolver_parameter_reject_498 hn hw Q hneq
      linkedSteps y hlinkedBound hlinkedFin hlinkedRun L hloads hlinkedStores
      hnewtonInfo.2 hparam hparams
    rcases hreject with ⟨final, hfin, hpc, hst, houtput, hinput, hloadFinal,
      hstoreFinal, hnewtonFinal, hfactor, hboundFinal, hsafety⟩
    refine ⟨linkedSteps + 1, final, L, hboundFinal, hfin, hpc, hst,
      houtput, hinput, hloadFinal, ?_, hstoreFinal, hnewtonFinal,
      hfactor, ?_⟩
    · exact ⟨suffix, rfl, hloadLength, hloadCoord⟩
    · intro q hq
      by_cases hq' : q ≤ linkedSteps
      · rcases hsafety q (by omega) with ⟨hpcq, hctrlq, hwordq,
          hinputq, hnotFaultq, hstatusq⟩
        exact ⟨hpcq, hctrlq, hwordq, hinputq, hnotFaultq, by
          rcases hstatusq with hr | heq
          · exact Or.inl hr
          · exact Or.inr (by omega)⟩
      · have hqEq : q = linkedSteps + 1 := by omega
        subst q
        exact hsafety (linkedSteps + 1) (Nat.le_refl _)


end Dyadic.RankOne
