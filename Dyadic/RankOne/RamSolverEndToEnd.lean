module

public import Dyadic.RankOne.RamSolverCheckReject
public import Dyadic.RankOne.RamSolverEmit
public import Dyadic.RankOne.RamFlowPotential
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

open Dyadic.RamFinish

theorem ramDecodeWord_scalarData {w : ℕ} (x : Rw w) :
    ramDecodeWord (scalarData x) = x := by
  unfold ramDecodeWord
  rw [scalarData_toNat]
  exact ZMod.natCast_zmod_val x

theorem ramDecodeOutput_flatMap_scalarData {w : ℕ}
    (pairs : List (Rw w × Rw w)) :
    ramDecodeOutput
      (pairs.flatMap fun p => [scalarData p.1, scalarData p.2]) = pairs := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
      simp [ramDecodeOutput, ramDecodeWord_scalarData, ih]

theorem ramDecodeOutput_zeroScalarPairs {n w : ℕ} :
    ramDecodeOutput (zeroScalarPairs n w) =
      orderedPairs (canonicalFirstBasis n w) 0 := by
  simp [zeroScalarPairs, ramDecodeOutput_flatMap_scalarData]

private theorem evalLoadsOf_length_le_five {n w e : ℕ}
    (params : CandidateBranch n (w - e)) (k : Fin n) :
    (evalLoadsOf params k).length ≤ 5 := by
  cases params with
  | oddCross => simp [evalLoadsOf]
  | diagonalZero => simp [evalLoadsOf]
  | diagonalSquare _ _ _ s _ _ =>
      by_cases h : w - e - (s + s) = 1 <;> simp [evalLoadsOf, h]

private theorem ramCheckRowSuffixLoads_length_le {n w e : ℕ}
    (params : CandidateBranch n (w - e)) (i : Fin n) :
    ∀ (remaining j : ℕ) (h : j + remaining = n),
      (ramCheckRowSuffixLoads params i remaining j h).length ≤
        6 * remaining := by
  intro remaining
  induction remaining with
  | zero => intro j h; simp [ramCheckRowSuffixLoads]
  | succ remaining ih =>
      intro j h
      rw [ramCheckRowSuffixLoads]
      simp only [List.length_append, List.length_cons, List.length_nil]
      have htail := ih (j + 1) (by omega)
      have heval := evalLoadsOf_length_le_five params ⟨j, by omega⟩
      omega

private theorem ramCheckRowLoads_length_le {n w e : ℕ}
    (params : CandidateBranch n (w - e)) (i : Fin n) :
    (ramCheckRowLoads params i).length ≤ 6 * (n - i.val) := by
  unfold ramCheckRowLoads
  simp only [List.length_append, List.length_cons, List.length_nil]
  have heval := evalLoadsOf_length_le_five params i
  have htail := ramCheckRowSuffixLoads_length_le params i
    (n - (i.val + 1)) (i.val + 1) (by omega)
  omega

private theorem ramCheckRowsLoads_length_le {n w e : ℕ}
    (params : CandidateBranch n (w - e)) :
    ∀ (remaining i : ℕ) (h : i + remaining = n),
      (ramCheckRowsLoads params remaining i h).length ≤ 6 * triangular remaining := by
  intro remaining
  induction remaining with
  | zero => intro i h; simp [ramCheckRowsLoads]
  | succ remaining ih =>
      intro i h
      rw [ramCheckRowsLoads]
      simp only [List.length_append]
      have hrow := ramCheckRowLoads_length_le params ⟨i, by omega⟩
      have htail := ih (i + 1) (by omega)
      have hin : i ≤ n := by omega
      have hrowBound :
          (ramCheckRowLoads params ⟨i, by omega⟩).length ≤
            6 * (remaining + 1) := by
        calc
          (ramCheckRowLoads params ⟨i, by omega⟩).length ≤
              6 * (n - (⟨i, by omega⟩ : Fin n).val) := hrow
          _ = 6 * (remaining + 1) := by rw [show n - i = remaining + 1 by omega]
      rw [triangular_succ]
      omega

private theorem ramEmitLoadsFrom_length_le {n w e : ℕ}
    (params : CandidateBranch n (w - e)) :
    ∀ (remaining i : ℕ) (h : i + remaining = n),
      (ramEmitLoadsFrom params remaining i h).length ≤ 5 * remaining := by
  intro remaining
  induction remaining with
  | zero => intro i h; simp [ramEmitLoadsFrom]
  | succ remaining ih =>
      intro i h
      rw [ramEmitLoadsFrom]
      simp only [List.length_append]
      have heval := evalLoadsOf_length_le_five params ⟨i, by omega⟩
      have htail := ih (i + 1) (by omega)
      omega

private theorem ramSolver_steps_bound {n w steps : ℕ}
    (hn : 1 ≤ n)
    (hsteps : steps ≤ 2048 + 1646 * n + 827 * triangular n +
      511 * Nat.clog 2 w) :
    steps ≤ 4521 * (n * n + Nat.clog 2 w) := by
  have htri := triangular_le_sq n
  have hnSq : n ≤ n * n := Nat.le_mul_of_pos_left n hn
  omega

/-- A first-stop run of the actual finite RAM solver. The endpoint is a
terminal exit, every strict prefix is running, and the complete prefix is
within the program and fault-free. -/
def ramSolverFirstTerminalRun {n w : ℕ} (Q : FormalQuadraticForm n w)
    (steps : ℕ) (final : RamState n w) : Prop :=
  runStepsAt solverInstrAt steps
      (ramInitState n w (packedInput Q)) = final ∧
    final.st = RamStatus.exitZero ∧
    0 < steps ∧
    (∀ q, q < steps →
      (runStepsAt solverInstrAt q
        (ramInitState n w (packedInput Q))).st = RamStatus.running) ∧
    (∀ q, q ≤ steps →
      (runStepsAt solverInstrAt q
        (ramInitState n w (packedInput Q))).pc < progLenSolver ∧
      (runStepsAt solverInstrAt q
        (ramInitState n w (packedInput Q))).st ≠ RamStatus.faulted)

private theorem ramSolverTerminalEndpoint_steps_pos {n w steps : ℕ}
    (Q : FormalQuadraticForm n w) (final : RamState n w)
    (hrun : runStepsAt solverInstrAt steps
      (ramInitState n w (packedInput Q)) = final)
    (hterminal : final.st = RamStatus.exitZero) : 0 < steps := by
  by_contra hpos
  have hzero : steps = 0 := by omega
  subst steps
  rw [runStepsAt_zero] at hrun
  rw [← hrun] at hterminal
  simp [ramInitState] at hterminal

private theorem ramSolverFirstTerminalRun_of_safeExecution
    {n w steps : ℕ} (Q : FormalQuadraticForm n w)
    (final : RamState n w)
    (hrun : runStepsAt solverInstrAt steps
      (ramInitState n w (packedInput Q)) = final)
    (hterminal : final.st = RamStatus.exitZero)
    (hsafety : ∀ q, q ≤ steps →
      (runStepsAt solverInstrAt q
        (ramInitState n w (packedInput Q))).pc < progLenSolver ∧
      (runStepsAt solverInstrAt q
        (ramInitState n w (packedInput Q))).st ≠ RamStatus.faulted ∧
      ((runStepsAt solverInstrAt q
        (ramInitState n w (packedInput Q))).st = RamStatus.running ∨
        q = steps)) :
    ramSolverFirstTerminalRun Q steps final := by
  have hpositive := ramSolverTerminalEndpoint_steps_pos Q final hrun hterminal
  refine ⟨hrun, hterminal, hpositive, ?_, ?_⟩
  · intro q hq
    rcases hsafety q (by omega) with ⟨_, _, hstatus⟩
    rcases hstatus with hrunning | hfinal
    · exact hrunning
    · omega
  · intro q hq
    rcases hsafety q hq with ⟨hpc, hnotFault, _⟩
    exact ⟨hpc, hnotFault⟩

/-- A first-stop run cannot have length zero because the initial state is
running, not terminal. -/
theorem ramSolverFirstTerminalRun_zero_false {n w : ℕ}
    (Q : FormalQuadraticForm n w) (final : RamState n w)
    (h : ramSolverFirstTerminalRun Q 0 final) : False := by
  rcases h with ⟨hrun, hterminal, _, _, _⟩
  have hderived := ramSolverTerminalEndpoint_steps_pos Q final hrun hterminal
  omega

/-- Every first-stop run has positive length. -/
theorem ramSolverFirstTerminalRun_steps_pos {n w steps : ℕ}
    (Q : FormalQuadraticForm n w) (final : RamState n w)
    (h : ramSolverFirstTerminalRun Q steps final) : 0 < steps :=
  h.2.2.1

/-- First-stop runs for the same input are unique in both length and final
state. A shorter terminal prefix contradicts running-prefix status; equal
lengths have equal final states by deterministic `runStepsAt`. -/
theorem ramSolverFirstTerminalRun_unique {n w steps₁ steps₂ : ℕ}
    {Q : FormalQuadraticForm n w} {final₁ final₂ : RamState n w}
    (h₁ : ramSolverFirstTerminalRun Q steps₁ final₁)
    (h₂ : ramSolverFirstTerminalRun Q steps₂ final₂) :
    steps₁ = steps₂ ∧ final₁ = final₂ := by
  rcases h₁ with ⟨hrun₁, hterminal₁, _, hprefix₁, _⟩
  rcases h₂ with ⟨hrun₂, hterminal₂, _, hprefix₂, _⟩
  have hsteps : steps₁ = steps₂ := by
    by_contra hne
    have hlt : steps₁ < steps₂ ∨ steps₂ < steps₁ := by omega
    rcases hlt with hlt | hlt
    · have hstatus := hprefix₂ steps₁ hlt
      rw [hrun₁, hterminal₁] at hstatus
      exact (by decide : RamStatus.exitZero ≠ RamStatus.running) hstatus
    · have hstatus := hprefix₁ steps₂ hlt
      rw [hrun₂, hterminal₂] at hstatus
      exact (by decide : RamStatus.exitZero ≠ RamStatus.running) hstatus
  constructor
  · exact hsteps
  · subst steps₂
    rw [hrun₁] at hrun₂
    exact hrun₂

/-- A single end-to-end execution contract for the factorization solver.
It covers canonical zero success, both rejection phases and nonzero success;
the output map, terminal status, write discipline, Newton bound, load bound
and all-prefix safety refer to the same run from `ramInitState`. -/
theorem ramSolver_end_to_end {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    ∃ (steps : ℕ) (final : RamState n w) (loads : List ℕ),
      steps ≤ 4521 * (n * n + Nat.clog 2 w) ∧
      runStepsAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) = final ∧
      final.st = RamStatus.exitZero ∧
      final.input = packedInput Q ∧
      (final.pc = pcZeroDone ∨ final.pc = 498 ∨ final.pc = 907) ∧
      loadAddrsAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) = loads ∧
      loads.length ≤ 8 * triangular n + 105 * n ∧
      ((orderedResultMap (factorRankOne? hn hw Q) = none ∧
          final.pc = 498 ∧ final.output = [] ∧
          storeAddrsAt solverInstrAt steps
            (ramInitState n w (packedInput Q)) = []) ∨
       (orderedResultMap (factorRankOne? hn hw Q) =
          some (ramDecodeOutput final.output) ∧ final.pc ≠ 498 ∧
          final.output.length = 2 * n ∧
          storeAddrsAt solverInstrAt steps
            (ramInitState n w (packedInput Q)) = List.range (2 * n))) ∧
      newtonEntriesAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) ≤ 2 ∧
      runningPcVisitsAt solverInstrAt 913 steps
        (ramInitState n w (packedInput Q)) =
          (if final.pc = 907 then n else 0) ∧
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
  classical
  by_cases hzero : formContent Q = w
  · obtain ⟨steps, final, hsteps, hfin, hpc, hst, hout, hinput, hloads,
      hstores, hmap, hnewton, hsafety⟩ := ramSolver_zero_case hn hw Q hzero
    have hmap' : orderedResultMap (factorRankOne? hn hw Q) =
        some (ramDecodeOutput final.output) := by
      rw [hmap, hout, ramDecodeOutput_zeroScalarPairs]
    have hpcne : final.pc ≠ 498 := by rw [hpc]; norm_num [pcZeroDone]
    have houtputLength : final.output.length = 2 * n := by
      rw [hout, zeroScalarPairs_length]
    have hlen : (List.range (triangular n)).length ≤ 8 * triangular n + 105 * n := by
      rw [List.length_range]
      omega
    have hvisit913 : runningPcVisitsAt solverInstrAt 913 steps
        (ramInitState n w (packedInput Q)) = 0 := by
      apply runningPcVisitsAt_eq_zero_of_pc_ne
      intro q hq
      have hpcBound := (hsafety q (by omega)).1
      have hsmall : (runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))).pc < 71 := by
        simpa [PcBounded, ramProgLen] using hpcBound
      omega
    refine ⟨steps, final, List.range (triangular n), ?_, hfin, hst, hinput,
      ?_, hloads, hlen, Or.inr ⟨hmap', hpcne, houtputLength, hstores⟩,
      ?_, ?_, ?_⟩
    · have hwide : steps ≤ 2048 + 1646 * n + 827 * triangular n +
          511 * Nat.clog 2 w := by omega
      exact ramSolver_steps_bound hn hwide
    · exact Or.inl hpc
    · omega
    · simpa [hpc, pcZeroDone] using hvisit913
    · intro q hq
      rcases hsafety q hq with ⟨hpcBound, hctrl, hword, hinputq,
        hnotFault, hstatus⟩
      have hpcSolver : (runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))).pc < progLenSolver := by
        have hsmall : (runStepsAt solverInstrAt q
            (ramInitState n w (packedInput Q))).pc < 71 := by
          simpa [PcBounded, ramProgLen] using hpcBound
        exact lt_trans hsmall (by decide : 71 < progLenSolver)
      have hjoint := solverRamControlWord_lt_ctrlBound hpcSolver
      exact ⟨hpcSolver, hctrl, hjoint, hinputq, hnotFault, hstatus⟩
  · have hstrict : formContent Q < w := by
      have hc := formContent_le_width Q
      omega
    let e := formContent Q
    have he : e < w := by exact hstrict
    have heq : e = formContent Q := rfl
    by_cases hnone : computeParamsAt Q e (formContent_le_width Q) = none
    · obtain ⟨steps, final, loads, hsteps, hfin, hpc, hst, hout, hinput,
        hloadEq, hloadShape, hstores, hnewton, hfactor, hsafety⟩ :=
          ramSolver_parameter_reject_none hn hw Q hzero hnone
      have hmap : orderedResultMap (factorRankOne? hn hw Q) = none := by
        simp [hfactor, orderedResultMap]
      rcases hloadShape with ⟨suffix, hshape, hsufLen, _⟩
      have hlen : loads.length ≤ 8 * triangular n + 105 * n := by
        rw [hshape, List.length_append, List.length_range]
        omega
      have hprefixRun : ∀ q, q < steps →
          (runStepsAt solverInstrAt q
            (ramInitState n w (packedInput Q))).st = RamStatus.running := by
        intro q hq
        rcases hsafety q (by omega) with
          ⟨_, _, _, _, _, hr | heq⟩
        · exact hr
        · omega
      have hvisit913 : runningPcVisitsAt solverInstrAt 913 steps
          (ramInitState n w (packedInput Q)) = 0 :=
        runningPcVisitsAt_eq_zero_of_stores_empty solverInstrAt 913 steps
          (by rfl) hprefixRun hstores
      refine ⟨steps, final, loads, ?_, hfin, hst, hinput, Or.inr (Or.inl hpc),
        hloadEq, hlen, Or.inl ⟨hmap, hpc, hout, hstores⟩, ?_, ?_, ?_⟩
      · have hwide : steps ≤ 2048 + 1646 * n + 827 * triangular n +
            511 * Nat.clog 2 w := by omega
        exact ramSolver_steps_bound hn hwide
      · omega
      · simpa [hpc] using hvisit913
      · intro q hq
        rcases hsafety q hq with ⟨hpcq, hctrlq, _hwordq, hinputq,
          hnotFaultq, hstatusq⟩
        have hjoint := solverRamControlWord_lt_ctrlBound hpcq
        exact ⟨hpcq, hctrlq, hjoint, hinputq, hnotFaultq, hstatusq⟩

    · obtain ⟨params, hparams⟩ := Option.ne_none_iff_exists'.mp hnone
      let active := activeFormAt Q e (formContent_le_width Q)
      let check := candidateCheck active (evalLMLeft Q (formContent_le_width Q) params)
        (evalLMRight Q (formContent_le_width Q) params)
      by_cases hcheck : check = true
      · obtain ⟨steps, final, suffix, hsteps, hfin, hpc, hst, hinput,
          houtput, hmap, hloads, hsuffixLen, _, hstores, hnewton,
          _hvisit913, hsafety⟩ :=
            ramSolver_success_trace hn hw Q hzero params hparams hcheck
        let loadList := (List.range (triangular n) ++ suffix) ++
          (ramCheckRowsLoads params n 0 (by omega) ++
            ramEmitLoadsFrom params n 0 (by omega))
        have hloadList : loadAddrsAt solverInstrAt steps
            (ramInitState n w (packedInput Q)) = loadList := by
          simpa [loadList] using hloads
        have houtputLength : final.output.length = 2 * n := by
          rw [houtput]
          exact ramEmitOutputPrefix_length Q (formContent_le_width Q)
            (by have hc := formContent_le_width Q; omega) params n (by omega)
        have hlen : loadList.length ≤ 8 * triangular n + 105 * n := by
          dsimp [loadList]
          simp only [List.length_append, List.length_range]
          have hrows := ramCheckRowsLoads_length_le params n 0 (by omega)
          have hemit := ramEmitLoadsFrom_length_le params n 0 (by omega)
          omega
        have hvisit913 : runningPcVisitsAt solverInstrAt 913 steps
            (ramInitState n w (packedInput Q)) = n := _hvisit913
        refine ⟨steps, final, loadList, ?_, hfin, hst, hinput,
          Or.inr (Or.inr hpc), hloadList, hlen,
          Or.inr ⟨hmap, by omega, houtputLength, hstores⟩, ?_, ?_, ?_⟩
        · exact ramSolver_steps_bound hn hsteps
        · omega
        · simpa [hpc] using hvisit913
        · intro q hq
          rcases hsafety q hq with ⟨hpcq, hctrlq, hinputq,
            hnotFaultq, hstatusq⟩
          have hjoint := solverRamControlWord_lt_ctrlBound hpcq
          exact ⟨hpcq, hctrlq, hjoint, hinputq, hnotFaultq, hstatusq⟩
      · have hcheckFalse : check = false := by
          exact Bool.eq_false_of_not_eq_true hcheck
        obtain ⟨steps, final, loads, hsteps, hfin, hpc, hst, hinput, houtput,
          hloadEq, hloadShape, hstores, hnewton, hfactor, hordered,
          hsafety⟩ :=
            ramSolver_checker_reject hn hw Q hzero params hparams hcheckFalse
        have hlen : loads.length ≤ 8 * triangular n + 105 * n := by
          rcases hloadShape with ⟨suffix, hshape, hsufLen, _⟩
          rw [hshape, List.length_append, List.length_append,
            List.length_range]
          have hrows := ramCheckRowsLoads_length_le params n 0 (by omega)
          omega
        have hprefixRun : ∀ q, q < steps →
            (runStepsAt solverInstrAt q
              (ramInitState n w (packedInput Q))).st = RamStatus.running := by
          intro q hq
          rcases hsafety q (by omega) with
            ⟨_, _, _, _, _, hr | heq⟩
          · exact hr
          · omega
        have hvisit913 : runningPcVisitsAt solverInstrAt 913 steps
            (ramInitState n w (packedInput Q)) = 0 :=
          runningPcVisitsAt_eq_zero_of_stores_empty solverInstrAt 913 steps
            (by rfl) hprefixRun hstores
        refine ⟨steps, final, loads, ?_, hfin, hst, hinput,
          Or.inr (Or.inl hpc), hloadEq, hlen,
          Or.inl ⟨hordered, hpc, houtput, hstores⟩, ?_, ?_, ?_⟩
        · have hwide : steps ≤ 2048 + 1646 * n + 827 * triangular n +
              511 * Nat.clog 2 w := by omega
          exact ramSolver_steps_bound hn hwide
        · omega
        · simpa [hpc] using hvisit913
        · intro q hq
          rcases hsafety q hq with ⟨hpcq, hctrlq, _hwordq, hinputq,
            hnotFaultq, hstatusq⟩
          have hjoint := solverRamControlWord_lt_ctrlBound hpcq
          exact ⟨hpcq, hctrlq, hjoint, hinputq, hnotFaultq, hstatusq⟩

/-- Existence of the solver's unique first terminal run. The same run used by
`ramSolver_end_to_end` is nonempty, safe at every prefix, and running at each
strict prefix. -/
theorem ramSolverFirstTerminalRun_exists {n w : ℕ} (hn : 1 ≤ n)
    (hw : 1 ≤ w) (Q : FormalQuadraticForm n w) :
    ∃ steps final, ramSolverFirstTerminalRun Q steps final := by
  obtain ⟨steps, final, loads, _hsteps, hrun, hstatus, _hinput, _hpc,
      _hloadEq, _hloadBound, _hresult, _hnewton, _hvisit913, hsafety⟩ :=
    ramSolver_end_to_end hn hw Q
  have hfirst := ramSolverFirstTerminalRun_of_safeExecution Q final hrun hstatus
    (by
      intro q hq
      rcases hsafety q hq with ⟨hpc, _, _, _, hnotFault, hprefix⟩
      exact ⟨hpc, hnotFault, hprefix⟩)
  exact ⟨steps, final, hfirst⟩

/-- Soundness and completeness of the terminal RAM decision on its actual
first-stop run. PC 498 is equivalent to reference failure and has no output
or stores. Otherwise a reference factor pair reconstructs `Q` and its ordered
serialization is exactly the decoded output. -/
theorem ramSolver_end_to_end_soundness {n w : ℕ} (hn : 1 ≤ n)
    (hw : 1 ≤ w) (Q : FormalQuadraticForm n w) :
    ∃ steps final,
      ramSolverFirstTerminalRun Q steps final ∧
      (final.pc = 498 ↔ factorRankOne? hn hw Q = none) ∧
      (final.pc = 498 → final.output = [] ∧
        storeAddrsAt solverInstrAt steps
          (ramInitState n w (packedInput Q)) = []) ∧
      (final.pc ≠ 498 → ∃ u v,
        factorRankOne? hn hw Q = some (u, v) ∧
        formalProduct u v = Q ∧
        final.output.length = 2 * n ∧
        orderedPairs u v = ramDecodeOutput final.output) := by
  obtain ⟨steps, final, loads, hsteps, hrun, hstatus, hinput, hpc,
      hloadEq, hloadBound, hresult, hnewton, _hvisit913, hsafety⟩ :=
    ramSolver_end_to_end hn hw Q
  have hfirst := ramSolverFirstTerminalRun_of_safeExecution Q final hrun hstatus
    (by
      intro q hq
      rcases hsafety q hq with ⟨hpcq, _, _, _, hnotFault, hprefix⟩
      exact ⟨hpcq, hnotFault, hprefix⟩)
  have hpcIff : final.pc = 498 ↔ factorRankOne? hn hw Q = none := by
    constructor
    · intro hreject
      rcases hresult with ⟨hmap, hpc', _, _⟩ | ⟨_, hpc', _, _⟩
      · cases hfactor : factorRankOne? hn hw Q with
        | none => rfl
        | some pair => simp [orderedResultMap, hfactor] at hmap
      · exact (hpc' hreject).elim
    · intro hnone
      rcases hresult with ⟨_, hpc', _, _⟩ | ⟨hmap, hpc', _, _⟩
      · exact hpc'
      · rw [hnone, orderedResultMap] at hmap
        simp at hmap
  have hrejectOutput : final.pc = 498 →
      final.output = [] ∧
        storeAddrsAt solverInstrAt steps
          (ramInitState n w (packedInput Q)) = [] := by
    intro hreject
    rcases hresult with ⟨_, hpc', houtput, hstores⟩ |
        ⟨_, hpc', _, _⟩
    · exact ⟨houtput, hstores⟩
    · exact (hpc' hreject).elim
  have hsuccess : final.pc ≠ 498 → ∃ u v,
      factorRankOne? hn hw Q = some (u, v) ∧
      formalProduct u v = Q ∧
      final.output.length = 2 * n ∧
      orderedPairs u v = ramDecodeOutput final.output := by
    intro hnotReject
    rcases hresult with ⟨_, hpc', _, _⟩ |
        ⟨hmap, _hpc', hlength, _⟩
    · exact (hnotReject hpc').elim
    · cases hfactor : factorRankOne? hn hw Q with
      | none =>
          rw [hfactor, orderedResultMap] at hmap
          simp at hmap
      | some pair =>
          rcases pair with ⟨u, v⟩
          have hserialized : orderedPairs u v =
              ramDecodeOutput final.output := by
            simpa [orderedResultMap, hfactor] using hmap
          exact ⟨u, v, rfl, factorRankOne?_sound hn hw Q hfactor,
            hlength, hserialized⟩
  exact ⟨steps, final, hfirst, hpcIff, hrejectOutput, hsuccess⟩

/-- Full outcome contract on a single first-stop run. Rejection is exactly
nonfactorability, and the complete ordered store trace accompanies the
reconstructed successful factors. -/
theorem ramSolver_end_to_end_soundness_with_stores {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w) :
    ∃ steps final,
      ramSolverFirstTerminalRun Q steps final ∧
      (final.pc = 498 ↔ ¬ IsFormalRankOne Q) ∧
      (final.pc = 498 → final.output = [] ∧
        storeAddrsAt solverInstrAt steps
          (ramInitState n w (packedInput Q)) = []) ∧
      (final.pc ≠ 498 → ∃ u v,
        factorRankOne? hn hw Q = some (u, v) ∧
        formalProduct u v = Q ∧
        final.output.length = 2 * n ∧
        orderedPairs u v = ramDecodeOutput final.output ∧
        storeAddrsAt solverInstrAt steps
          (ramInitState n w (packedInput Q)) = List.range (2 * n)) := by
  obtain ⟨steps, final, hfirst, hpc, hreject, hsuccess⟩ :=
    ramSolver_end_to_end_soundness hn hw Q
  have hnoneFormal : factorRankOne? hn hw Q = none ↔
      ¬ IsFormalRankOne Q := by
    constructor
    · intro hnone hformal
      have hsome := (factorRankOne?_isSome_iff hn hw Q).2 hformal
      rw [hnone] at hsome
      simp at hsome
    · intro hnot
      cases hfactor : factorRankOne? hn hw Q with
      | none => rfl
      | some pair =>
          exact (hnot ((factorRankOne?_isSome_iff hn hw Q).1
            (by simp [hfactor]))).elim
  have hpcFormal : final.pc = 498 ↔ ¬ IsFormalRankOne Q :=
    hpc.trans hnoneFormal
  obtain ⟨steps', final', _loads', _hsteps', hrun', hstatus', _hinput',
      _hpc', _hloadEq', _hloadBound', hresult', _hnewton', _hvisit913',
      hsafety'⟩ := ramSolver_end_to_end hn hw Q
  have hfirst' := ramSolverFirstTerminalRun_of_safeExecution Q final'
    hrun' hstatus' (by
      intro q hq
      rcases hsafety' q hq with ⟨hpc', _, _, _, hnotFault', hprefix'⟩
      exact ⟨hpc', hnotFault', hprefix'⟩)
  rcases ramSolverFirstTerminalRun_unique hfirst hfirst' with
    ⟨hsteps, hfinal⟩
  have hpcEq : final.pc = final'.pc := congrArg (fun s => s.pc) hfinal
  have hsuccessStores : final.pc ≠ 498 →
      storeAddrsAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) = List.range (2 * n) := by
    intro hnotReject
    rcases hresult' with ⟨_, hreject', _, _⟩ |
        ⟨_, _, _, hstores'⟩
    · exact (hnotReject (hpcEq.trans hreject')).elim
    · rw [← hsteps] at hstores'
      exact hstores'
  refine ⟨steps, final, hfirst, hpcFormal, hreject, ?_⟩
  intro hnotReject
  rcases hsuccess hnotReject with
    ⟨u, v, hfactor, hproduct, hlength, hordered⟩
  exact ⟨u, v, hfactor, hproduct, hlength, hordered,
    hsuccessStores hnotReject⟩

/-- Completeness and eager-output length: every reference factorization
reaches the successful first-stop run and emits exactly two words per
coordinate. The reference-success form is retained for existing clients. -/
theorem ramSolver_end_to_end_completeness {n w : ℕ} (hn : 1 ≤ n)
    (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    (hfactor : factorRankOne? hn hw Q ≠ none) :
    ∃ steps final,
      ramSolverFirstTerminalRun Q steps final ∧
      final.pc ≠ 498 ∧ final.output.length = 2 * n ∧
      orderedResultMap (factorRankOne? hn hw Q) =
        some (ramDecodeOutput final.output) := by
  obtain ⟨steps, final, loads, hsteps, hrun, hstatus, hinput, hpc,
      hloadEq, hloadBound, hresult, hnewton, _hvisit913, hsafety⟩ :=
    ramSolver_end_to_end hn hw Q
  have hfirst := ramSolverFirstTerminalRun_of_safeExecution Q final hrun hstatus
    (by
      intro q hq
      rcases hsafety q hq with ⟨hpcq, _, _, _, hnotFault, hprefix⟩
      exact ⟨hpcq, hnotFault, hprefix⟩)
  rcases hresult with ⟨hmap, hpc', _, _⟩ | ⟨hmap, hpc', hlength, _⟩
  · cases hresult : factorRankOne? hn hw Q with
    | none => exact (hfactor hresult).elim
    | some pair => simp [orderedResultMap, hresult] at hmap
  · exact ⟨steps, final, hfirst, hpc', hlength, hmap⟩

/-- Mathematical factorability implies a successful RAM first-stop run,
including the zero form and dimension one, by the reference solver's
completeness theorem. The emitted serialization is the reference factor pair
and reconstructs the original form. -/
theorem ramSolver_end_to_end_complete_of_factorization {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    (hfactor : IsFormalRankOne Q) :
    ∃ steps final,
      ramSolverFirstTerminalRun Q steps final ∧
      final.pc ≠ 498 ∧ final.output.length = 2 * n ∧
      ∃ u v, factorRankOne? hn hw Q = some (u, v) ∧
        formalProduct u v = Q ∧
        orderedPairs u v = ramDecodeOutput final.output := by
  obtain ⟨u, v, hreference⟩ :=
    factorRankOne?_complete_of_factorization hn hw Q hfactor
  obtain ⟨steps, final, hfirst, hpc, hlength, hmap⟩ :=
    ramSolver_end_to_end_completeness hn hw Q
      (by rw [hreference]; simp)
  have hserialized : orderedPairs u v = ramDecodeOutput final.output := by
    simpa [orderedResultMap, hreference] using hmap
  exact ⟨steps, final, hfirst, hpc, hlength, u, v, hreference,
    factorRankOne?_sound hn hw Q hreference, hserialized⟩

/-! The terminal solver trace's control-flow balance is exported separately
so exact phase counts can be composed without replaying the instruction table
or unfolding evaluator bodies. -/

/-- On the terminal trace of `ramSolver_end_to_end`, evaluator-entry visits
equal the sum of checker-comparison and active-emission visits. -/
theorem ramSolver_end_to_end_flow_balance {n w : ℕ} (hn : 1 ≤ n)
    (hw : 1 ≤ w) (Q : FormalQuadraticForm n w) :
    ∃ steps final,
      ramSolverFirstTerminalRun Q steps final ∧
      runningPcVisitsAt solverInstrAt 896 steps
        (ramInitState n w (packedInput Q)) +
        runningPcVisitsAt solverInstrAt 913 steps
          (ramInitState n w (packedInput Q)) =
        runningPcVisitsAt solverInstrAt 918 steps
          (ramInitState n w (packedInput Q)) := by
  obtain ⟨steps, final, loads, hsteps, hrun, hstatus, hinput, hpc,
      hloadEq, hloadBound, hresult, hnewton, _hvisit913, hsafety⟩ :=
    ramSolver_end_to_end hn hw Q
  have hfirst := ramSolverFirstTerminalRun_of_safeExecution Q final hrun hstatus
    (by
      intro q hq
      rcases hsafety q hq with ⟨hpcq, _, _, _, hnotFault, hprefix⟩
      exact ⟨hpcq, hnotFault, hprefix⟩)
  have hprefix : ∀ q, q < steps →
      (runStepsAt solverInstrAt q (ramInitState n w (packedInput Q))).st =
        RamStatus.running := hfirst.2.2.2.1
  have hsafe : ∀ q, q ≤ steps →
      (runStepsAt solverInstrAt q (ramInitState n w (packedInput Q))).st ≠
          RamStatus.faulted ∧
        (runStepsAt solverInstrAt q (ramInitState n w (packedInput Q))).pc <
          progLenSolver := by
    intro q hq
    rcases hfirst.2.2.2.2 q hq with ⟨hpcq, hnotFault⟩
    exact ⟨hnotFault, hpcq⟩
  have hbalance := solverFlowPotential_telescope steps
    (ramInitState n w (packedInput Q)) hprefix hsafe
  have hstart : solverFlowPotential
      (ramInitState n w (packedInput Q)).pc = 0 := by
    norm_num [ramInitState, solverFlowPotential]
  have hfinish : solverFlowPotential final.pc = 0 := by
    rcases hpc with hzero | hrejected | hsuccess
    · simp [hzero, solverFlowPotential, pcZeroDone]
    · simp [hrejected, solverFlowPotential]
    · simp [hsuccess, solverFlowPotential]
  refine ⟨steps, final, hfirst, ?_⟩
  rw [← hrun] at hfinish
  rw [hstart, hfinish] at hbalance
  omega

/-- The public outcome contract and flow balance refer to the same positive
first-terminal execution. Uniqueness identifies both the length and endpoint
from the separate soundness and flow APIs. -/
theorem ramSolver_end_to_end_soundness_flow_balance {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w) :
    ∃ steps final,
      ramSolverFirstTerminalRun Q steps final ∧
      0 < steps ∧ final.st = RamStatus.exitZero ∧
      (final.pc = 498 ↔ ¬ IsFormalRankOne Q) ∧
      (final.pc = 498 → final.output = [] ∧
        storeAddrsAt solverInstrAt steps
          (ramInitState n w (packedInput Q)) = []) ∧
      (final.pc ≠ 498 → ∃ u v,
        factorRankOne? hn hw Q = some (u, v) ∧
        formalProduct u v = Q ∧
        final.output.length = 2 * n ∧
        orderedPairs u v = ramDecodeOutput final.output ∧
        storeAddrsAt solverInstrAt steps
          (ramInitState n w (packedInput Q)) = List.range (2 * n)) ∧
      runningPcVisitsAt solverInstrAt 896 steps
          (ramInitState n w (packedInput Q)) +
        runningPcVisitsAt solverInstrAt 913 steps
          (ramInitState n w (packedInput Q)) =
        runningPcVisitsAt solverInstrAt 918 steps
          (ramInitState n w (packedInput Q)) := by
  obtain ⟨steps, final, hfirst, hpc, hreject, hsuccess⟩ :=
    ramSolver_end_to_end_soundness_with_stores hn hw Q
  obtain ⟨steps', final', hfirst', hflow⟩ :=
    ramSolver_end_to_end_flow_balance hn hw Q
  rcases ramSolverFirstTerminalRun_unique hfirst hfirst' with
    ⟨hsteps, _hfinal⟩
  rw [← hsteps] at hflow
  have hterminal : final.st = RamStatus.exitZero := hfirst.2.1
  exact ⟨steps, final, hfirst,
    ramSolverFirstTerminalRun_steps_pos Q final hfirst, hterminal,
    hpc, hreject, hsuccess, hflow⟩

end Dyadic.RankOne
