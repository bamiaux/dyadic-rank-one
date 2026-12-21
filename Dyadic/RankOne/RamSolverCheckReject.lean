module

public import Dyadic.RankOne.RamSolver
public import Dyadic.RankOne.RamCheckerTerminal
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-- Full initial-state execution for a candidate that passes parameter
selection but fails the strict triangular verifier. It preserves the linked
prefix and appends the certified checker trace, including all checker reads
and the real 498 halt. -/
theorem ramSolver_checker_reject {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    (hcontent : formContent Q ≠ w)
    (params : CandidateBranch n (w - formContent Q))
    (hparams : computeParamsAt Q (formContent Q)
      (formContent_le_width Q) = some params)
    (hcheck : candidateCheck
      (activeFormAt Q (formContent Q) (formContent_le_width Q))
      (evalLMLeft Q (formContent_le_width Q) params)
      (evalLMRight Q (formContent_le_width Q) params) = false) :
    ∃ (steps : ℕ) (final : RamState n w) (L : List ℕ),
      steps ≤ 2045 + 1346 * n + 827 * triangular n +
        511 * Nat.clog 2 w ∧
      runStepsAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) = final ∧
      final.pc = 498 ∧ final.st = RamStatus.exitZero ∧
      final.input = packedInput Q ∧ final.output = [] ∧
      loadAddrsAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) = L ∧
      (∃ suffix, L = (List.range (triangular n) ++ suffix) ++
          ramCheckRowsLoads params n 0 (by omega) ∧
        suffix.length ≤ triangular n + 100 * n ∧
        ∀ x ∈ suffix, ∃ i j : Fin n, x = triAddr n i.val j.val) ∧
      storeAddrsAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) = [] ∧
      newtonEntriesAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) ≤ 2 ∧
      factorRankOne? hn hw Q = none ∧
      orderedResultMap (factorRankOne? hn hw Q) = none ∧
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
  let init := ramInitState n w (packedInput Q)
  obtain ⟨linkedSteps, y, hlinkedFin, hlinkedInput, hlinkedCtrl,
      hlinkedRun, hcases⟩ := ramLinked_correct hn hw Q
  rcases hcases with hzero | hactive
  · exact (hcontent hzero.1).elim
  · rcases hactive with ⟨hneq, hlinkedBound, hparamInfo, _, hlinkedStores,
      hloadInfo, _⟩
    rcases hparamInfo with ⟨hparam, hnewtonInfo⟩
    rcases hloadInfo with ⟨suffix, hloadShape, hloadLength, hloadCoord⟩
    let prefixLoads := List.range (triangular n) ++ suffix
    have hloadsLinked : loadAddrsAt linkedInstrAt2 linkedSteps init =
        prefixLoads := by simpa [prefixLoads] using hloadShape
    have hpcY : y.pc = 496 :=
      paramExit_success_pc496 hparam (by rw [hparams]; simp)
    have havoid := linked_prefix_avoids_496_498 hlinkedFin hlinkedRun hparam.hst
    have hfetch : ∀ q, q < linkedSteps →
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
      (prog₁ := linkedInstrAt2) (prog₂ := solverInstrAt)
      linkedSteps init hfetch
    have hlinkedState : runStepsAt solverInstrAt linkedSteps init = y :=
      hsim.1.symm.trans hlinkedFin
    have hloadsPrefix : loadAddrsAt solverInstrAt linkedSteps init = prefixLoads :=
      hsim.2.1.symm.trans hloadsLinked
    have hstoresPrefix : storeAddrsAt solverInstrAt linkedSteps init = [] :=
      hsim.2.2.1.symm.trans hlinkedStores
    have hnewtonPrefix : newtonEntriesAt solverInstrAt linkedSteps init ≤ 2 := by
      rw [hsim.2.2.2.symm]
      exact hnewtonInfo.2
    obtain ⟨tailSteps, tailFinal, htailBound, htail, hpcTail,
        hstatusTail, hinputTail, houtputTail, hloadsTail,
        hstoresTail, hnewtonTail, htailSafe⟩ :=
      ramSolver_checkerRejectFromParamExit hn hw (by
        have hc := formContent_le_width Q
        omega) Q params hparam hparams hcheck
    let steps := linkedSteps + tailSteps
    have hfull : runStepsAt solverInstrAt steps init = tailFinal := by
      dsimp [steps]
      rw [runStepsAt_add, hlinkedState]
      exact htail
    have hloadsFull : loadAddrsAt solverInstrAt steps init =
        prefixLoads ++ ramCheckRowsLoads params n 0 (by omega) := by
      dsimp [steps]
      rw [loadAddrsAt_add, hlinkedState, hloadsPrefix, hloadsTail]
    have hstoresFull : storeAddrsAt solverInstrAt steps init = [] := by
      dsimp [steps]
      rw [storeAddrsAt_add, hlinkedState, hstoresPrefix, hstoresTail]
      rfl
    have hnewtonFull : newtonEntriesAt solverInstrAt steps init ≤ 2 := by
      dsimp [steps]
      rw [newtonEntriesAt_add, hlinkedState, hnewtonTail]
      omega
    have hfactor : factorRankOne? hn hw Q = none := by
      have hstrict : formContent Q < w := by
        have hc := formContent_le_width Q
        omega
      have hcheckExec :
          (candidateCheckExecute Q (formContent_le_width Q) hstrict params).value =
            false := by
        rw [(candidateCheckExecute_contract Q
          (formContent_le_width Q) hstrict params).1, hcheck]
      have hphase := candidatePhaseExecute_contract Q
        (formContent_le_width Q) hstrict params
      have hreject : (candidatePhaseExecute Q
          (formContent_le_width Q) hstrict params).accepted = false := by
        exact hphase.1.trans hcheckExec
      exact factorRankOne_candidateReject hn hw Q hcontent params hparams hreject
    have hordered : orderedResultMap (factorRankOne? hn hw Q) = none := by
      simp [orderedResultMap, hfactor]
    have hprefixRun : ∀ q, q < steps →
        (runStepsAt solverInstrAt q init).st = RamStatus.running := by
      intro q hq
      by_cases hpre : q < linkedSteps
      · have hstate := runStepsAt_agree_of_fetch_agree
          (prog₁ := linkedInstrAt2) (prog₂ := solverInstrAt) q init
          (fun u hu => hfetch u (by omega))
        rw [← hstate.1]
        exact hlinkedRun q hpre
      · by_cases heq : q = linkedSteps
        · subst q
          rw [hlinkedState]
          exact hparam.hst
        · have hqEq : q = linkedSteps + (q - linkedSteps) := by omega
          rw [hqEq, runStepsAt_add, hlinkedState]
          exact (htailSafe (q - linkedSteps) (by omega)).1
    have hinitBd : CtrlBounded init :=
      ramInitState_ctrlBounded n w (packedInput Q)
    have hctrl : ∀ q, q ≤ steps → CtrlBounded (runStepsAt solverInstrAt q init) :=
      ramCtrlBounded_of_runningPrefix steps init hinitBd hprefixRun
    have hinput : ∀ q, (runStepsAt solverInstrAt q init).input = packedInput Q := by
      intro q
      have h := runStepsAt_input solverInstrAt q init
      simpa [init, ramInitState] using h
    refine ⟨steps, tailFinal, prefixLoads ++ ramCheckRowsLoads params n 0 (by omega),
      ?_, hfull, hpcTail, hstatusTail, hinputTail, houtputTail, hloadsFull,
      ?_, hstoresFull, hnewtonFull, hfactor, hordered, ?_⟩
    · dsimp [steps]
      unfold ramCheckOuterStepsBound at htailBound
      omega
    · exact ⟨suffix, by simp [prefixLoads], hloadLength, hloadCoord⟩
    · intro q hq
      have hpcq := solverInstrAt_run_pc_lt q init (by
        change 0 < progLenSolver
        decide)
      have hctrlq := hctrl q hq
      have hcodeq := statusCode_le (runStepsAt solverInstrAt q init).st
      have hbaseq : 8192 ≤ ctrlBound n w := le_max_left _ _
      have hlen : progLenSolver = 1261 := rfl
      have hwordq : ramControlWord (runStepsAt solverInstrAt q init) <
          ctrlBound n w := by
        unfold ramControlWord
        omega
      have hinputq := hinput q
      have hstatusq : (runStepsAt solverInstrAt q init).st = RamStatus.running ∨
          q = steps := by
        by_cases hlt : q < steps
        · exact Or.inl (hprefixRun q hlt)
        · exact Or.inr (by omega)
      refine ⟨hpcq, hctrlq, hwordq, hinputq, ?_, hstatusq⟩
      rcases hstatusq with hr | hfinal
      · intro hfault
        rw [hr] at hfault
        cases hfault
      · have hfinalState : runStepsAt solverInstrAt q init = tailFinal := by
          rw [hfinal]
          exact hfull
        rw [hfinalState, hstatusTail]
        decide

end Dyadic.RankOne
