module

public import Dyadic.RankOne.RamEmit
public import Dyadic.RankOne.RamSolver
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-- Decode terminal output words using only their physical word values. An
odd trailing word is discarded; certified emitter outputs are even-length. -/
def ramDecodeWord {w : ℕ} (word : BitVec w) : Rw w := (word.toNat : Rw w)

def ramDecodeOutput {w : ℕ} : List (BitVec w) → List (Rw w × Rw w)
  | left :: right :: tail =>
      (ramDecodeWord left, ramDecodeWord right) :: ramDecodeOutput tail
  | _ => []

theorem ramDecodeWord_enc {w : ℕ} (x : Rw w) :
    ramDecodeWord (enc w x) = x := by
  unfold ramDecodeWord
  rw [enc_toNat (Nat.le_refl w) x]
  exact ZMod.natCast_zmod_val x

theorem ramDecodeOutput_flatMap_enc {w : ℕ}
    (pairs : List (Rw w × Rw w)) :
    ramDecodeOutput (pairs.flatMap fun p => [enc w p.1, enc w p.2]) = pairs := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
      simp [ramDecodeOutput, ramDecodeWord_enc, ih]

theorem ramDecodeOutput_emitPrefix {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) :
    ramDecodeOutput (ramEmitOutputPrefix Q he hstrict params n (Nat.le_refl n)) =
      candidateEmitExpected Q he hstrict params n (Nat.le_refl n) := by
  change ramDecodeOutput
      ((candidateEmitExpected Q he hstrict params n (Nat.le_refl n)).flatMap
        (fun p => [enc w p.1, enc w p.2])) = _
  exact ramDecodeOutput_flatMap_enc _

/-- Continue a successful parameter-selection state through checker setup,
the complete triangular check, the streaming output loop and its real halt.
All three phases are composed on the same machine state and trace. -/
theorem ramSolver_checkerEmitSuccessFromParamExit {n w e : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (params : CandidateBranch n (w - e))
    {s : RamState n w} (hparam : ParamExit Q he.le s)
    (hparams : computeParamsAt Q e (le_of_lt he) = some params)
    (hcheck : candidateCheck (activeFormAt Q e he.le)
      (evalLMLeft Q he.le params) (evalLMRight Q he.le params) = true) :
    ∃ (steps : ℕ) (out : RamState n w),
      steps ≤ 24 + ramCheckOuterStepsBound n + 300 * n ∧
      runStepsAt solverInstrAt steps s = out ∧
      out.pc = 907 ∧ out.st = RamStatus.exitZero ∧
      out.output = ramEmitOutputPrefix Q he.le he params n (Nat.le_refl n) ∧
      loadAddrsAt solverInstrAt steps s =
        ramCheckRowsLoads params n 0 (by omega) ++
          ramEmitLoadsFrom params n 0 (by omega) ∧
      storeAddrsAt solverInstrAt steps s = List.range (2 * n) ∧
      newtonEntriesAt solverInstrAt steps s = 0 ∧
      runningPcVisitsAt solverInstrAt 913 steps s = n ∧
      ∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running ∧
        (runStepsAt solverInstrAt q s).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q s) := by
  have hnonempty : computeParamsAt Q e (le_of_lt he) ≠ none := by
    rw [hparams]
    simp
  obtain ⟨selected, setup, start, hselected, hsetup, hsetupBound,
      hstart, hsetupLoads, hsetupStores, hsetupNewton, hsetupSafe⟩ :=
    ramCheckStartContext_of_paramExit he Q hparam hnonempty
  have hselectedEq : selected = params := by
    have h := hselected.symm.trans hparams
    exact Option.some.inj h
  subst selected
  obtain ⟨checkSteps, checked, hcheckBound, hcheckSeg, hcheckPc,
      hcheckLo, hcheckFlag⟩ :=
    ramCheckOuterRows_candidateCheck hn hw he Q params start
      hstart.rowZero hstart.running hstart.pc hstart.flag
      hstart.persistent hstart.bounded
  have hflagChecked : checked.data dZero = BitVec.ofNat w 1 := by
    rw [hcheckFlag, hcheck]
    simp [ramCheckFlagEncoding]
  have hctxChecked : RamCheckPersistent he Q params checked := by
    apply hstart.persistent.throughSegment hcheckSeg
    · decide
    · decide
  obtain ⟨emitSteps, out, hemitBound, hemit, hhaltPc, hhaltStatus,
      _, _, hout, hemLoads, hemStores, hemNewton, hemVisit913, hemSafe⟩ :=
    ramEmitSuccessFrom901 hn hw he Q params hcheckSeg.endpointRunning
      hcheckPc hflagChecked hctxChecked hcheckSeg.endpointBounded
  let tailSteps := checkSteps + emitSteps
  let steps := setup + tailSteps
  have htail : runStepsAt solverInstrAt tailSteps start = out := by
    dsimp [tailSteps]
    rw [runStepsAt_add, hcheckSeg.execution]
    exact hemit
  have hfull : runStepsAt solverInstrAt steps s = out := by
    dsimp [steps, tailSteps]
    rw [runStepsAt_add, hsetup]
    exact htail
  have hloads : loadAddrsAt solverInstrAt steps s =
      ramCheckRowsLoads params n 0 (by omega) ++
        ramEmitLoadsFrom params n 0 (by omega) := by
    dsimp [steps, tailSteps]
    rw [loadAddrsAt_add, hsetup, hsetupLoads, loadAddrsAt_add,
      hcheckSeg.execution, hcheckSeg.exactLoads, hemLoads]
    simp
  have hstores : storeAddrsAt solverInstrAt steps s = List.range (2 * n) := by
    dsimp [steps, tailSteps]
    rw [storeAddrsAt_add, hsetup, hsetupStores, storeAddrsAt_add,
      hcheckSeg.execution, hcheckSeg.noStores, hemStores]
    simp
  have hnewton : newtonEntriesAt solverInstrAt steps s = 0 := by
    dsimp [steps, tailSteps]
    rw [newtonEntriesAt_add, hsetup, hsetupNewton,
      newtonEntriesAt_add, hcheckSeg.execution,
      hcheckSeg.newtonEntriesZero, hemNewton]
  have hsetupVisit913 : runningPcVisitsAt solverInstrAt 913 setup s = 0 :=
    runningPcVisitsAt_eq_zero_of_stores_empty solverInstrAt 913 setup
      (by rfl) (fun q hq => (hsetupSafe q hq).1) hsetupStores
  have hcheckVisit913 : runningPcVisitsAt solverInstrAt 913 checkSteps start = 0 :=
    runningPcVisitsAt_eq_zero_of_stores_empty solverInstrAt 913 checkSteps
      (by rfl) hcheckSeg.prefixRunning hcheckSeg.noStores
  have hvisits913 : runningPcVisitsAt solverInstrAt 913 steps s = n := by
    dsimp [steps, tailSteps]
    rw [runningPcVisitsAt_add, hsetup,
      runningPcVisitsAt_add, hcheckSeg.execution,
      hsetupVisit913, hcheckVisit913, hemVisit913]
    omega
  have hprefixRun : ∀ q, q < steps →
      (runStepsAt solverInstrAt q s).st = RamStatus.running := by
    intro q hq
    by_cases hpre : q < setup
    · exact (hsetupSafe q hpre).1
    · have hq1 : q = setup + (q - setup) := by omega
      have hqTail : q - setup < tailSteps := by omega
      rw [hq1, runStepsAt_add, hsetup]
      by_cases hcheckQ : q - setup < checkSteps
      · exact hcheckSeg.prefixRunning (q - setup) hcheckQ
      · have hq2 : q - setup = checkSteps + (q - setup - checkSteps) := by
          omega
        have hqEmit : q - setup - checkSteps < emitSteps := by omega
        rw [hq2, runStepsAt_add, hcheckSeg.execution]
        exact (hemSafe (q - setup - checkSteps) hqEmit).1
  have hprefixBounded :=
    ramCtrlBounded_of_runningPrefix steps s hparam.hbd hprefixRun
  have hprefix : ∀ q, q < steps →
      (runStepsAt solverInstrAt q s).st = RamStatus.running ∧
      (runStepsAt solverInstrAt q s).pc < progLenSolver ∧
      CtrlBounded (runStepsAt solverInstrAt q s) := by
    intro q hq
    refine ⟨hprefixRun q hq, ?_, hprefixBounded q (by omega)⟩
    have hsourcePc : s.pc < progLenSolver := by
      rw [paramExit_success_pc496 hparam (by rw [hparams]; simp)]
      norm_num [progLenSolver]
    exact solverInstrAt_run_pc_lt q s hsourcePc
  refine ⟨steps, out, ?_, hfull, hhaltPc, hhaltStatus, hout,
    hloads, hstores, hnewton, hvisits913, hprefix⟩
  dsimp [steps, tailSteps]
  omega

/-- Full initialization-to-halt theorem for a nonzero candidate that passes
the checker. The linked parameter execution, checker and output writes are one
continuous run of `solverInstrAt`. The observable factor list is decoded from
terminal output words only. -/
theorem ramSolver_success_trace {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    (hcontent : formContent Q ≠ w)
    (params : CandidateBranch n (w - formContent Q))
    (hparams : computeParamsAt Q (formContent Q)
      (formContent_le_width Q) = some params)
    (hcheck : candidateCheck
      (activeFormAt Q (formContent Q) (formContent_le_width Q))
      (evalLMLeft Q (formContent_le_width Q) params)
      (evalLMRight Q (formContent_le_width Q) params) = true) :
    ∃ (steps : ℕ) (out : RamState n w) (suffix : List ℕ),
      steps ≤ 2048 + 1646 * n + 827 * triangular n +
        511 * Nat.clog 2 w ∧
      runStepsAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) = out ∧
      out.pc = 907 ∧ out.st = RamStatus.exitZero ∧
      out.input = packedInput Q ∧
      out.output = ramEmitOutputPrefix Q
        (formContent_le_width Q)
        (by have hc := formContent_le_width Q; omega) params n
        (Nat.le_refl n) ∧
      orderedResultMap (factorRankOne? hn hw Q) =
        some (ramDecodeOutput out.output) ∧
      loadAddrsAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) =
          (List.range (triangular n) ++ suffix) ++
            (ramCheckRowsLoads params n 0 (by omega) ++
              ramEmitLoadsFrom params n 0 (by omega)) ∧
      suffix.length ≤ triangular n + 100 * n ∧
      (∀ x ∈ suffix, ∃ i j : Fin n, x = triAddr n i.val j.val) ∧
      storeAddrsAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) = List.range (2 * n) ∧
      newtonEntriesAt solverInstrAt steps
        (ramInitState n w (packedInput Q)) ≤ 2 ∧
      runningPcVisitsAt solverInstrAt 913 steps
        (ramInitState n w (packedInput Q)) = n ∧
      ∀ q, q ≤ steps →
        (runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q
          (ramInitState n w (packedInput Q))) ∧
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
  · rcases hactive with ⟨hneq, hlinkedBound, hparamInfo, _,
      hlinkedStores, hloadInfo, _handoff⟩
    rcases hparamInfo with ⟨hparam, hnewtonInfo⟩
    rcases hloadInfo with ⟨linkedSuffix, hloadShape, hloadLength,
      hloadCoord⟩
    have hpcY : y.pc = 496 :=
      paramExit_success_pc496 hparam (by rw [hparams]; simp)
    have havoid := linked_prefix_avoids_496_498
      hlinkedFin hlinkedRun hparam.hst
    have hfetch : ∀ q, q < linkedSteps →
        linkedInstrAt2
            (runStepsAt linkedInstrAt2 q init).pc =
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
    have hlinkedLoads : loadAddrsAt solverInstrAt linkedSteps init =
        List.range (triangular n) ++ linkedSuffix := by
      rw [← hsim.2.1]
      exact hloadShape
    have hlinkedStoresFinal : storeAddrsAt solverInstrAt linkedSteps init = [] :=
      hsim.2.2.1.symm.trans hlinkedStores
    have hlinkedNewton : newtonEntriesAt solverInstrAt linkedSteps init ≤ 2 := by
      rw [hsim.2.2.2.symm]
      exact hnewtonInfo.2
    have he : formContent Q < w := by
      have hc := formContent_le_width Q
      omega
    obtain ⟨tailSteps, final, htailBound, htail, hterminalPc,
        hterminalStatus, houtput, htailLoads, htailStores,
        htailNewton, htailVisit913, htailSafe⟩ :=
      ramSolver_checkerEmitSuccessFromParamExit hn hw he Q params
        hparam hparams hcheck
    let steps := linkedSteps + tailSteps
    have hfull : runStepsAt solverInstrAt steps init = final := by
      dsimp [steps]
      rw [runStepsAt_add, hlinkedState]
      exact htail
    have hfinalInput : final.input = packedInput Q := by
      calc
        final.input = (runStepsAt solverInstrAt tailSteps y).input := by
          rw [htail]
        _ = y.input := runStepsAt_input solverInstrAt tailSteps y
        _ = packedInput Q := hlinkedInput
    have hloadsFull : loadAddrsAt solverInstrAt steps init =
        (List.range (triangular n) ++ linkedSuffix) ++
          (ramCheckRowsLoads params n 0 (by omega) ++
            ramEmitLoadsFrom params n 0 (by omega)) := by
      dsimp [steps]
      rw [loadAddrsAt_add, hlinkedState, hlinkedLoads, htailLoads]
    have hstoresFull : storeAddrsAt solverInstrAt steps init =
        List.range (2 * n) := by
      dsimp [steps]
      rw [storeAddrsAt_add, hlinkedState, hlinkedStoresFinal, htailStores]
      rfl
    have hnewtonFull : newtonEntriesAt solverInstrAt steps init ≤ 2 := by
      dsimp [steps]
      rw [newtonEntriesAt_add, hlinkedState, htailNewton]
      exact hlinkedNewton
    have hlinkedRunSolver : ∀ q, q < linkedSteps →
        (runStepsAt solverInstrAt q init).st = RamStatus.running := by
      intro q hq
      have hstate := runStepsAt_agree_of_fetch_agree
        (prog₁ := linkedInstrAt2) (prog₂ := solverInstrAt) q init
        (fun u hu => hfetch u (by omega))
      rw [← hstate.1]
      exact hlinkedRun q hq
    have hlinkedVisit913 : runningPcVisitsAt solverInstrAt 913 linkedSteps init = 0 :=
      runningPcVisitsAt_eq_zero_of_stores_empty solverInstrAt 913 linkedSteps
        (by rfl) hlinkedRunSolver hlinkedStoresFinal
    have hvisit913 : runningPcVisitsAt solverInstrAt 913 steps init = n := by
      dsimp [steps]
      rw [runningPcVisitsAt_add, hlinkedState,
        hlinkedVisit913, htailVisit913]
      omega
    have hstrict : formContent Q < w := he
    have hcheckExec :
        (candidateCheckExecute Q (formContent_le_width Q) hstrict params).value =
          true := by
      rw [(candidateCheckExecute_contract Q
        (formContent_le_width Q) hstrict params).1, hcheck]
    have hphase := candidatePhaseExecute_contract Q
      (formContent_le_width Q) hstrict params
    have haccepted :
        (candidatePhaseExecute Q (formContent_le_width Q) hstrict params).accepted =
          true := hphase.1.trans hcheckExec
    have hfactor := factorRankOne_candidateContinue hn hw Q hcontent
      params hparams haccepted
    let left : CoeffVector n w := fun k =>
      (candidateEmitValue Q (formContent_le_width Q) hstrict params k).1
    let right : CoeffVector n w := fun k =>
      (candidateEmitValue Q (formContent_le_width Q) hstrict params k).2
    have hdecoded : ramDecodeOutput final.output = orderedPairs left right := by
      rw [houtput, ramDecodeOutput_emitPrefix]
      exact candidateEmitExpected_eq_orderedPairsPrefix Q
        (formContent_le_width Q) hstrict params n (Nat.le_refl n)
    have hresult : orderedResultMap (factorRankOne? hn hw Q) =
        some (ramDecodeOutput final.output) := by
      rw [hfactor, orderedResultMap]
      rw [hdecoded]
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
    have hinitBounded : CtrlBounded init :=
      ramInitState_ctrlBounded n w (packedInput Q)
    have hctrl : ∀ q, q ≤ steps → CtrlBounded (runStepsAt solverInstrAt q init) :=
      ramCtrlBounded_of_runningPrefix steps init hinitBounded hprefixRun
    have hprefix : ∀ q, q ≤ steps →
        (runStepsAt solverInstrAt q init).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q init) ∧
        (runStepsAt solverInstrAt q init).input = packedInput Q ∧
        (runStepsAt solverInstrAt q init).st ≠ RamStatus.faulted ∧
        ((runStepsAt solverInstrAt q init).st = RamStatus.running ∨ q = steps) := by
      intro q hq
      have hpc := solverInstrAt_run_pc_lt q init (by
        change 0 < progLenSolver
        decide)
      have hctrlQ := hctrl q hq
      have hinputQ := runStepsAt_input solverInstrAt q init
      have hstatus : (runStepsAt solverInstrAt q init).st = RamStatus.running ∨
          q = steps := by
        by_cases hlt : q < steps
        · exact Or.inl (hprefixRun q hlt)
        · exact Or.inr (by omega)
      refine ⟨hpc, hctrlQ, ?_, ?_, hstatus⟩
      · simpa [init, ramInitState] using hinputQ
      · rcases hstatus with hr | hfinal
        · intro hfault
          rw [hr] at hfault
          cases hfault
        · have hfinalState : runStepsAt solverInstrAt q init = final := by
            rw [hfinal]
            exact hfull
          rw [hfinalState, hterminalStatus]
          decide
    have htailBound' : tailSteps ≤
        27 + 628 * n + 321 * triangular n := by
      change tailSteps ≤ 24 + (3 + 328 * n + 321 * triangular n) + 300 * n
        at htailBound
      omega
    have hstepBound : steps ≤ 2048 + 1646 * n +
        827 * triangular n + 511 * Nat.clog 2 w := by
      dsimp [steps]
      omega
    refine ⟨steps, final, linkedSuffix, ?_, hfull, hterminalPc,
      hterminalStatus, hfinalInput, houtput, hresult, hloadsFull, hloadLength,
      hloadCoord, hstoresFull, hnewtonFull, hvisit913, hprefix⟩
    exact hstepBound

end Dyadic.RankOne
