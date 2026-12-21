module

public import Dyadic.RankOne.RamDiagCopy
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-! ## Linking content dispatch to parameter selection

The linked program replaces the active halt at `pcActiveHalt = 40` by a
charged jump to the parameter selection entry `pcDEntry = 375`, delegating everywhere
else to `ramInstrAt2` (hence to `ramInstrAt` below label 71). The content
certificate `ramContent_correct` is split immediately before its final
halt step; the linked execution then continues in the same run to the
first parameter-selection exit (496/498), with the Newton-entry counter
transported along the same trace. The zero-form execution is unchanged. -/

theorem ramInstrAt2_activeHalt : ramInstrAt pcActiveHalt = .haltA := rfl

theorem ramInstrAt2_at_activeHalt : ramInstrAt2 pcActiveHalt = .haltA := by
  rw [ramInstrAt2_of_lt (by decide)]
  rfl

/-- The linked jump target lies inside the combined program, and every
linked fetch from an in-program label has an in-program target (the
`pc = 40` case is the new jump; all other labels delegate to
`ramInstrAt2`, whose targets are bounded by
`ramInstrAt2_jumpTarget_lt`). -/
theorem pcDEntry_le_progLen2 : pcDEntry ≤ progLen2 := by decide

theorem linkedInstrAt2_jumpTarget_le {pc : ℕ} (hpc : pc < progLen2) :
    (match linkedInstrAt2 pc with
      | .jump t => t
      | .jumpIfC _ t => t
      | _ => 0) ≤ progLen2 := by
  by_cases h : pc = pcActiveHalt
  · rw [h, linkedInstrAt2_activeHalt]
    exact pcDEntry_le_progLen2
  · rw [linkedInstrAt2_of_ne h]
    exact le_of_lt (ramInstrAt2_jumpTarget_lt pc hpc)

/-- One content step from a label below 71 stays below 71. -/
theorem ramInstrAt_step_pc_lt {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc < ramProgLen) :
    (stepAt ramInstrAt s).pc < ramProgLen := by
  have hpc71 : s.pc < 71 := hpc
  show (stepAt ramInstrAt s).pc < 71
  rcases stepAt_pc_cases hrun with h | h | ⟨t, hh, ht⟩ | ⟨c, t, hh, ht⟩
  · by_cases h70 : s.pc = 70
    · have e := stepAt_haltA hrun (show ramInstrAt s.pc = .haltA by rw [h70]; rfl)
      have epc := congrArg RamState.pc e
      rw [h] at epc
      have epc2 : s.pc + 1 = s.pc := epc
      omega
    · omega
  · rw [h]; exact hpc
  · rw [ht]
    have h2 := ramInstrAt_jumpTarget_lt s.pc hpc
    rw [hh] at h2
    exact h2
  · rw [ht]
    have h2 := ramInstrAt_jumpTarget_lt s.pc hpc
    rw [hh] at h2
    exact h2

/-- Content executions starting below 71 never leave the content label range. -/
theorem ramInstrAt_run_pc_lt {n w : ℕ} :
    ∀ (t : ℕ) (s : RamState n w), s.pc < ramProgLen →
      (runStepsAt ramInstrAt t s).pc < ramProgLen := by
  intro t
  induction t with
  | zero => intro s hs; exact hs
  | succ t ih =>
      intro s hs
      rw [runStepsAt_succ]
      by_cases hrun : s.st = RamStatus.running
      · exact ih (stepAt ramInstrAt s) (ramInstrAt_step_pc_lt hrun hs)
      · rw [stepAt_of_not_running hrun]
        exact ih s hs

/-- The only `haltZ` label below 71 is `pcZeroDone`. -/
theorem ramInstrAt_eq_pcZeroDone_of_haltZ {pc : ℕ} (hpc : pc < ramProgLen)
    (hh : ramInstrAt pc = .haltZ) : pc = pcZeroDone := by
  have hdec : ∀ pc, pc < ramProgLen → ramInstrAt pc = .haltZ → pc = pcZeroDone := by
    decide
  exact hdec pc hpc hh

/-- Exit-zero characterization of one step (analogue of the haltA lemma). -/
theorem stepAt_st_eq_exitZero_iff {n w : ℕ} {prog : ℕ → Instr}
    {s : RamState n w} (hrun : s.st = RamStatus.running) :
    (stepAt prog s).st = RamStatus.exitZero ↔ prog s.pc = .haltZ := by
  unfold stepAt
  rw [ite_eq_left hrun]
  cases h : prog s.pc <;> dsimp only [] <;> (try split) <;> (try split) <;>
    simp_all [ramNextPc, ramFaultedState]

/-- On a trace that runs strictly before `t` and does not end in
`exitActive`, the active-halt label is never visited at a strict prefix:
visiting it would halt on the next step. -/
theorem pc_ne_activeHalt_of_running {n w : ℕ} {prog : ℕ → Instr}
    {t : ℕ} {s y : RamState n w}
    (hfetch : prog pcActiveHalt = .haltA)
    (hrun : ∀ q, q < t → (runStepsAt prog q s).st = RamStatus.running)
    (hfin : runStepsAt prog t s = y)
    (hy : y.st = RamStatus.running ∨ y.st = RamStatus.exitZero)
    (q : ℕ) (hq : q < t) :
    (runStepsAt prog q s).pc ≠ pcActiveHalt := by
  intro hpc40
  have hstep : runStepsAt prog (q + 1) s =
      { runStepsAt prog q s with st := RamStatus.exitActive } := by
    rw [runStepsAt_succ']
    exact stepAt_haltA (hrun q hq) (by rw [hpc40]; exact hfetch)
  have hst : (runStepsAt prog (q + 1) s).st = RamStatus.exitActive := by
    rw [hstep]
  by_cases hqt : q + 1 < t
  · rw [hrun (q + 1) hqt] at hst
    exact absurd hst (by decide)
  · have hqeq : q + 1 = t := by omega
    rw [hqeq, hfin] at hst
    rcases hy with h | h <;> rw [h] at hst <;> exact absurd hst (by decide)

/-- Split the active branch of the content program immediately before its halt step:
the predecessor runs at `pcActiveHalt` and agrees with the terminal
state on every field except the status. -/
theorem active_preHalt_state {n w : ℕ} {tI : ℕ} {s y : RamState n w}
    (htI : 1 ≤ tI)
    (hfin : runStepsAt ramInstrAt tI s = y)
    (hyst : y.st = RamStatus.exitActive)
    (hpcy : y.pc = pcActiveHalt)
    (hrun : ∀ q, q < tI → (runStepsAt ramInstrAt q s).st = RamStatus.running) :
    ∃ p : RamState n w,
      runStepsAt ramInstrAt (tI - 1) s = p ∧ p.pc = pcActiveHalt ∧
      p.st = RamStatus.running ∧ stepAt ramInstrAt p = y ∧
      p.ctrl = y.ctrl ∧ p.data = y.data ∧ p.input = y.input ∧
      p.output = y.output := by
  obtain ⟨t', rfl⟩ : ∃ t', tI = t' + 1 := ⟨tI - 1, by omega⟩
  have hrp := hrun t' (by omega)
  have hstepEq : stepAt ramInstrAt (runStepsAt ramInstrAt t' s) = y := by
    rw [← runStepsAt_succ']
    exact hfin
  have hfetch : ramInstrAt (runStepsAt ramInstrAt t' s).pc = .haltA :=
    (stepAt_st_eq_exitActive_iff hrp).mp (by rw [hstepEq]; exact hyst)
  have hstep := stepAt_haltA hrp hfetch
  rw [hstepEq] at hstep
  refine ⟨runStepsAt ramInstrAt t' s, by rw [Nat.add_sub_cancel], ?_, hrp, hstepEq,
    ?_, ?_, ?_, ?_⟩
  · have e := congrArg RamState.pc hstep
    rw [hpcy] at e
    exact e.symm
  · exact (congrArg RamState.ctrl hstep).symm
  · exact (congrArg RamState.data hstep).symm
  · exact (congrArg RamState.input hstep).symm
  · exact (congrArg RamState.output hstep).symm

/-- The linked step at the handoff state: a charged jump to `pcDEntry`,
preserving status, registers, data, input and output, with no memory
events. -/
theorem linked_stepAt_jump {n w : ℕ} {p : RamState n w}
    (hrun : p.st = RamStatus.running) (hpc : p.pc = pcActiveHalt) :
    stepAt linkedInstrAt2 p = { p with pc := pcDEntry } ∧
    loadAddrsAt linkedInstrAt2 1 p = [] ∧
    storeAddrsAt linkedInstrAt2 1 p = [] := by
  have hfetch : linkedInstrAt2 p.pc = .jump pcDEntry := by
    rw [hpc]; exact linkedInstrAt2_activeHalt
  refine ⟨stepAt_jump hrun hfetch, ?_, ?_⟩
  · rw [loadAddrsAt_succ, ite_eq_left hrun]
    simp only [hfetch]
    simp [loadAddrsAt]
  · rw [storeAddrsAt_succ, ite_eq_left hrun]
    simp only [hfetch]
    simp [storeAddrsAt]

/-- Register layout at the first parameter-selection exit
(496/498), packaged for the candidate phase: running status, immutable
input, empty output, bounded controls and the exact branch payload
disjunction of `ramD_correct` at content `e`. -/
structure ParamExit {n w e : ℕ} (Q : FormalQuadraticForm n w) (he : e ≤ w)
    (s : RamState n w) : Prop where
  hst : s.st = RamStatus.running
  hinput : s.input = packedInput Q
  houtput : s.output = []
  hbd : CtrlBounded s
  hdisj : ((∃ (i' j' : Fin n) (t u : ZMod (2 ^ (w - e))),
      computeParamsAt Q e he = some (.oddCross i' j' t u) ∧
      s.pc = 496 ∧ s.ctrl rDiff = 0 ∧ s.ctrl rI = i'.val ∧
      s.ctrl rRowEnd = j'.val ∧
      s.data dSh1 = enc w t ∧ s.data dOne = enc w u ∧
      s.ctrl rM = w - e ∧ s.ctrl rE = e ∧ s.ctrl rW = w ∧
      s.ctrl rN = n ∧ s.ctrl rOne = 1 ∧ s.data dZero = BitVec.ofNat w 0) ∨
    (∃ (i' : Fin n) (aInv : ZMod (2 ^ (w - e))),
      computeParamsAt Q e he = some (.diagonalZero i' aInv) ∧
      s.pc = 496 ∧ s.ctrl rDiff = 1 ∧ s.ctrl rI = i'.val ∧
      s.ctrl rRowEnd = w - e ∧
      s.data dAcc = enc w aInv ∧ s.data dOne = enc w aInv ∧
      s.ctrl rM = w - e ∧ s.ctrl rE = e ∧ s.ctrl rW = w ∧
      s.ctrl rN = n ∧ s.ctrl rOne = 1 ∧ s.data dZero = BitVec.ofNat w 0) ∨
    (∃ (i' j' : Fin n) (aInv : ZMod (2 ^ (w - e))) (s0 : ℕ)
        (hsle : s0 + s0 ≤ w - e) (rootInv : ZMod (2 ^ ((w - e) - (s0 + s0)))),
      computeParamsAt Q e he =
        some (.diagonalSquare i' j' aInv s0 hsle rootInv) ∧
      s.pc = 496 ∧ s.ctrl rDiff = 2 ∧ s.ctrl rI = i'.val ∧
      s.ctrl rRowEnd = j'.val ∧ s.ctrl rLo = s0 ∧
      s.data dAcc = enc w aInv ∧ s.data dOne = enc w rootInv ∧
      s.ctrl rM = w - e ∧ s.ctrl rE = e ∧ s.ctrl rW = w ∧
      s.ctrl rN = n ∧ s.ctrl rOne = 1 ∧ s.data dZero = BitVec.ofNat w 0) ∨
    (computeParamsAt Q e he = none ∧
      s.pc = 498 ∧
      s.ctrl rM = w - e ∧ s.ctrl rE = e ∧ s.ctrl rW = w ∧
      s.ctrl rN = n ∧ s.ctrl rOne = 1 ∧ s.data dZero = BitVec.ofNat w 0))

/-- Single continuous execution from `ramInitState` through parameter
selection on the linked program: the zero-form run is unchanged, and the
active run crosses the handoff jump at `pcActiveHalt` (charged one step)
into the parameter block, reaching the first parameter exit (496/498) with
the same decoded result, exact load/store traces and Newton-entry count
bounds as `ramD_correct`, all on the one linked trace. -/
theorem ramLinked_correct {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    ∃ (steps : ℕ) (y : RamState n w),
      runStepsAt linkedInstrAt2 steps (ramInitState n w (packedInput Q)) = y ∧
      y.input = packedInput Q ∧ CtrlBounded y ∧
      (∀ qq, qq < steps →
        (runStepsAt linkedInstrAt2 qq (ramInitState n w (packedInput Q))).st =
          RamStatus.running) ∧
      ((formContent Q = w ∧
        steps ≤ 21 + 18 * n + 6 * triangular n + 11 * Nat.clog 2 w ∧
        y.st = RamStatus.exitZero ∧ y.pc = pcZeroDone ∧
        y.output = Dyadic.RamFinish.zeroScalarPairs n w ∧
        storeAddrsAt linkedInstrAt2 steps (ramInitState n w (packedInput Q)) =
          List.range (2 * n) ∧
        loadAddrsAt linkedInstrAt2 steps (ramInitState n w (packedInput Q)) =
          List.range (triangular n) ∧
        newtonEntriesAt linkedInstrAt2 steps
          (ramInitState n w (packedInput Q)) = 0) ∨
      (formContent Q ≠ w ∧
        steps ≤ 2021 + 1018 * n + 506 * triangular n + 511 * Nat.clog 2 w ∧
        (ParamExit Q (formContent_le_width Q) y ∧
          ((y.ctrl rDiff = 0 ∧ y.pc = 496 ∧
              newtonEntriesAt linkedInstrAt2 steps
                (ramInitState n w (packedInput Q)) = 1) ∨
            (y.ctrl rDiff = 1 ∧ y.pc = 496 ∧
              newtonEntriesAt linkedInstrAt2 steps
                (ramInitState n w (packedInput Q)) = 1) ∨
            (y.ctrl rDiff = 2 ∧ y.pc = 496 ∧
              newtonEntriesAt linkedInstrAt2 steps
                (ramInitState n w (packedInput Q)) =
                (if (w - formContent Q) - (y.ctrl rLo + y.ctrl rLo) < 3
                  then 1 else 2)) ∨
            (y.pc = 498 ∧
              newtonEntriesAt linkedInstrAt2 steps
                (ramInitState n w (packedInput Q)) ≤ 1)) ∧
          newtonEntriesAt linkedInstrAt2 steps
            (ramInitState n w (packedInput Q)) ≤ 2) ∧
        y.output = [] ∧
        storeAddrsAt linkedInstrAt2 steps (ramInitState n w (packedInput Q)) =
          [] ∧
        (∃ L, loadAddrsAt linkedInstrAt2 steps
            (ramInitState n w (packedInput Q)) =
            List.range (triangular n) ++ L ∧
          L.length ≤ triangular n + 100 * n ∧
          ∀ x ∈ L, ∃ i' j' : Fin n, x = triAddr n i'.val j'.val) ∧
        (∃ (tpre : ℕ) (p : RamState n w),
          runStepsAt linkedInstrAt2 tpre (ramInitState n w (packedInput Q)) = p ∧
          p.pc = pcActiveHalt ∧ p.st = RamStatus.running ∧
          stepAt linkedInstrAt2 p = { p with pc := pcDEntry } ∧
          tpre + 1 ≤ steps ∧
          newtonEntriesAt linkedInstrAt2 tpre
            (ramInitState n w (packedInput Q)) = 0))) := by
  classical
  obtain ⟨tI, yI, hbI1, -, hfinI, hbdI, -, hinputI, hloadsI, -, hzeroI,
    hactiveI, hminI⟩ :=
    Dyadic.RamSolverContent.ramContent_correct hn hw Q
  have hpc_lt : ∀ q, q ≤ tI →
      (runStepsAt ramInstrAt q (ramInitState n w (packedInput Q))).pc <
        ramProgLen :=
    fun q _ => ramInstrAt_run_pc_lt q _ (show (0 : ℕ) < 71 from by decide)
  have htI : 1 ≤ tI := by
    by_contra hlt
    have hlt0 : tI < 1 := by omega
    interval_cases tI
    rw [show runStepsAt ramInstrAt 0 (ramInitState n w (packedInput Q)) =
      ramInitState n w (packedInput Q) from rfl] at hfinI
    by_cases hfw : formContent Q = w
    · obtain ⟨hstZ, -, -, -, -⟩ := hzeroI hfw
      rw [← hfinI] at hstZ
      have hstinit : (ramInitState n w (packedInput Q)).st =
          RamStatus.running := rfl
      rw [hstinit] at hstZ
      exact absurd hstZ (by decide)
    · obtain ⟨hact, -, -, -, -, -⟩ := hactiveI hfw
      rw [← hfinI] at hact
      have hstinit : (ramInitState n w (packedInput Q)).st =
          RamStatus.running := rfl
      have hstinit2 := hact.hst
      rw [hstinit] at hstinit2
      exact absurd hstinit2 (by decide)
  by_cases hfw : formContent Q = w
  · -- Zero-form run: unchanged by the linked fetch.
    obtain ⟨hstZ, houtZ, -, hstoresZ, -⟩ := hzeroI hfw
    have hne40 : ∀ q, q < tI →
        (runStepsAt ramInstrAt q (ramInitState n w (packedInput Q))).pc ≠
          pcActiveHalt :=
      fun q hq => pc_ne_activeHalt_of_running ramInstrAt2_activeHalt hminI
        hfinI (Or.inr hstZ) q hq
    have hfetch : ∀ q, q < tI →
        ramInstrAt (runStepsAt ramInstrAt q
            (ramInitState n w (packedInput Q))).pc =
          linkedInstrAt2 (runStepsAt ramInstrAt q
            (ramInitState n w (packedInput Q))).pc := by
      intro q hq
      rw [linkedInstrAt2_of_ne (hne40 q hq),
        ramInstrAt2_of_lt (hpc_lt q (le_of_lt hq))]
    obtain ⟨hstateZ, hloadsZ, hstoresZ', hentriesZ⟩ :=
      runStepsAt_agree_of_fetch_agree tI (ramInitState n w (packedInput Q)) hfetch
    have hstateEq : ∀ q, q ≤ tI →
        runStepsAt linkedInstrAt2 q (ramInitState n w (packedInput Q)) =
          runStepsAt ramInstrAt q (ramInitState n w (packedInput Q)) :=
      fun q hq => ((runStepsAt_agree_of_fetch_agree q
        (ramInitState n w (packedInput Q))
        (fun u hu => hfetch u (lt_of_lt_of_le hu hq))).1).symm
    have hpcZ : yI.pc = pcZeroDone := by
      obtain ⟨t', rfl⟩ : ∃ t', tI = t' + 1 := ⟨tI - 1, by omega⟩
      have hrp := hminI t' (by omega)
      have hstepEq : stepAt ramInstrAt
          (runStepsAt ramInstrAt t' (ramInitState n w (packedInput Q))) = yI := by
        rw [← runStepsAt_succ']
        exact hfinI
      have hfetchZ := (stepAt_st_eq_exitZero_iff hrp).mp
        (by rw [hstepEq]; exact hstZ)
      have hstepZ := stepAt_haltZ hrp hfetchZ
      rw [hstepEq] at hstepZ
      have epc := congrArg RamState.pc hstepZ
      have hlt : (runStepsAt ramInstrAt t'
          (ramInitState n w (packedInput Q))).pc < ramProgLen :=
        hpc_lt t' (by omega)
      have h70 := ramInstrAt_eq_pcZeroDone_of_haltZ hlt hfetchZ
      rw [epc]
      exact h70
    have hentZ : newtonEntriesAt linkedInstrAt2 tI
        (ramInitState n w (packedInput Q)) = 0 := by
      rw [← hentriesZ]
      exact newtonEntriesAt_eq_zero_of_pc_ne ramInstrAt tI _ (fun q hq => by
        have h1 : (runStepsAt ramInstrAt q
            (ramInitState n w (packedInput Q))).pc < 71 :=
          hpc_lt q (le_of_lt hq)
        omega)
    refine ⟨tI, yI, by rw [← hstateZ]; exact hfinI, hinputI, hbdI, ?_,
      Or.inl ⟨hfw, hbI1, hstZ, hpcZ, houtZ,
        by rw [← hstoresZ']; exact hstoresZ,
        by rw [← hloadsZ]; exact hloadsI, hentZ⟩⟩
    intro qq hqq
    rw [hstateEq qq (le_of_lt hqq)]
    exact hminI qq hqq
  · -- Active run: split before the halt, jump, and continue with parameter selection.
    obtain ⟨hactEntry, hstY, hrMI, houtY, hstoresY, -⟩ := hactiveI hfw
    obtain ⟨p, hpfin, hppc, hpst, -, hpctrl, hpdata, hpinput, hpoutput⟩ :=
      active_preHalt_state htI hfinI hstY hactEntry.hpc hminI
    have hne40 : ∀ q, q < tI - 1 →
        (runStepsAt ramInstrAt q (ramInitState n w (packedInput Q))).pc ≠
          pcActiveHalt :=
      fun q hq => pc_ne_activeHalt_of_running ramInstrAt2_activeHalt
        (fun u hu => hminI u (by omega)) hpfin (Or.inl hpst) q hq
    have hfetchPre : ∀ q, q < tI - 1 →
        ramInstrAt (runStepsAt ramInstrAt q
            (ramInitState n w (packedInput Q))).pc =
          linkedInstrAt2 (runStepsAt ramInstrAt q
            (ramInitState n w (packedInput Q))).pc := by
      intro q hq
      rw [linkedInstrAt2_of_ne (hne40 q hq),
        ramInstrAt2_of_lt (hpc_lt q (by omega))]
    obtain ⟨hstatePre, hloadsPre, hstoresPre, hentriesPre⟩ :=
      runStepsAt_agree_of_fetch_agree (tI - 1) (ramInitState n w (packedInput Q))
        hfetchPre
    have hlinkedPre : runStepsAt linkedInstrAt2 (tI - 1)
        (ramInitState n w (packedInput Q)) = p :=
      hstatePre.symm.trans hpfin
    obtain ⟨hjumpStep, hjumpLoads, hjumpStores⟩ := linked_stepAt_jump hpst hppc
    -- content load/store traces at the pre-halt cut (the halt step is silent).
    have hload1p : loadAddrsAt ramInstrAt 1 p = [] := by
      rw [loadAddrsAt_succ, ite_eq_left hpst]
      simp only [show ramInstrAt p.pc = .haltA by rw [hppc]; exact ramInstrAt2_activeHalt]
      simp [loadAddrsAt]
    have hstore1p : storeAddrsAt ramInstrAt 1 p = [] := by
      rw [storeAddrsAt_succ, ite_eq_left hpst]
      simp only [show ramInstrAt p.pc = .haltA by rw [hppc]; exact ramInstrAt2_activeHalt]
      simp [storeAddrsAt]
    have hloadsPre0 : loadAddrsAt ramInstrAt (tI - 1)
        (ramInitState n w (packedInput Q)) = List.range (triangular n) := by
      have h := hloadsI
      rw [show tI = (tI - 1) + 1 from (Nat.sub_add_cancel htI).symm,
        loadAddrsAt_add, hpfin, hload1p] at h
      simpa using h
    have hstoresPre0 : storeAddrsAt ramInstrAt (tI - 1)
        (ramInitState n w (packedInput Q)) = [] := by
      have h := hstoresY
      rw [show tI = (tI - 1) + 1 from (Nat.sub_add_cancel htI).symm,
        storeAddrsAt_add, hpfin, hstore1p] at h
      simpa using h
    have hentPre0 : newtonEntriesAt linkedInstrAt2 (tI - 1)
        (ramInitState n w (packedInput Q)) = 0 := by
      rw [← hentriesPre]
      exact newtonEntriesAt_eq_zero_of_pc_ne ramInstrAt (tI - 1) _ (fun q hq => by
        have h1 : (runStepsAt ramInstrAt q
            (ramInitState n w (packedInput Q))).pc < 71 :=
          hpc_lt q (by omega)
        omega)
    -- Parameter selection entry facts at the jumped-to state.
    set p' : RamState n w := { p with pc := pcDEntry } with hp'
    have hp'N : p'.ctrl rN = n := (congrFun hpctrl rN).trans hactEntry.hrN
    have hp'One : p'.ctrl rOne = 1 := (congrFun hpctrl rOne).trans hactEntry.hrOne
    have hp'E : p'.ctrl rE = formContent Q :=
      (congrFun hpctrl rE).trans hactEntry.hrE
    have hp'M : p'.ctrl rM = w - formContent Q :=
      (congrFun hpctrl rM).trans hrMI
    have hp'W : p'.ctrl rW = w := (congrFun hpctrl rW).trans hactEntry.hrW
    have hp'Zero : p'.data dZero = BitVec.ofNat w 0 :=
      (congrFun hpdata dZero).trans hactEntry.hdZero
    have hp'input : p'.input = packedInput Q :=
      hpinput.trans hactEntry.hinput
    have hp'output : p'.output = [] := hpoutput.trans houtY
    have hp'bd : CtrlBounded p' := by
      have hce : p'.ctrl = yI.ctrl := hpctrl
      intro c
      rw [hce]
      exact hactEntry.hbounded c
    have hhe : formContent Q < w := by
      rw [← hactEntry.hrE]
      exact hactEntry.hrE_lt
    obtain ⟨stepsD, yD, hboundD, hfinD, hdisjD, hstD, hloadsD, hstoresD,
      hinputD, houtputD, hbdD, hminD, hentdisjD, hle2D⟩ :=
      ramD_correct hn hw hhe Q p' hpst rfl hp'N hp'One hp'E hp'M hp'W hp'Zero
        hp'input hp'output hp'bd
    obtain ⟨LD, hLDLEq, hLDlen, hLDmem⟩ := hloadsD
    -- Transfer the parameter selection trace to the linked fetch (PC 40 is never visited).
    have hne40D : ∀ q, q < stepsD →
        (runStepsAt ramInstrAt2 q p').pc ≠ pcActiveHalt :=
      fun q hq => pc_ne_activeHalt_of_running ramInstrAt2_at_activeHalt hminD
        hfinD (Or.inl hstD) q hq
    have hfetchD : ∀ q, q < stepsD →
        ramInstrAt2 (runStepsAt ramInstrAt2 q p').pc =
          linkedInstrAt2 (runStepsAt ramInstrAt2 q p').pc := by
      intro q hq
      rw [linkedInstrAt2_of_ne (hne40D q hq)]
    obtain ⟨hstateD, hloadsDsim, hstoresDsim, hentriesDsim⟩ :=
      runStepsAt_agree_of_fetch_agree stepsD p' hfetchD
    have hent1p : newtonEntriesAt linkedInstrAt2 1 p = 0 := by
      have hnot : ¬(p.st = RamStatus.running ∧ p.pc = 71) :=
        fun h => by rw [hppc] at h; exact absurd h.2 (by decide)
      rw [newtonEntriesAt_succ, ite_eq_right hnot, newtonEntriesAt_zero_state]
    have hentTot : newtonEntriesAt linkedInstrAt2 ((tI - 1) + 1 + stepsD)
        (ramInitState n w (packedInput Q)) =
        newtonEntriesAt ramInstrAt2 stepsD p' := by
      rw [newtonEntriesAt_add, newtonEntriesAt_add, runStepsAt_succ', hlinkedPre,
        hjumpStep, ← hentriesDsim, hentPre0, hent1p]
      omega
    refine ⟨(tI - 1) + 1 + stepsD, yD, ?_,
      hinputD.trans hp'input, hbdD, ?_,
      Or.inr ⟨hfw, by omega, ⟨⟨hstD, hinputD.trans hp'input, houtputD, hbdD, hdisjD⟩, ?_, ?_⟩, houtputD, ?_, ?_, ?_⟩⟩
    · rw [runStepsAt_add, runStepsAt_succ', hlinkedPre, hjumpStep,
        ← hstateD]
      exact hfinD
    · intro qq hqq
      by_cases h1 : qq < tI - 1
      · have hqeq := (runStepsAt_agree_of_fetch_agree qq
          (ramInitState n w (packedInput Q))
          (fun u hu => hfetchPre u (by omega))).1
        rw [← hqeq]
        exact hminI qq (by omega)
      · by_cases h2 : qq = tI - 1
        · subst h2
          rw [hlinkedPre]
          exact hpst
        · rw [show qq = ((tI - 1) + 1) + (qq - ((tI - 1) + 1)) by omega,
            runStepsAt_add, runStepsAt_succ', hlinkedPre, hjumpStep]
          have hqeq := (runStepsAt_agree_of_fetch_agree (qq - ((tI - 1) + 1)) p'
            (fun u hu => hfetchD u (by omega))).1
          rw [← hqeq]
          exact hminD _ (by omega)
    · rcases hentdisjD with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2, by rw [hentTot]; exact h3⟩
      · exact Or.inr (Or.inl ⟨h1, h2, by rw [hentTot]; exact h3⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by rw [hentTot]; exact h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, by rw [hentTot]; exact h2⟩))
    · rw [hentTot]; exact hle2D
    · rw [storeAddrsAt_add, storeAddrsAt_add, runStepsAt_succ', hlinkedPre,
        hjumpStep, ← hstoresPre, hstoresPre0, hjumpStores,
        ← hstoresDsim, hstoresD]
      rfl
    · refine ⟨LD, ?_, hLDlen, hLDmem⟩
      rw [loadAddrsAt_add, loadAddrsAt_add, runStepsAt_succ', hlinkedPre,
        hjumpStep, ← hloadsPre, hloadsPre0, hjumpLoads,
        ← hloadsDsim, hLDLEq, List.append_nil]
    · exact ⟨tI - 1, p, hlinkedPre, hppc, hpst, hjumpStep, by omega, hentPre0⟩

end Dyadic.RankOne
