module

public import Dyadic.RankOne.RamFinish
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RamSolverContent

open Dyadic.RankOne
open Dyadic.RamScan Dyadic.RamCTZ Dyadic.RamFinish

/-- The active-exit interface: status and program counter at the active
halt, the unchanged packed input, empty output, the documented register
contents (`rN = n`, `rW = w`, `rE = formContent Q`, `rM = w - rE`,
`rOne = 1`), preserved data constants (`dZero`, `dOne`), bounded control
registers, bounded program counter, and the joint PC/status word within
the control bound. This is the complete handoff state for parameter selection: the
absorbing `exitActive` state is linked to a subsequent RAM block by the
explicit one-step handoff of `ramActive_handoff_state` (charge it as one
entry step there; no such step is executed in the content program). -/
structure ActiveEntry {n w : ℕ} (Q : FormalQuadraticForm n w)
    (s : RamState n w) : Prop where
  hpc : s.pc = pcActiveHalt
  hst : s.st = RamStatus.exitActive
  hinput : s.input = packedInput Q
  houtput : s.output = []
  hrN : s.ctrl rN = n
  hrW : s.ctrl rW = w
  hrE : s.ctrl rE = formContent Q
  hrM : s.ctrl rM = w - s.ctrl rE
  hrE_lt : s.ctrl rE < w
  hrOne : s.ctrl rOne = 1
  hdZero : s.data dZero = BitVec.ofNat w 0
  hdOne : s.data dOne = BitVec.ofNat w 1
  hbounded : CtrlBounded s
  hpc_lt : s.pc < ramProgLen
  hcontrolWord : ramControlWord s < ctrlBound n w

/-- Continuation at the active exit: an `ActiveEntry` state carries exactly
the data `activeSolverExecute` needs, with `rE = formContent Q < w`. -/
theorem ramActive_continuation {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) (y : RamState n w)
    (h : ActiveEntry Q y) :
    ∃ (he : y.ctrl rE ≤ w) (hstrict : y.ctrl rE < w),
      (activeSolverExecute Q he hstrict).observable =
        orderedResultMap (factorRankOne? hn hw Q) := by
  have he : y.ctrl rE ≤ w := by
    rw [h.hrE]
    exact formContent_le_width Q
  exact ⟨he, h.hrE_lt,
    activeSolverExecute_observable_eq_factorRankOne hn hw Q _ he h.hrE_lt h.hrE⟩

/-- Explicit handoff state for a subsequent RAM block: restart the machine
at the first new label `ramProgLen` in the running status, preserving all
registers, data, input and output. Charging this entry step (one step) is
the documented linking cost for parameter selection; the content program itself never
executes it, and the `exitActive` state is absorbing until then
(`stepAt_of_not_running`). -/
theorem ramActive_handoff_state {n w : ℕ} (Q : FormalQuadraticForm n w)
    (y : RamState n w) (h : ActiveEntry Q y) :
    ∃ y' : RamState n w, y'.pc = ramProgLen ∧
      y'.st = RamStatus.running ∧ y'.ctrl = y.ctrl ∧ y'.data = y.data ∧
      y'.input = y.input ∧ y'.output = y.output ∧
      ActiveEntry Q y := by
  exact ⟨{ y with pc := ramProgLen, st := RamStatus.running }, rfl, rfl,
    rfl, rfl, rfl, rfl, h⟩

/-- Combined RAM content certificate: one uniform program, from the
specified initial state, ORs the packed input, computes its content by
binary search, and dispatches. The same trace proves the load sequence
`[0, triangular n)`, no faults, step bounds `21 + 18n + 6N + 11·clog₂w`
and `45·(n² + clog₂w)`, and the constant 25-word writable footprint
(`ramAuxWords`, input and output excluded). -/
theorem ramContent_correct {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 21 + 18 * n + 6 * triangular n + 11 * Nat.clog 2 w ∧
      steps ≤ 45 * (n * n + Nat.clog 2 w) ∧
      runStepsAt ramInstrAt steps (ramInitState n w (packedInput Q)) = y ∧
      CtrlBounded y ∧ ramAuxWords = 25 ∧
      y.input = packedInput Q ∧
      loadAddrsAt ramInstrAt steps (ramInitState n w (packedInput Q)) =
        List.range (triangular n) ∧
      y.ctrl rE = formContent Q ∧
      (formContent Q = w →
        y.st = RamStatus.exitZero ∧ y.output = zeroScalarPairs n w ∧
        y.output.length = 2 * n ∧
        storeAddrsAt ramInstrAt steps (ramInitState n w (packedInput Q)) =
          List.range (2 * n) ∧
        orderedResultMap (factorRankOne? hn hw Q) =
          some (orderedPairs (canonicalFirstBasis n w) 0)) ∧
      (formContent Q ≠ w →
        ActiveEntry Q y ∧
        y.st = RamStatus.exitActive ∧ y.ctrl rM = w - formContent Q ∧
        y.output = [] ∧
        storeAddrsAt ramInstrAt steps (ramInitState n w (packedInput Q)) =
          [] ∧
        ∃ (he : y.ctrl rE ≤ w) (hstrict : y.ctrl rE < w),
          (activeSolverExecute Q he hstrict).observable =
            orderedResultMap (factorRankOne? hn hw Q)) ∧
      ∀ t, t < steps →
        (runStepsAt ramInstrAt t (ramInitState n w (packedInput Q))).st =
          RamStatus.running := by
  classical
  obtain ⟨y1, accB, hs1, hypc1, hyst1, hyAcc1, hyAccVal1, hyZero1, hyOne1,
    hyAddr1, hyI1, hycursor1, hyN1, hyW1, hyOneR1, hyinput1, hyout1, hybd1,
    hyloads1, hyStoresI, hyMinI⟩ :=
    ramScan_correct Q hn hw
  obtain ⟨steps2, y2, hle2, hy2, hypc2, hyst2, hyE2, hyN2, hyW2, hyOne2,
    hyAcc2, hyOne2D, hyZero2D, hyAddr2, hyinput2, hyout2, hybd2, hyloads2, hyStores2, hyMin2⟩ :=
    ramCTZ_correct accB y1 hyst1 hypc1 hyAcc1 hyZero1 hyN1 hyW1 hyOneR1
      hyout1 hybd1
  have hE2 : y2.ctrl rE = formContent Q := by
    rw [hyE2, hyAccVal1]
    rfl
  obtain ⟨steps3, y, hle3, hy3, hdisj, hyN, hyW, hyinput, hybd, hyloads3, hyMin3⟩ :=
    ramDispatch_correct hn hw y2 hyst2 hypc2
      (by rw [hyW2, hE2]; exact formContent_le_width Q) hyW2 hyN2 hyOne2
      (by rw [hyAddr2, hyAddr1]) (hyOne2D.trans hyOne1)
      (hyZero2D.trans hyZero1) hyout2 hybd2
  have haffine : (4 + 9 * n + 6 * triangular n) + steps2 + steps3 ≤
      21 + 18 * n + 6 * triangular n + 11 * Nat.clog 2 w := by omega
  have hEfin : y.ctrl rE = formContent Q := by
    by_cases hfw : formContent Q = w
    · obtain ⟨hst, houtp, hrE, hpc⟩ := hdisj.1 (by rw [hE2, hfw])
      rw [hrE, hfw]
    · obtain ⟨hst, hrM, hrE, houtp, hpc⟩ := hdisj.2 (by rw [hE2]; exact hfw)
      rw [hrE, hE2]
  have hzero : formContent Q = w →
      y.st = RamStatus.exitZero ∧ y.output = zeroScalarPairs n w ∧
      y.output.length = 2 * n ∧
      storeAddrsAt ramInstrAt ((4 + 9 * n + 6 * triangular n) + steps2 + steps3)
        (ramInitState n w (packedInput Q)) = List.range (2 * n) ∧
      orderedResultMap (factorRankOne? hn hw Q) =
        some (orderedPairs (canonicalFirstBasis n w) 0) := by
    intro hfw
    obtain ⟨hst, houtp, hrE, hpc, hzStores⟩ := hdisj.1 (by rw [hE2, hfw])
    have hstoresTot : storeAddrsAt ramInstrAt
        ((4 + 9 * n + 6 * triangular n) + steps2 + steps3)
        (ramInitState n w (packedInput Q)) = List.range (2 * n) := by
      rw [storeAddrsAt_add ramInstrAt ((4 + 9 * n + 6 * triangular n) + steps2)
          steps3 _,
        storeAddrsAt_add ramInstrAt (4 + 9 * n + 6 * triangular n) steps2 _,
        runStepsAt_add ramInstrAt (4 + 9 * n + 6 * triangular n) steps2 _,
        hs1, hy2, hyStoresI, hyStores2, hzStores]
      simp
    have hQ0 : Q = 0 := (formContent_eq_width_iff_zero hw Q).mp hfw
    subst hQ0
    exact ⟨hst, houtp, by rw [houtp]; exact zeroScalarPairs_length n w,
      hstoresTot, by
      rw [factorRankOne?_zero hn hw]
      rfl⟩
  have hactive : formContent Q ≠ w →
      ActiveEntry Q y ∧
      y.st = RamStatus.exitActive ∧ y.ctrl rM = w - formContent Q ∧
      y.output = [] ∧
      storeAddrsAt ramInstrAt ((4 + 9 * n + 6 * triangular n) + steps2 + steps3)
        (ramInitState n w (packedInput Q)) = [] ∧
      ∃ (he : y.ctrl rE ≤ w) (hstrict : y.ctrl rE < w),
        (activeSolverExecute Q he hstrict).observable =
          orderedResultMap (factorRankOne? hn hw Q) := by
    intro hfw
    obtain ⟨hst, hrM, hrE, hrOneD, hdZero, hdOne, houtp, hpc, hzStores⟩ :=
      hdisj.2 (by rw [hE2]; exact hfw)
    have hEntry : ActiveEntry Q y := by
      refine ⟨hpc, hst, (hyinput.trans hyinput2).trans hyinput1, houtp, hyN,
        hyW, hrE.trans hE2, by rw [hrM, hrE], by
          rw [hrE, hE2]
          have := formContent_le_width Q
          omega, hrOneD.trans hyOne2, hdZero.trans (hyZero2D.trans hyZero1),
        hdOne.trans (hyOne2D.trans hyOne1), hybd, by
          show y.pc < ramProgLen
          rw [hpc]
          decide, ramControlWord_lt_ctrlBound (by
          show y.pc < ramProgLen
          rw [hpc]
          decide)⟩
    have hstoresTot0 : storeAddrsAt ramInstrAt
        ((4 + 9 * n + 6 * triangular n) + steps2 + steps3)
        (ramInitState n w (packedInput Q)) = [] := by
      rw [storeAddrsAt_add ramInstrAt ((4 + 9 * n + 6 * triangular n) + steps2)
          steps3 _,
        storeAddrsAt_add ramInstrAt (4 + 9 * n + 6 * triangular n) steps2 _,
        runStepsAt_add ramInstrAt (4 + 9 * n + 6 * triangular n) steps2 _,
        hs1, hy2, hyStoresI, hyStores2, hzStores]
      simp
    exact ⟨hEntry, hst, by rw [hrM, hE2], houtp, hstoresTot0,
      ramActive_continuation hn hw Q y hEntry⟩
  have hminTot : ∀ t, t < (4 + 9 * n + 6 * triangular n) + steps2 + steps3 →
      (runStepsAt ramInstrAt t (ramInitState n w (packedInput Q))).st =
        RamStatus.running := by
    intro t ht
    by_cases h1 : t < 4 + 9 * n + 6 * triangular n
    · exact hyMinI t h1
    · by_cases h2 : t < (4 + 9 * n + 6 * triangular n) + steps2
      · rw [show t = (4 + 9 * n + 6 * triangular n) +
            (t - (4 + 9 * n + 6 * triangular n)) by omega, runStepsAt_add, hs1]
        exact hyMin2 (t - (4 + 9 * n + 6 * triangular n)) (by omega)
      · rw [show t = ((4 + 9 * n + 6 * triangular n) + steps2) +
            (t - ((4 + 9 * n + 6 * triangular n) + steps2)) by omega,
          runStepsAt_add, runStepsAt_add, hs1, hy2]
        exact hyMin3 (t - ((4 + 9 * n + 6 * triangular n) + steps2)) (by omega)
  refine ⟨(4 + 9 * n + 6 * triangular n) + steps2 + steps3, y, haffine, ?_,
    ?_, hybd, rfl, (hyinput.trans hyinput2).trans hyinput1, ?_, hEfin,
    hzero, hactive, hminTot⟩
  · have hn1 : 1 ≤ n * n := by
      have := Nat.mul_le_mul hn hn
      simpa using this
    have hnLe : n ≤ n * n := by
      nth_rewrite 1 [← Nat.mul_one n]
      exact Nat.mul_le_mul_left n hn
    have hTle : triangular n ≤ n * n := triangular_le_sq n
    have h21 : 21 ≤ 21 * (n * n) := by
      nth_rewrite 1 [← Nat.mul_one 21]
      exact Nat.mul_le_mul_left 21 hn1
    have h18 : 18 * n ≤ 18 * (n * n) := Nat.mul_le_mul_left 18 hnLe
    have h6 : 6 * triangular n ≤ 6 * (n * n) := Nat.mul_le_mul_left 6 hTle
    omega
  · rw [runStepsAt_add ramInstrAt ((4 + 9 * n + 6 * triangular n) + steps2)
        steps3 _,
      runStepsAt_add ramInstrAt (4 + 9 * n + 6 * triangular n) steps2 _,
      hs1, hy2]
    exact hy3
  · rw [loadAddrsAt_add ramInstrAt ((4 + 9 * n + 6 * triangular n) + steps2)
        steps3 _,
      loadAddrsAt_add ramInstrAt (4 + 9 * n + 6 * triangular n) steps2 _,
      runStepsAt_add ramInstrAt (4 + 9 * n + 6 * triangular n) steps2 _,
      hs1, hy2, hyloads1, hyloads2, hyloads3]
    simp

/-- Trace safety for the combined execution, tied to the same execution
witness as the terminal result and resource bounds: the exhibited `steps`
and `y` satisfy the `ramContent_correct` bounds, exact load/store traces
and exit classification (in particular `y` is terminal, so no zero-length
running prefix can satisfy this statement), and every prefix is
storage-bounded (bounded program counter, bounded control registers, joint
PC/status word within bound), preserves the packed input, never faults,
and stays running up to the terminal transition at the final step. -/
theorem ramContent_trace_safe {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    ∃ (steps : ℕ) (y : RamState n w),
      runStepsAt ramInstrAt steps (ramInitState n w (packedInput Q)) = y ∧
      steps ≤ 21 + 18 * n + 6 * triangular n + 11 * Nat.clog 2 w ∧
      steps ≤ 45 * (n * n + Nat.clog 2 w) ∧
      loadAddrsAt ramInstrAt steps (ramInitState n w (packedInput Q)) =
        List.range (triangular n) ∧
      y.ctrl rE = formContent Q ∧
      (y.st = RamStatus.exitZero ∨ y.st = RamStatus.exitActive) ∧
      (formContent Q = w →
        y.st = RamStatus.exitZero ∧ y.output = zeroScalarPairs n w ∧
        storeAddrsAt ramInstrAt steps (ramInitState n w (packedInput Q)) =
          List.range (2 * n) ∧
        orderedResultMap (factorRankOne? hn hw Q) =
          some (orderedPairs (canonicalFirstBasis n w) 0)) ∧
      (formContent Q ≠ w →
        ActiveEntry Q y ∧
        storeAddrsAt ramInstrAt steps (ramInitState n w (packedInput Q)) =
          [] ∧
        ∃ (he : y.ctrl rE ≤ w) (hstrict : y.ctrl rE < w),
          (activeSolverExecute Q he hstrict).observable =
            orderedResultMap (factorRankOne? hn hw Q)) ∧
      ∀ t, t ≤ steps →
        PcBounded (runStepsAt ramInstrAt t (ramInitState n w (packedInput Q))) ∧
        CtrlBounded (runStepsAt ramInstrAt t (ramInitState n w (packedInput Q))) ∧
        ramControlWord (runStepsAt ramInstrAt t
          (ramInitState n w (packedInput Q))) <
          ctrlBound n w ∧
        (runStepsAt ramInstrAt t (ramInitState n w (packedInput Q))).input =
          packedInput Q ∧
        (runStepsAt ramInstrAt t (ramInitState n w (packedInput Q))).st ≠
          RamStatus.faulted ∧
        ((runStepsAt ramInstrAt t (ramInitState n w (packedInput Q))).st =
          RamStatus.running ∨ t = steps) := by
  obtain ⟨steps, y, haffine, h45, hy1, hybd, _, hyinput, hyloads, hyE,
    hzero, hactive, hmin⟩ := ramContent_correct hn hw Q
  have h71 : ramProgLen = 71 := rfl
  have hbdt : ∀ t, t ≤ steps →
      CtrlBounded (runStepsAt ramInstrAt t
        (ramInitState n w (packedInput Q))) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ramInitState_ctrlBounded n w _
    | succ t ih =>
        intro ht'
        rw [runStepsAt_succ']
        exact stepAt_ctrlBounded (ih (by omega)) (hmin t (by omega))
  have hterm : y.st = RamStatus.exitZero ∨ y.st = RamStatus.exitActive := by
    by_cases hfw : formContent Q = w
    · exact Or.inl (hzero hfw).1
    · exact Or.inr (hactive hfw).2.1
  refine ⟨steps, y, hy1, haffine, h45, hyloads, hyE, hterm,
    fun h => ⟨(hzero h).1, (hzero h).2.1, (hzero h).2.2.2.1,
      (hzero h).2.2.2.2⟩,
    fun h => ⟨(hactive h).1, (hactive h).2.2.2.2.1, (hactive h).2.2.2.2.2⟩,
    ?_⟩
  intro t ht
  have hpc : PcBounded (runStepsAt ramInstrAt t
      (ramInitState n w (packedInput Q))) :=
    ramRunStepsAt_pc_lt (by
      show (0 : ℕ) < ramProgLen
      omega) t
  refine ⟨hpc, hbdt t ht, ramControlWord_lt_ctrlBound hpc, ?_, ?_, ?_⟩
  · exact runStepsAt_input ramInstrAt t _
  · by_cases hts : t = steps
    · subst hts
      rw [hy1]
      by_cases hfw : formContent Q = w
      · rw [(hzero hfw).1]
        intro hh
        cases hh
      · rw [(hactive hfw).2.1]
        intro hh
        cases hh
    · have hlt : t < steps := by omega
      rw [hmin t hlt]
      intro hh
      cases hh
  · by_cases hts : t = steps
    · exact Or.inr hts
    · exact Or.inl (hmin t (by omega))

end Dyadic.RamSolverContent
