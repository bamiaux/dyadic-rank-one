module

public import Dyadic.RankOne.RamCheckRows
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-- The successful checker flag passes the real 901→905 guard and initializes
the output cursor. Keeping this shorter cutpoint lets the common certified
905 loop handle coordinate zero as well as every later coordinate. -/
theorem ramEmitStartAt901 {n w : ℕ} {s : RamState n w}
    (hw : 1 ≤ w) (hrun : s.st = RamStatus.running) (hpc : s.pc = 901)
    (hflag : s.data dZero = BitVec.ofNat w 1) (hbd : CtrlBounded s) :
    ∃ start : RamState n w,
      runStepsAt solverInstrAt 4 s = start ∧
      start.pc = 905 ∧ start.st = RamStatus.running ∧
      start.ctrl rLo = 0 ∧ start.data dTmp = BitVec.ofNat w 0 ∧
      start.input = s.input ∧ start.output = s.output ∧
      (∀ c' : Fin 16, c' ≠ rCond → c' ≠ rLo → start.ctrl c' = s.ctrl c') ∧
      (∀ d' : Fin 8, d' ≠ dTmp → start.data d' = s.data d') ∧
      CtrlBounded start ∧
      loadAddrsAt solverInstrAt 4 s = [] ∧
      storeAddrsAt solverInstrAt 4 s = [] ∧
      newtonEntriesAt solverInstrAt 4 s = 0 ∧
      ∀ q, q < 4 →
        (runStepsAt solverInstrAt q s).st = RamStatus.running ∧
        (runStepsAt solverInstrAt q s).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q s) := by
  have honeNeZero : BitVec.ofNat w 1 ≠ BitVec.ofNat w 0 := by
    intro heq
    have hnat := congrArg BitVec.toNat heq
    simp at hnat
    omega
  refine ⟨runStepsAt solverInstrAt 4 s,rfl,?_,?_,?_,?_,?_,?_,?_,?_,
    runStepsAt_ctrlBounded hbd,?_,?_,?_,SolverLoopSafe.beforeExit (by rw [hpc]; decide) hbd ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, newtonEntriesAt, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, true_and,
      hrun, hpc, solverInstrAt_901, solverInstrAt_902, solverInstrAt_903, solverInstrAt_904, hflag,
      honeNeZero, ctrlBound_pos n w]
  all_goals intros; simp_all

/-- The first five instructions of one output iteration establish the
evaluator call: compare the output cursor to n, clear the return marker, copy
the cursor to the evaluator column, and jump to PC 918. -/
theorem ramEmitPrepareAt905 {n w i : ℕ} {s : RamState n w}
    (hi : i < n) (hrun : s.st = RamStatus.running) (hpc : s.pc = 905)
    (hLo : s.ctrl rLo = i) (hN : s.ctrl rN = n) (hbd : CtrlBounded s) :
    ∃ entry : RamState n w,
      runStepsAt solverInstrAt 5 s = entry ∧
      entry.pc = 918 ∧ entry.st = RamStatus.running ∧
      entry.ctrl rLo = i ∧ entry.ctrl rCursor = i ∧
      entry.ctrl rN = n ∧ entry.data dTmp = BitVec.ofNat w 0 ∧
      entry.input = s.input ∧ entry.output = s.output ∧
      (∀ c' : Fin 16, c' ≠ rCond → c' ≠ rCursor →
        entry.ctrl c' = s.ctrl c') ∧
      (∀ d' : Fin 8, d' ≠ dTmp → entry.data d' = s.data d') ∧
      loadAddrsAt solverInstrAt 5 s = [] ∧
      storeAddrsAt solverInstrAt 5 s = [] ∧
      newtonEntriesAt solverInstrAt 5 s = 0 ∧
      CtrlBounded entry ∧
      ∀ q, q < 5 →
        (runStepsAt solverInstrAt q s).st = RamStatus.running ∧
        (runStepsAt solverInstrAt q s).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q s) := by
  refine ⟨runStepsAt solverInstrAt 5 s,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    runStepsAt_ctrlBounded hbd,SolverLoopSafe.beforeExit (by rw [hpc]; decide) hbd ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, newtonEntriesAt, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, true_and,
      hrun, hpc, solverInstrAt_905, solverInstrAt_906, solverInstrAt_908, solverInstrAt_909,
      solverInstrAt_910, hLo, hN, hi, pcEvalEntry]
  all_goals intros; simp_all

/-- A completed checker whose persistent flag is zero executes the real
901→498 rejection path and halts. The four-instruction suffix has no memory
events, preserves both memories, and is running at every strict prefix. -/
theorem ramCheckRejectTerminal {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 901)
    (hflag : s.data dZero = BitVec.ofNat w 0) (hbd : CtrlBounded s) :
    ∃ (out : RamState n w),
      runStepsAt solverInstrAt 4 s = out ∧
      out.pc = 498 ∧ out.st = RamStatus.exitZero ∧
      out.input = s.input ∧ out.output = s.output ∧
      loadAddrsAt solverInstrAt 4 s = [] ∧
      storeAddrsAt solverInstrAt 4 s = [] ∧
      newtonEntriesAt solverInstrAt 4 s = 0 ∧
      (∀ q, q < 4 →
        (runStepsAt solverInstrAt q s).st = RamStatus.running ∧
        (runStepsAt solverInstrAt q s).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q s) ∧
        (runStepsAt solverInstrAt q s).input = s.input ∧
        (runStepsAt solverInstrAt q s).output = s.output) := by
  have pref : ∀ q, q < 4 →
      (runStepsAt solverInstrAt q s).st = .running ∧ (runStepsAt solverInstrAt q s).output = s.output := by
    intro q hq
    interval_cases q <;> simp +decide [runStepsAt,stepAt,ramNextPc,hrun,hpc,hflag]
  refine ⟨runStepsAt solverInstrAt 4 s,rfl,?_,?_,runStepsAt_input _ _ _,?_,?_,?_,?_,
    fun q hq => ⟨(pref q hq).1,solverInstrAt_run_pc_lt q s (by rw [hpc]; decide),
      runStepsAt_ctrlBounded hbd,runStepsAt_input _ _ _,(pref q hq).2⟩⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, newtonEntriesAt, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, true_and,
      hrun, hpc, solverInstrAt_901, solverInstrAt_902, solverInstrAt_903, solverInstrAt_498, hflag]

/- A candidate that fails the strict triangular fold completes all checker
rows, then takes the charged rejection halt. The exact ordered input loads
from the checker are retained and no output write occurs. -/
theorem ramCheckOuterRows_reject {n w e : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (params : CandidateBranch n (w - e))
    (start : RamState n w) (hstart : RamCheckStartContext he Q params start)
    (hcheck : candidateCheck (activeFormAt Q e he.le)
      (evalLMLeft Q he.le params) (evalLMRight Q he.le params) = false) :
    ∃ (steps : ℕ) (out : RamState n w),
      steps ≤ ramCheckOuterStepsBound n + 4 ∧
      runStepsAt solverInstrAt steps start = out ∧
      out.pc = 498 ∧ out.st = RamStatus.exitZero ∧
      out.input = packedInput Q ∧ out.output = [] ∧
      loadAddrsAt solverInstrAt steps start = ramCheckRowsLoads params n 0 (by omega) ∧
      storeAddrsAt solverInstrAt steps start = [] ∧
      newtonEntriesAt solverInstrAt steps start = 0 ∧
      ∀ q, q < steps →
        (runStepsAt solverInstrAt q start).st = RamStatus.running ∧
        (runStepsAt solverInstrAt q start).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q start) := by
  obtain ⟨rowSteps, checked, hrowBound, hrows, hrowsPc, _,
      hrowsFlag⟩ :=
    ramCheckOuterRows_candidateCheck hn hw he Q params start
      hstart.rowZero hstart.running hstart.pc hstart.flag
      hstart.persistent hstart.bounded
  have hflagFalse : checked.data dZero = BitVec.ofNat w 0 := by
    rw [hrowsFlag, hcheck]
    simp [ramCheckFlagEncoding]
  obtain ⟨out, hreject, hpc, hstatus, hinput, houtput,
      hrejectLoads, hrejectStores, hrejectNewton, hrejectSafe⟩ :=
    ramCheckRejectTerminal hrows.endpointRunning hrowsPc hflagFalse
      hrows.endpointBounded
  let steps := rowSteps + 4
  have htrace : runStepsAt solverInstrAt steps start = out := by
    dsimp [steps]
    rw [runStepsAt_add, hrows.execution]
    exact hreject
  have hloads : loadAddrsAt solverInstrAt steps start =
      ramCheckRowsLoads params n 0 (by omega) := by
    dsimp [steps]
    rw [loadAddrsAt_add, hrows.execution, hrows.exactLoads, hrejectLoads]
    simp
  have hstores : storeAddrsAt solverInstrAt steps start = [] := by
    dsimp [steps]
    rw [storeAddrsAt_add, hrows.execution, hrows.noStores, hrejectStores]
    rfl
  have hnewton : newtonEntriesAt solverInstrAt steps start = 0 := by
    dsimp [steps]
    rw [newtonEntriesAt_add, hrows.execution, hrows.newtonEntriesZero,
      hrejectNewton]
  have houtInput : out.input = packedInput Q := by
    rw [hinput, hrows.inputPreserved]
    exact hstart.input
  have houtOutput : out.output = [] := by
    rw [houtput, hrows.outputPreserved]
    exact hstart.output
  have rowsSafe := SolverLoopSafe.ofRunning (by rw [hstart.pc]; decide)
    hstart.bounded hrows.prefixRunning
  have hprefixSafe : SolverLoopSafe start steps :=
    SolverLoopSafe.join hrows.execution rowsSafe (fun q h =>
      ⟨(hrejectSafe q h).1,(hrejectSafe q h).2.1,(hrejectSafe q h).2.2.1⟩)
  refine ⟨steps, out, ?_, htrace, hpc, hstatus, houtInput, houtOutput,
    hloads, hstores, hnewton, hprefixSafe⟩
  dsimp [steps]
  omega

/-- A successful strict fold passes the checker guard and reaches the first
emission evaluation at PC 918. The guard path performs no coefficient reads
or output writes and resets the column cursor before the evaluator call. -/
theorem ramCheckEmitterEntry {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 901)
    (hflag : s.data dZero = BitVec.ofNat w 1)
    (hN : s.ctrl rN = n) (hbd : CtrlBounded s) :
    ∃ (out : RamState n w),
      runStepsAt solverInstrAt 9 s = out ∧
      out.pc = pcEvalEntry ∧ out.st = RamStatus.running ∧
      out.ctrl rLo = 0 ∧ out.ctrl rCursor = 0 ∧ out.ctrl rN = n ∧
      out.data dTmp = BitVec.ofNat w 0 ∧
      out.input = s.input ∧ out.output = s.output ∧
      (∀ c' : Fin 16, c' ≠ rCond → c' ≠ rLo → c' ≠ rCursor →
        out.ctrl c' = s.ctrl c') ∧
      (∀ d' : Fin 8, d' ≠ dTmp → out.data d' = s.data d') ∧
      loadAddrsAt solverInstrAt 9 s = [] ∧
      storeAddrsAt solverInstrAt 9 s = [] ∧
      newtonEntriesAt solverInstrAt 9 s = 0 ∧
      ∀ q, q < 9 →
        (runStepsAt solverInstrAt q s).st = RamStatus.running ∧
        (runStepsAt solverInstrAt q s).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q s) := by
  obtain ⟨a,ra,pa,sa,lo,_,_,_,ca,da,ba,la,ta,na,ha⟩ :=
    ramEmitStartAt901 hw hrun hpc hflag hbd
  obtain ⟨b,rb,pb,sb,lb,cb,nb,db,_,_,cf,df,l,t,r,_,hb⟩ :=
    ramEmitPrepareAt905 (i := 0) hn sa pa lo ((ca rN (by decide) (by decide)).trans hN) ba
  have run : runStepsAt solverInstrAt (4+5) s = b := by rw [runStepsAt_add,ra,rb]
  have stores : storeAddrsAt solverInstrAt (4+5) s = [] := by
    rw [storeAddrsAt_add,ra,ta,t]; rfl
  refine ⟨b,run,pb,sb,lb,cb,nb,db,run ▸ runStepsAt_input _ _ _,
    run ▸ runStepsAt_output_of_storeAddrsAt_eq_nil _ s stores,?_,?_,?_,stores,?_,
    SolverLoopSafe.join ra ha hb⟩
  · exact fun i x y z => (cf i x z).trans (ca i x y)
  · exact fun i x => (df i x).trans (da i x)
  · rw [show 9 = 4+5 by rfl,loadAddrsAt_add,ra,la,l]; rfl
  · rw [show 9 = 4+5 by rfl,newtonEntriesAt_add,ra,na,r]

/-- A successful strict fold continues on its actual checker trace to the
first evaluator instruction. The whole triangular input-load history is
retained; the nine-instruction guard/setup suffix has no memory effects. -/
theorem ramCheckOuterRows_emitEntry {n w e : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (params : CandidateBranch n (w - e))
    (start : RamState n w) (hstart : RamCheckStartContext he Q params start)
    (hcheck : candidateCheck (activeFormAt Q e he.le)
      (evalLMLeft Q he.le params) (evalLMRight Q he.le params) = true) :
    ∃ (steps : ℕ) (out : RamState n w),
      steps ≤ ramCheckOuterStepsBound n + 9 ∧
      runStepsAt solverInstrAt steps start = out ∧
      out.pc = pcEvalEntry ∧ out.st = RamStatus.running ∧
      out.ctrl rLo = 0 ∧ out.ctrl rCursor = 0 ∧ out.ctrl rN = n ∧
      out.data dTmp = BitVec.ofNat w 0 ∧
      out.input = packedInput Q ∧ out.output = [] ∧
      loadAddrsAt solverInstrAt steps start =
        ramCheckRowsLoads params n 0 (by omega) ∧
      storeAddrsAt solverInstrAt steps start = [] ∧
      newtonEntriesAt solverInstrAt steps start = 0 ∧
      ∀ q, q < steps →
        (runStepsAt solverInstrAt q start).st = RamStatus.running ∧
        (runStepsAt solverInstrAt q start).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q start) := by
  obtain ⟨rowSteps, checked, hrowBound, hrows, hrowsPc, hrowsLo,
      hrowsFlag⟩ :=
    ramCheckOuterRows_candidateCheck hn hw he Q params start hstart.rowZero
      hstart.running hstart.pc hstart.flag hstart.persistent hstart.bounded
  have hflagTrue : checked.data dZero = BitVec.ofNat w 1 := by
    rw [hrowsFlag, hcheck]
    simp [ramCheckFlagEncoding]
  have hN : checked.ctrl rN = n := by
    calc
      checked.ctrl rN = start.ctrl rN :=
        hrows.ctrlFrame rN (by decide)
      _ = n := hstart.dimension
  obtain ⟨out, hentry, hpc, hrun, hlo, hcursor, hentryN, htmp,
      hentryInput, hentryOutput, hentryCtrlFrame, hentryDataFrame,
      hentryLoads, hentryStores, hentryNewton, hentrySafe⟩ :=
    ramCheckEmitterEntry hn hw hrows.endpointRunning hrowsPc hflagTrue hN
      hrows.endpointBounded
  let steps := rowSteps + 9
  have htrace : runStepsAt solverInstrAt steps start = out := by
    dsimp [steps]
    rw [runStepsAt_add, hrows.execution]
    exact hentry
  have hloads : loadAddrsAt solverInstrAt steps start =
      ramCheckRowsLoads params n 0 (by omega) := by
    dsimp [steps]
    rw [loadAddrsAt_add, hrows.execution, hrows.exactLoads, hentryLoads]
    simp
  have hstores : storeAddrsAt solverInstrAt steps start = [] := by
    dsimp [steps]
    rw [storeAddrsAt_add, hrows.execution, hrows.noStores, hentryStores]
    rfl
  have hnewton : newtonEntriesAt solverInstrAt steps start = 0 := by
    dsimp [steps]
    rw [newtonEntriesAt_add, hrows.execution, hrows.newtonEntriesZero,
      hentryNewton]
  have houtInput : out.input = packedInput Q := by
    rw [hentryInput, hrows.inputPreserved]
    exact hstart.input
  have houtOutput : out.output = [] := by
    rw [hentryOutput, hrows.outputPreserved]
    exact hstart.output
  have rowsSafe := SolverLoopSafe.ofRunning (by rw [hstart.pc]; decide)
    hstart.bounded hrows.prefixRunning
  have hprefixSafe : SolverLoopSafe start steps :=
    SolverLoopSafe.join hrows.execution rowsSafe hentrySafe
  refine ⟨steps, out, ?_, htrace, hpc, hrun, hlo, hcursor, hentryN, htmp,
    houtInput, houtOutput, hloads, hstores, hnewton, hprefixSafe⟩
  dsimp [steps]
  omega

/-- Continue a running parameter result through checker setup, every strict
triangular comparison, and the real rejection halt. This is a segment from
the actual `ParamExit` state, not a restart at the checker cutpoint. -/
theorem ramSolver_checkerRejectFromParamExit {n w e : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (params : CandidateBranch n (w - e))
    {s : RamState n w} (hparam : ParamExit Q he.le s)
    (hparams : computeParamsAt Q e (le_of_lt he) = some params)
    (hcheck : candidateCheck (activeFormAt Q e he.le)
      (evalLMLeft Q he.le params) (evalLMRight Q he.le params) = false) :
    ∃ (steps : ℕ) (out : RamState n w),
      steps ≤ 17 + ramCheckOuterStepsBound n + 4 ∧
      runStepsAt solverInstrAt steps s = out ∧
      out.pc = 498 ∧ out.st = RamStatus.exitZero ∧
      out.input = packedInput Q ∧ out.output = [] ∧
      loadAddrsAt solverInstrAt steps s =
        ramCheckRowsLoads params n 0 (by omega) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧
      newtonEntriesAt solverInstrAt steps s = 0 ∧
      ∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running ∧
        (runStepsAt solverInstrAt q s).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q s) := by
  have hnonempty : computeParamsAt Q e (le_of_lt he) ≠ none := by
    rw [hparams]
    simp
  obtain ⟨params', setup, start, hparams', hsetup, hsetupBound, hstart,
      hsetupLoads, hsetupStores, hsetupNewton, hsetupSafe⟩ :=
    ramCheckStartContext_of_paramExit he Q hparam hnonempty
  have hparamsEq : params' = params := by
    have := hparams'.symm.trans hparams
    exact Option.some.inj this
  subst params'
  obtain ⟨tail, out, htailBound, htrace, hpc, hstatus, hinput,
      houtput, hloads, hstores, hnewton, htailSafe⟩ :=
    ramCheckOuterRows_reject hn hw he Q params start hstart hcheck
  let steps := setup + tail
  have hfull : runStepsAt solverInstrAt steps s = out := by
    dsimp [steps]
    rw [runStepsAt_add, hsetup]
    exact htrace
  have hloadsFull : loadAddrsAt solverInstrAt steps s =
      ramCheckRowsLoads params n 0 (by omega) := by
    dsimp [steps]
    rw [loadAddrsAt_add, hsetup, hsetupLoads]
    simp [hloads]
  have hstoresFull : storeAddrsAt solverInstrAt steps s = [] := by
    dsimp [steps]
    rw [storeAddrsAt_add, hsetup, hsetupStores]
    simp [hstores]
  have hnewtonFull : newtonEntriesAt solverInstrAt steps s = 0 := by
    dsimp [steps]
    rw [newtonEntriesAt_add, hsetup, hsetupNewton]
    simp [hnewton]
  have hprefixSafe : SolverLoopSafe s steps := SolverLoopSafe.join hsetup hsetupSafe htailSafe
  refine ⟨steps, out, ?_, hfull, hpc, hstatus, hinput, houtput,
    hloadsFull, hstoresFull, hnewtonFull, hprefixSafe⟩
  dsimp [steps]
  omega

/-- Continue a running parameter result through checker setup and a complete
successful triangular pass to the first evaluator instruction. The returned
state includes all original checker reads and no output writes. -/
theorem ramSolver_checkerSuccessFromParamExit {n w e : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (params : CandidateBranch n (w - e))
    {s : RamState n w} (hparam : ParamExit Q he.le s)
    (hparams : computeParamsAt Q e (le_of_lt he) = some params)
    (hcheck : candidateCheck (activeFormAt Q e he.le)
      (evalLMLeft Q he.le params) (evalLMRight Q he.le params) = true) :
    ∃ (steps : ℕ) (out : RamState n w),
      steps ≤ 17 + ramCheckOuterStepsBound n + 9 ∧
      runStepsAt solverInstrAt steps s = out ∧
      out.pc = pcEvalEntry ∧ out.st = RamStatus.running ∧
      out.ctrl rLo = 0 ∧ out.ctrl rCursor = 0 ∧ out.ctrl rN = n ∧
      out.data dTmp = BitVec.ofNat w 0 ∧
      out.input = packedInput Q ∧ out.output = [] ∧
      loadAddrsAt solverInstrAt steps s =
        ramCheckRowsLoads params n 0 (by omega) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧
      newtonEntriesAt solverInstrAt steps s = 0 ∧
      ∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running ∧
        (runStepsAt solverInstrAt q s).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q s) := by
  have hnonempty : computeParamsAt Q e (le_of_lt he) ≠ none := by
    rw [hparams]
    simp
  obtain ⟨params', setup, start, hparams', hsetup, hsetupBound, hstart,
      hsetupLoads, hsetupStores, hsetupNewton, hsetupSafe⟩ :=
    ramCheckStartContext_of_paramExit he Q hparam hnonempty
  have hparamsEq : params' = params := by
    have := hparams'.symm.trans hparams
    exact Option.some.inj this
  subst params'
  obtain ⟨tail, out, htailBound, htrace, hpc, hrun, hlo, hcursor,
      hN, htmp, hinput, houtput, hloads, hstores, hnewton, htailSafe⟩ :=
    ramCheckOuterRows_emitEntry hn hw he Q params start hstart hcheck
  let steps := setup + tail
  have hfull : runStepsAt solverInstrAt steps s = out := by
    dsimp [steps]
    rw [runStepsAt_add, hsetup]
    exact htrace
  have hloadsFull : loadAddrsAt solverInstrAt steps s =
      ramCheckRowsLoads params n 0 (by omega) := by
    dsimp [steps]
    rw [loadAddrsAt_add, hsetup, hsetupLoads]
    simp [hloads]
  have hstoresFull : storeAddrsAt solverInstrAt steps s = [] := by
    dsimp [steps]
    rw [storeAddrsAt_add, hsetup, hsetupStores]
    simp [hstores]
  have hnewtonFull : newtonEntriesAt solverInstrAt steps s = 0 := by
    dsimp [steps]
    rw [newtonEntriesAt_add, hsetup, hsetupNewton]
    simp [hnewton]
  have hprefixSafe : SolverLoopSafe s steps := SolverLoopSafe.join hsetup hsetupSafe htailSafe
  refine ⟨steps, out, ?_, hfull, hpc, hrun, hlo, hcursor, hN, htmp,
    hinput, houtput, hloadsFull, hstoresFull, hnewtonFull, hprefixSafe⟩
  dsimp [steps]
  omega

end Dyadic.RankOne
