module

public import Dyadic.RankOne.RamCheckCalls
public import Dyadic.RankOne.RamSolver
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-- Control bounds propagate through every finite prefix whose states are
running, using the machine's checked transition semantics. -/
theorem ramCtrlBounded_of_runningPrefix {n w : ℕ} (steps : ℕ)
    (s : RamState n w) (hbd : CtrlBounded s)
    (hrun : ∀ q, q < steps →
      (runStepsAt solverInstrAt q s).st = RamStatus.running) :
    ∀ q, q ≤ steps → CtrlBounded (runStepsAt solverInstrAt q s) := by
  have _running := hrun
  exact fun q _ => runStepsAt_ctrlBounded hbd

/-- Common strict-prefix invariant for checker and emitter loops, including
the final transition into a halted state. -/
def SolverLoopSafe {n w : ℕ} (x : RamState n w) (k : ℕ) : Prop :=
  ∀ q, q < k → (runStepsAt solverInstrAt q x).st = .running ∧
    (runStepsAt solverInstrAt q x).pc < progLenSolver ∧
    CtrlBounded (runStepsAt solverInstrAt q x)

namespace SolverLoopSafe
variable {n w k m : ℕ} {x y : RamState n w}

theorem ofRunning (pc : x.pc < progLenSolver) (bd : CtrlBounded x)
    (h : ∀ q, q < k → (runStepsAt solverInstrAt q x).st = .running) :
    SolverLoopSafe x k :=
  fun q hq => ⟨h q hq, solverInstrAt_run_pc_lt q x pc, runStepsAt_ctrlBounded bd⟩

theorem beforeExit (pc : x.pc < progLenSolver) (bd : CtrlBounded x)
    (h : (runStepsAt solverInstrAt k x).st = .running) : SolverLoopSafe x k :=
  ofRunning pc bd (runningBeforeReadExit h)

theorem join (run : runStepsAt solverInstrAt k x = y)
    (a : SolverLoopSafe x k) (b : SolverLoopSafe y m) : SolverLoopSafe x (k+m) := by
  intro q hq
  by_cases h : q < k
  · exact a q h
  rw [show q = k + (q-k) by omega, runStepsAt_add, run]
  exact b _ (by omega)

end SolverLoopSafe

private theorem checkerSetup {n w k : ℕ} {s a b : RamState n w} {d c}
    (pc : s.pc < progLenSolver) (bd : CtrlBounded s)
    (jump : runStepsAt solverInstrAt 1 s = a)
    (loads : loadAddrsAt solverInstrAt 1 s = [])
    (stores : storeAddrsAt solverInstrAt 1 s = [])
    (count : newtonEntriesAt solverInstrAt 1 s = 0)
    (block : RamSegmentContract a b k [] d c) :
    runStepsAt solverInstrAt (1+k) s = b ∧ loadAddrsAt solverInstrAt (1+k) s = [] ∧
    storeAddrsAt solverInstrAt (1+k) s = [] ∧ newtonEntriesAt solverInstrAt (1+k) s = 0 ∧
    SolverLoopSafe s (1+k) := by
  have run : runStepsAt solverInstrAt (1+k) s = b := by rw [runStepsAt_add,jump,block.execution]
  refine ⟨run,?_,?_,?_,SolverLoopSafe.beforeExit pc bd (by rw [run]; exact block.endpointRunning)⟩
  · rw [loadAddrsAt_add,jump,loads,block.exactLoads]; rfl
  · rw [storeAddrsAt_add,jump,stores,block.noStores]; rfl
  · rw [newtonEntriesAt_add,jump,count,block.newtonEntriesZero]

/-- A successful parameter payload is at the running cutpoint 496. -/
theorem paramExit_success_pc496 {n w e : ℕ}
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

/-! ## Persistent candidate-evaluator context

The context packages the scalar parameter fields that survive between
checker cells. In particular, the square tag is retained as the exact
`evalTagOf` value, while the generic-square arithmetic obligation is derived
from the selected `computeParamsAt` result rather than supplied as an
independent assumption.
-/

/-- A selected square branch carries exactly the positive residual and
divisibility facts required by the generic evaluator. The theorem is
parameterized by the actual `computeParamsAt` equality, so it adds no
hypothesis on the input form. -/
theorem computeParamsAt_evalSquareFacts {n w e : ℕ}
    (he : e < w) (Q : FormalQuadraticForm n w)
    (params : CandidateBranch n (w - e))
    (hparams : computeParamsAt Q e (le_of_lt he) = some params) :
    ∀ (piv sqp : Fin n) (aInv : Rw (w - e)) (s0 : ℕ)
      (h2s : s0 + s0 ≤ w - e)
      (rInv : Rw (w - e - (s0 + s0))),
      params = .diagonalSquare piv sqp aInv s0 h2s rInv →
      w - e - (s0 + s0) ≠ 1 →
      1 ≤ w - e - (s0 + s0) ∧
        2 ^ (s0 + s0) ∣
          ((squareTarget (activeFormAt Q e he.le) piv) s(sqp, sqp)).val := by
  intro piv sqp aInv s0 h2s rInv hbranch hgeneric
  cases params with
  | oddCross i j t u => cases hbranch
  | diagonalZero i a => cases hbranch
  | diagonalSquare i j a sh hsh r =>
      cases hbranch
      exact computeParamsAt_diagonalSquare_spec he Q piv sqp aInv s0 h2s rInv hparams

/-- Persistent register and input invariant at an evaluator entry. The row
index is fixed during one row; the column cursor is intentionally kept
separate so the same context is reusable across all cells in that row. -/
structure RamCheckEvalContext {n w e : ℕ} (he : e < w)
    (Q : FormalQuadraticForm n w) (params : CandidateBranch n (w - e))
    (row : Fin n) (s : RamState n w) : Prop where
  running : s.st = RamStatus.running
  pc : s.pc = 918
  tag : s.ctrl rDiff = evalTagOf params
  pivot : s.ctrl rW = (evalPivOf params).val
  branchIndex : s.ctrl rM = evalMOf params
  dimension : s.ctrl rN = n
  one : s.ctrl rOne = 1
  content : s.ctrl rE = e
  rowIndex : s.ctrl rLo = row.val
  accumulator : s.data dAcc = enc w (evalAccOf params)
  scalar : EvalOneSpec params (s.data dOne)
  squareFacts : ∀ (piv sqp : Fin n) (aInv : Rw (w - e)) (s0 : ℕ)
      (h2s : s0 + s0 ≤ w - e)
      (rInv : Rw (w - e - (s0 + s0))),
      params = .diagonalSquare piv sqp aInv s0 h2s rInv →
      w - e - (s0 + s0) ≠ 1 →
      1 ≤ w - e - (s0 + s0) ∧
        2 ^ (s0 + s0) ∣
          ((squareTarget (activeFormAt Q e he.le) piv) s(sqp, sqp)).val
  input : s.input = packedInput Q
  output : s.output = []
  bounded : CtrlBounded s

/-- Entry invariant for the triangular verifier. It records the exact branch
tag and all scalar evaluator inputs after constructor-specific setup. The
flag is initialized to true; row and column controls are supplied by the
nested-loop invariant. -/
structure RamCheckStartContext {n w e : ℕ} (he : e < w)
    (Q : FormalQuadraticForm n w) (params : CandidateBranch n (w - e))
    (s : RamState n w) : Prop where
  running : s.st = RamStatus.running
  pc : s.pc = 791
  rowZero : s.ctrl rLo = 0
  tag : s.ctrl rDiff = evalTagOf params
  pivot : s.ctrl rW = (evalPivOf params).val
  branchIndex : s.ctrl rM = evalMOf params
  dimension : s.ctrl rN = n
  one : s.ctrl rOne = 1
  content : s.ctrl rE = e
  accumulator : s.data dAcc = enc w (evalAccOf params)
  scalar : EvalOneSpec params (s.data dOne)
  flag : s.data dZero = BitVec.ofNat w 1
  squareFacts : ∀ (piv sqp : Fin n) (aInv : Rw (w - e)) (s0 : ℕ)
      (h2s : s0 + s0 ≤ w - e)
      (rInv : Rw (w - e - (s0 + s0))),
      params = .diagonalSquare piv sqp aInv s0 h2s rInv →
      w - e - (s0 + s0) ≠ 1 →
      1 ≤ w - e - (s0 + s0) ∧
        2 ^ (s0 + s0) ∣
          ((squareTarget (activeFormAt Q e he.le) piv) s(sqp, sqp)).val
  input : s.input = packedInput Q
  output : s.output = []
  bounded : CtrlBounded s

/-- The fields shared by every state between checker cells. Control position,
row and column cursors, the accumulated result flag and the cached first
factor pair are intentionally excluded: those belong to the loop invariant. -/
structure RamCheckPersistent {n w e : ℕ} (he : e < w)
    (Q : FormalQuadraticForm n w) (params : CandidateBranch n (w - e))
    (s : RamState n w) : Prop where
  tag : s.ctrl rDiff = evalTagOf params
  pivot : s.ctrl rW = (evalPivOf params).val
  branchIndex : s.ctrl rM = evalMOf params
  dimension : s.ctrl rN = n
  one : s.ctrl rOne = 1
  content : s.ctrl rE = e
  accumulator : s.data dAcc = enc w (evalAccOf params)
  scalar : EvalOneSpec params (s.data dOne)
  squareFacts : ∀ (piv sqp : Fin n) (aInv : Rw (w - e)) (s0 : ℕ)
      (h2s : s0 + s0 ≤ w - e)
      (rInv : Rw (w - e - (s0 + s0))),
      params = .diagonalSquare piv sqp aInv s0 h2s rInv →
      w - e - (s0 + s0) ≠ 1 →
      1 ≤ w - e - (s0 + s0) ∧
        2 ^ (s0 + s0) ∣
          ((squareTarget (activeFormAt Q e he.le) piv) s(sqp, sqp)).val
  input : s.input = packedInput Q
  output : s.output = []

theorem RamCheckStartContext.persistent {n w e : ℕ}
    {he : e < w} {Q : FormalQuadraticForm n w}
    {params : CandidateBranch n (w - e)} {s : RamState n w}
    (h : RamCheckStartContext he Q params s) :
    RamCheckPersistent he Q params s := by
  exact ⟨h.tag, h.pivot, h.branchIndex, h.dimension, h.one, h.content,
    h.accumulator, h.scalar, h.squareFacts, h.input, h.output⟩

/-- Carry the shared evaluator invariant across one opaque checker segment.
Only the two persistent data words and six persistent controls need explicit
frame membership; all other facts are state-independent. -/
theorem RamCheckPersistent.throughSegment {n w e : ℕ}
    {he : e < w} {Q : FormalQuadraticForm n w}
    {params : CandidateBranch n (w - e)}
    {s t : RamState n w} {steps : ℕ} {loads : List ℕ}
    {dataClobbers : Finset (Fin 8)} {ctrlClobbers : Finset (Fin 16)}
    (ctx : RamCheckPersistent he Q params s)
    (seg : RamSegmentContract s t steps loads dataClobbers ctrlClobbers)
    (hdata : dAcc ∉ dataClobbers ∧ dOne ∉ dataClobbers)
    (hctrl : rDiff ∉ ctrlClobbers ∧ rW ∉ ctrlClobbers ∧
      rM ∉ ctrlClobbers ∧ rN ∉ ctrlClobbers ∧ rOne ∉ ctrlClobbers ∧
      rE ∉ ctrlClobbers) :
    RamCheckPersistent he Q params t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ctx.squareFacts,
    ?_, ?_⟩
  · exact (seg.ctrlFrame rDiff hctrl.1).trans ctx.tag
  · exact (seg.ctrlFrame rW hctrl.2.1).trans ctx.pivot
  · exact (seg.ctrlFrame rM hctrl.2.2.1).trans ctx.branchIndex
  · exact (seg.ctrlFrame rN hctrl.2.2.2.1).trans ctx.dimension
  · exact (seg.ctrlFrame rOne hctrl.2.2.2.2.1).trans ctx.one
  · exact (seg.ctrlFrame rE hctrl.2.2.2.2.2).trans ctx.content
  · exact (seg.dataFrame dAcc hdata.1).trans ctx.accumulator
  · rw [seg.dataFrame dOne hdata.2]
    exact ctx.scalar
  · rw [seg.inputPreserved]
    exact ctx.input
  · rw [seg.outputPreserved]
    exact ctx.output

/-- The successful `ParamExit` payload enters the exact checker context at
PC 791. This composes the 496→760 handoff with the real branch setup; the
square case keeps the discriminator result that selects the evaluator tag. -/
theorem ramCheckStartContext_of_paramExit {n w e : ℕ}
    (he : e < w) (Q : FormalQuadraticForm n w) {s : RamState n w}
    (hparam : ParamExit Q he.le s)
    (hparams : computeParamsAt Q e (le_of_lt he) ≠ none) :
    ∃ (params : CandidateBranch n (w - e)) (steps : ℕ) (start : RamState n w),
      computeParamsAt Q e (le_of_lt he) = some params ∧
      runStepsAt solverInstrAt steps s = start ∧ steps ≤ 17 ∧
      RamCheckStartContext he Q params start ∧
      loadAddrsAt solverInstrAt steps s = [] ∧
      storeAddrsAt solverInstrAt steps s = [] ∧
      newtonEntriesAt solverInstrAt steps s = 0 ∧
      ∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running ∧
        (runStepsAt solverInstrAt q s).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q s) := by
  rcases hparam.hdisj with hcross | hzero | hsquare | hnone
  · rcases hcross with ⟨i, j, t, u, hchosen, hpc, hdiff, hi, hj,
      hsh1, honeData, hm, heReg, hwReg, hn, hone, hzero⟩
    let params : CandidateBranch n (w - e) := .oddCross i j t u
    have hparamsEq : computeParamsAt Q e (le_of_lt he) = some params := by
      simpa [params] using hchosen
    let entry : RamState n w := {s with pc := pcCheckerEntry}
    obtain ⟨hentryRun, _, _, hentryBd, hentryData, hentryCtrl,
      hentryInput, hentryOutput, hentryLoads, hentryStores, hentryNewton⟩ :=
      ramSolver_candidate_entry Q he.le hparam (by rw [hchosen]; simp)
    have hentryRunEq : runStepsAt solverInstrAt 1 s = entry := by
      simpa [entry, pcCheckerEntry] using hentryRun
    have hentryI : entry.ctrl rI = i.val := by rw [hentryCtrl]; exact hi
    have hentryRowEnd : entry.ctrl rRowEnd = j.val := by rw [hentryCtrl]; exact hj
    have hentryM : entry.ctrl rM = w - e := by rw [hentryCtrl]; exact hm
    have hentryN : entry.ctrl rN = n := by rw [hentryCtrl]; exact hn
    have hentryOne : entry.ctrl rOne = 1 := by rw [hentryCtrl]; exact hone
    have hentryE : entry.ctrl rE = e := by rw [hentryCtrl]; exact heReg
    have hentryAcc : entry.data dSh1 = enc w t := by rw [hentryData]; exact hsh1
    have hentryOneData : entry.data dOne = enc w u := by
      rw [hentryData]
      exact honeData
    obtain ⟨start, hsetup, hpcStart, htagStart, hloStart, hzeroStart,
      haccStart, hWStart, hMStart⟩ :=
      ramCheckOddFromEntry (by simpa [entry] using hparam.hst)
        (by simp [entry, pcCheckerEntry])
        (by rw [hentryCtrl]; exact hdiff) hentryOne hentryBd
    obtain ⟨hsteps,hloadsSetup,hstoresSetup,hnewtonSetup,hprefixSetup⟩ :=
      checkerSetup (by rw [hpc]; decide) hparam.hbd hentryRunEq hentryLoads
        hentryStores hentryNewton hsetup
    have hstart : RamCheckStartContext he Q params start := by
      refine ⟨hsetup.endpointRunning, hpcStart, hloStart, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, hzeroStart, ?_, ?_, ?_, hsetup.endpointBounded⟩
      · simpa [params, evalTagOf] using htagStart
      · simpa [params, evalPivOf] using hWStart.trans hentryI
      · simpa [params, evalMOf] using hMStart.trans hentryRowEnd
      · rw [hsetup.ctrlFrame rN (by decide), hentryN]
      · rw [hsetup.ctrlFrame rOne (by decide), hentryOne]
      · rw [hsetup.ctrlFrame rE (by decide), hentryE]
      · rw [haccStart, hentryAcc]
        rfl
      · change start.data dOne = enc w u
        rw [hsetup.dataFrame dOne (by decide), hentryOneData]
      · exact computeParamsAt_evalSquareFacts he Q params hparamsEq
      · rw [hsetup.inputPreserved, hentryInput]
        exact hparam.hinput
      · rw [hsetup.outputPreserved, hentryOutput]
        exact hparam.houtput
    exact ⟨params, 13, start, hparamsEq, hsteps, by omega, hstart,
      hloadsSetup, hstoresSetup, hnewtonSetup, hprefixSetup⟩
  · rcases hzero with ⟨i, aInv, hchosen, hpc, hdiff, hi, hm, hacc,
      honeData, hm2, heReg, hwReg, hn, hone, hzero⟩
    let params : CandidateBranch n (w - e) := .diagonalZero i aInv
    have hparamsEq : computeParamsAt Q e (le_of_lt he) = some params := by
      simpa [params] using hchosen
    let entry : RamState n w := {s with pc := pcCheckerEntry}
    obtain ⟨hentryRun, _, _, hentryBd, hentryData, hentryCtrl,
      hentryInput, hentryOutput, hentryLoads, hentryStores, hentryNewton⟩ :=
      ramSolver_candidate_entry Q he.le hparam (by rw [hchosen]; simp)
    have hentryRunEq : runStepsAt solverInstrAt 1 s = entry := by
      simpa [entry, pcCheckerEntry] using hentryRun
    have hentryI : entry.ctrl rI = i.val := by rw [hentryCtrl]; exact hi
    have hentryRowEnd : entry.ctrl rRowEnd = w - e := by rw [hentryCtrl]; exact hm
    have hentryAcc : entry.data dAcc = enc w aInv := by rw [hentryData]; exact hacc
    have hentryOne : entry.ctrl rOne = 1 := by rw [hentryCtrl]; exact hone
    have hentryE : entry.ctrl rE = e := by rw [hentryCtrl]; exact heReg
    have hentryN : entry.ctrl rN = n := by rw [hentryCtrl]; exact hn
    have hentryOneData : entry.data dOne = enc w aInv := by
      rw [hentryData]
      exact honeData
    obtain ⟨start, hsetup, hpcStart, htagStart, hloStart, hzeroStart,
      haccStart, hWStart, hMStart⟩ :=
      ramCheckZeroFromEntry (by simpa [entry] using hparam.hst)
        (by simp [entry, pcCheckerEntry])
        (by rw [hentryCtrl]; exact hdiff) hentryOne hentryBd
    obtain ⟨hsteps,hloadsSetup,hstoresSetup,hnewtonSetup,hprefixSetup⟩ :=
      checkerSetup (by rw [hpc]; decide) hparam.hbd hentryRunEq hentryLoads
        hentryStores hentryNewton hsetup
    have hstart : RamCheckStartContext he Q params start := by
      refine ⟨hsetup.endpointRunning, hpcStart, hloStart, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, trivial, hzeroStart, ?_, ?_, ?_, hsetup.endpointBounded⟩
      · simpa [params, evalTagOf] using htagStart
      · simpa [params, evalPivOf] using hWStart.trans hentryI
      · simpa [params, evalMOf] using hMStart.trans hentryRowEnd
      · rw [hsetup.ctrlFrame rN (by decide), hentryN]
      · rw [hsetup.ctrlFrame rOne (by decide), hentryOne]
      · rw [hsetup.ctrlFrame rE (by decide), hentryE]
      · simpa [params, evalAccOf] using haccStart.trans hentryAcc
      · exact computeParamsAt_evalSquareFacts he Q params hparamsEq
      · rw [hsetup.inputPreserved, hentryInput]
        exact hparam.hinput
      · rw [hsetup.outputPreserved, hentryOutput]
        exact hparam.houtput
    exact ⟨params, 12, start, hparamsEq, hsteps, by omega, hstart,
      hloadsSetup, hstoresSetup, hnewtonSetup, hprefixSetup⟩
  · rcases hsquare with ⟨i, j, aInv, s0, h2s, rInv, hchosen, hpc,
      hdiff, hi, hj, hlo, hacc, honeData, hm, heReg, hwReg, hn, hone, hzero⟩
    let params : CandidateBranch n (w - e) :=
      .diagonalSquare i j aInv s0 h2s rInv
    have hparamsEq : computeParamsAt Q e (le_of_lt he) = some params := by
      simpa [params] using hchosen
    let entry : RamState n w := {s with pc := pcCheckerEntry}
    obtain ⟨hentryRun, _, _, hentryBd, hentryData, hentryCtrl,
      hentryInput, hentryOutput, hentryLoads, hentryStores, hentryNewton⟩ :=
      ramSolver_candidate_entry Q he.le hparam (by rw [hchosen]; simp)
    have hentryRunEq : runStepsAt solverInstrAt 1 s = entry := by
      simpa [entry, pcCheckerEntry] using hentryRun
    have hentryI : entry.ctrl rI = i.val := by rw [hentryCtrl]; exact hi
    have hentryRowEnd : entry.ctrl rRowEnd = j.val := by rw [hentryCtrl]; exact hj
    have hentryM : entry.ctrl rM = w - e := by rw [hentryCtrl]; exact hm
    have hentryLo : entry.ctrl rLo = s0 := by rw [hentryCtrl]; exact hlo
    have hentryN : entry.ctrl rN = n := by rw [hentryCtrl]; exact hn
    have hentryOne : entry.ctrl rOne = 1 := by rw [hentryCtrl]; exact hone
    have hentryE : entry.ctrl rE = e := by rw [hentryCtrl]; exact heReg
    have hentryAcc : entry.data dAcc = enc w aInv := by rw [hentryData]; exact hacc
    have hentryOneData : entry.data dOne = enc w rInv := by
      rw [hentryData]
      exact honeData
    obtain ⟨start, hsetup, hpcStart, htagStart, hloStart, hzeroStart,
      hresPos, hdiv, hWStart, hMStart⟩ :=
      ramCheckSquareFromEntry_tagged he Q i j aInv s0 h2s rInv
        (by simpa [entry] using hparam.hst) (by simp [entry, pcCheckerEntry])
        (by rw [hentryCtrl]; exact hdiff)
        hentryM hentryLo hentryOne hparamsEq hentryBd
    obtain ⟨hsteps,hloadsSetup,hstoresSetup,hnewtonSetup,hprefixSetup⟩ :=
      checkerSetup (by rw [hpc]; decide) hparam.hbd hentryRunEq hentryLoads
        hentryStores hentryNewton hsetup
    have hstart : RamCheckStartContext he Q params start := by
      refine ⟨hsetup.endpointRunning, hpcStart, hloStart, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, hzeroStart, ?_, ?_, ?_, hsetup.endpointBounded⟩
      · exact htagStart
      · simpa [params, evalPivOf] using hWStart.trans hentryI
      · simpa [params, evalMOf] using hMStart.trans hentryRowEnd
      · rw [hsetup.ctrlFrame rN (by decide), hentryN]
      · rw [hsetup.ctrlFrame rOne (by decide), hentryOne]
      · rw [hsetup.ctrlFrame rE (by decide), hentryE]
      · simpa [params, evalAccOf] using hsetup.dataFrame dAcc (by decide) |>.trans hentryAcc
      · change start.data dOne = enc w rInv
        rw [hsetup.dataFrame dOne (by decide), hentryOneData]
      · exact computeParamsAt_evalSquareFacts he Q params hparamsEq
      · rw [hsetup.inputPreserved, hentryInput]
        exact hparam.hinput
      · rw [hsetup.outputPreserved, hentryOutput]
        exact hparam.houtput
    exact ⟨params, 17, start, hparamsEq, hsteps, by omega, hstart,
      hloadsSetup, hstoresSetup, hnewtonSetup, hprefixSetup⟩
  · exact (hparams hnone.1).elim

/-- Construct the arithmetic half of the persistent context directly from
the successful parameter selection. -/
theorem computeParamsAt_evalSquareFacts_of_eq {n w e : ℕ}
    (he : e < w) (Q : FormalQuadraticForm n w)
    (params : CandidateBranch n (w - e))
    (hparams : computeParamsAt Q e (le_of_lt he) = some params) :
    ∀ (piv sqp : Fin n) (aInv : Rw (w - e)) (s0 : ℕ)
      (h2s : s0 + s0 ≤ w - e)
      (rInv : Rw (w - e - (s0 + s0))),
      params = .diagonalSquare piv sqp aInv s0 h2s rInv →
      w - e - (s0 + s0) ≠ 1 →
      1 ≤ w - e - (s0 + s0) ∧
        2 ^ (s0 + s0) ∣
          ((squareTarget (activeFormAt Q e he.le) piv) s(sqp, sqp)).val :=
  computeParamsAt_evalSquareFacts he Q params hparams

/-- Reuse the persistent context to invoke the already verified evaluator
segment. Only the changing column cursor is supplied by the loop invariant. -/
theorem ramCheckEvalSegment_of_context {n w e : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (params : CandidateBranch n (w - e))
    (row col : Fin n) (s : RamState n w)
    (ctx : RamCheckEvalContext he Q params row s)
    (hCursor : s.ctrl rCursor = col.val) :
    ∃ steps y, steps ≤ 288 ∧
      RamSegmentContract s y steps (evalLoadsOf params col)
        ramCheckEvalDataClobbers ramCheckEvalCtrlClobbers ∧
      (((s.ctrl rCursor ≠ s.ctrl rLo ∧ y.pc = 847) ∨
        (s.ctrl rCursor = s.ctrl rLo ∧ s.data dTmp = 1 ∧ y.pc = 872) ∨
        (s.ctrl rCursor = s.ctrl rLo ∧ s.data dTmp ≠ 1 ∧ y.pc = 911)) ∧
      truncBV w (w - e) (y.data dX) =
        enc w (evalLM (activeFormAt Q e he.le) params col).1 ∧
      truncBV w (w - e) (y.data dCell) =
        enc w (evalLM (activeFormAt Q e he.le) params col).2 ∧
      y.data dCell = enc w (evalLM (activeFormAt Q e he.le) params col).2) := by
  exact ramCheckEvalSegment hn hw he Q params col s
    ctx.running ctx.pc ctx.tag ctx.pivot ctx.branchIndex ctx.dimension
    ctx.one ctx.content hCursor ctx.accumulator ctx.scalar ctx.squareFacts
    ctx.input ctx.bounded

end Dyadic.RankOne
