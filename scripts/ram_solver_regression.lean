module

import Dyadic.RankOne.RamProgramEF
import Dyadic.RankOne.RamSolverContent
import Dyadic.RankOne.RamCheckRows
public meta import Dyadic.RankOne.RamProgramEF
public meta import Dyadic.RankOne.RamSolverContent
public meta import Dyadic.RankOne.RamCheckRows

open Dyadic.RankOne
open Dyadic.RamFinish

namespace RamSolverRegression

private def i0 : Fin 2 := ⟨0, by decide⟩
private def i1 : Fin 2 := ⟨1, by decide⟩

private def form1 {w : ℕ} (a : Rw w) : FormalQuadraticForm 1 w := fun _ => a

private def form2 {w : ℕ} (a b c : Rw w) : FormalQuadraticForm 2 w := fun p =>
  if p = s(i0, i0) then a else if p = s(i0, i1) then b else c

private def i0_3 : Fin 3 := ⟨0, by decide⟩
private def i1_3 : Fin 3 := ⟨1, by decide⟩
private def i2 : Fin 3 := ⟨2, by decide⟩

private def form3 {w : ℕ} (a b c d e f : Rw w) : FormalQuadraticForm 3 w := fun p =>
  if p = s(i0_3, i0_3) then a else if p = s(i0_3, i1_3) then b else
  if p = s(i0_3, i2) then c else if p = s(i1_3, i1_3) then d else
  if p = s(i1_3, i2) then e else f

private def triples2 (w : ℕ) : List (Rw w × Rw w × Rw w) :=
  let values := (List.range (2 ^ w)).map fun k => (k : Rw w)
  values.flatMap fun a => values.flatMap fun b => values.map fun c => (a, b, c)

private def forms3 (w : ℕ) : List (FormalQuadraticForm 3 w) :=
  let values := (List.range (2 ^ w)).map fun k => (k : Rw w)
  values.flatMap fun a => values.flatMap fun b => values.flatMap fun c =>
    values.flatMap fun d => values.flatMap fun e =>
      values.map fun f => form3 a b c d e f

private def values1 (w : ℕ) : List (Rw w) :=
  (List.range (2 ^ w)).map fun k => (k : Rw w)

private def decodePairs {w : ℕ} : List (Rw w) → Option (List (Rw w × Rw w))
  | [] => some []
  | a :: b :: rest => (decodePairs rest).map fun tail => (a, b) :: tail
  | [_] => none

private def terminalResult {n w : ℕ} (s : RamState n w) :
    Option (List (Rw w × Rw w)) :=
  if s.pc = pcZeroDone ∨ s.pc = 907 then
    decodePairs (s.output.map fun x => (x.toNat : Rw w))
  else none

private def terminalShape {n w : ℕ} (s : RamState n w) : Bool :=
  if s.pc = 498 then
    decide (s.st = RamStatus.exitZero ∧ s.output = [])
  else if s.pc = pcZeroDone ∨ s.pc = 907 then
    decide (s.st = RamStatus.exitZero ∧ s.output.length = 2 * n)
  else false

/-! The monitor fetches once and shares that instruction between transition
execution and trace observations. `stepCached` routes only the current PC
through the already fetched value; its fallback preserves the ordinary
program for every other PC. -/

private def stepCached {n w : ℕ} (inst : Instr) (s : RamState n w) :
    RamState n w :=
  stepAt (fun pc => if pc == s.pc then inst else solverInstrAt pc) s

private theorem stepCached_eq {n w : ℕ} (s : RamState n w) :
    stepCached (solverInstrAt s.pc) s = stepAt solverInstrAt s := by
  simp [stepCached, stepAt]

private def readEvent {n w : ℕ} (inst : Instr) (s : RamState n w) : List ℕ :=
  if s.st = RamStatus.running then
    match inst with
    | .loadD _ ca => [s.ctrl ca]
    | _ => []
  else []

private def storeEvent {n w : ℕ} (inst : Instr) (s : RamState n w) : List ℕ :=
  if s.st = RamStatus.running then
    match inst with
    | .storeD ca _ => [s.ctrl ca]
    | _ => []
  else []

private def writtenControl : Instr → Option (Fin 16)
  | .eqD cd _ _ | .constC cd _ | .movC cd _ | .addC cd _ _
  | .subC cd _ _ | .mulC cd _ _ | .shrC cd _ _ | .cmpLTC cd _ _
  | .cmpEQC cd _ _ => some cd
  | _ => none

private def writtenControlBounded {n w : ℕ} (inst : Instr)
    (s : RamState n w) : Bool :=
  match writtenControl inst with
  | none => true
  | some c => decide (s.ctrl c < ctrlBound n w)

private structure MonitorResult (n w : ℕ) where
  done : Bool
  state : RamState n w
  steps : ℕ
  newtons : ℕ
  evals : ℕ
  comparisons : ℕ
  checkerEvals : ℕ
  emitterEvals : ℕ
  zeroStores : ℕ
  activeStores : ℕ
  loads : List ℕ
  stores : List ℕ
  safe : Bool
  failurePersistent : Bool
  cachedPairPreserved : Bool
  storeDiscipline : Bool

-- Bound the depth of Function.update closures without changing any register.
private def flattenState {n w : ℕ} (s : RamState n w) : RamState n w :=
  let d := Array.ofFn s.data
  let c := Array.ofFn s.ctrl
  { s with
    data := fun i => d[i.val]'(by simp [d])
    ctrl := fun i => c[i.val]'(by simp [c]) }

private theorem flattenState_eq {n w : ℕ} (s : RamState n w) : flattenState s = s := by
  simp [flattenState]

-- Prepend each reversed batch, restoring chronological order only at exit.
private def recordEvents (rev events : List ℕ) := events.reverseAux rev

private theorem recordEvents_eq (rev events : List ℕ) :
    (recordEvents rev events).reverse = rev.reverse ++ events := by
  simp [recordEvents, List.reverseAux_eq]

/-- Single-pass final-program monitor. Each transition uses the real fetch
function; instruction, load, store, evaluator, comparison and Newton
accounting all follow that same transition. It also checks that the checker
failure flag never recovers, an off-diagonal cell keeps the cached diagonal
pair until its cell return, and stores occur only in the output phase. -/
private def monitorGo {n w : ℕ} : ℕ → RamState n w → ℕ → ℕ → ℕ → ℕ →
    ℕ → ℕ → ℕ → ℕ → Bool → List ℕ → List ℕ →
    Bool → Bool → Bool → Option (BitVec w × BitVec w) →
    Bool → Bool → MonitorResult n w
  | 0, s, steps, newtons, evals, comparisons, checkerEvals, emitterEvals,
      zeroStores, activeStores, _checkerAccepted, loads, stores, safe,
      _failureSeen, failurePersistent, _cachedPair, cachedPairPreserved,
      storeDiscipline =>
      { done := s.st ≠ RamStatus.running, state := s, steps, newtons,
        evals, comparisons, checkerEvals, emitterEvals, zeroStores,
        activeStores, loads := loads.reverse, stores := stores.reverse, safe, failurePersistent,
        cachedPairPreserved, storeDiscipline }
  | fuel + 1, s, steps, newtons, evals, comparisons, checkerEvals,
      emitterEvals, zeroStores, activeStores, checkerAccepted, loads, stores, safe,
      failureSeen, failurePersistent, cachedPair, cachedPairPreserved,
      storeDiscipline =>
      if s.st ≠ RamStatus.running then
        { done := true, state := s, steps, newtons, evals, comparisons,
          checkerEvals, emitterEvals, zeroStores, activeStores, loads := loads.reverse, stores := stores.reverse,
          safe, failurePersistent, cachedPairPreserved,
          storeDiscipline }
      else
        let inst := solverInstrAt s.pc
        let next := stepCached inst s
        let s' := if steps % 16 == 15 then flattenState next else next
        let inBounds := s.pc < progLenSolver && writtenControlBounded inst s'
        let inChecker := 791 ≤ s.pc ∧ s.pc < 901
        let failedNow := inChecker && s.data dZero = 0
        let failurePersistent' := failurePersistent &&
          !(failureSeen && inChecker && s.data dZero ≠ 0)
        let failureSeen' := failureSeen || failedNow
        let cacheAtEntry := s.pc = 918 && s.ctrl rCursor ≠ s.ctrl rLo
        let cachedPair' := if cacheAtEntry then
            some (s.data dSh1, s.data dTmp) else cachedPair
        let cachedPairHereOk := match cachedPair with
          | none => true
          | some pair => s.data dSh1 == pair.1 && s.data dTmp == pair.2
        let cachedPairReturnOk := match cachedPair' with
          | none => true
          | some pair => if s'.pc = 795 then
              s'.data dSh1 == pair.1 && s'.data dTmp == pair.2 else true
        let cachedPairPreserved' := cachedPairPreserved &&
          cachedPairHereOk && cachedPairReturnOk
        let cachedPairNext := if cachedPair'.isSome && s'.pc = 795 then
            none else cachedPair'
        let stepLoads := readEvent inst s
        let stepStores := storeEvent inst s
        let checkerAccepted' := checkerAccepted ||
          (s.pc == 903 && s.ctrl rCond == 0 &&
            comparisons == triangular n && !failureSeen && failurePersistent)
        let storeDiscipline' := storeDiscipline &&
          (stepStores.isEmpty || s.pc == 45 || s.pc == 47 ||
            (checkerAccepted && (s.pc == 913 || s.pc == 915)))
        monitorGo fuel s' (steps + 1)
          (newtons + if s.pc = 71 then 1 else 0)
          (evals + if s.pc = 918 then 1 else 0)
          (comparisons + if s.pc = 896 then 1 else 0)
          (checkerEvals + if s.pc == 918 && !checkerAccepted then 1 else 0)
          (emitterEvals + if s.pc == 918 && checkerAccepted then 1 else 0)
          (zeroStores + if s.pc == 45 || s.pc == 47 then stepStores.length else 0)
          (activeStores + if s.pc == 913 || s.pc == 915 then stepStores.length else 0)
          checkerAccepted'
          (recordEvents loads (stepLoads))
          (recordEvents stores (stepStores))
          (safe && inBounds && decide (s'.st ≠ RamStatus.faulted))
          failureSeen' failurePersistent' cachedPairNext
          cachedPairPreserved' storeDiscipline'

private def solverFuel (n w : ℕ) : ℕ := 20000 + 1000 * n * n + 100 * Nat.clog 2 w

private def resultPairs {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    Option (List (Rw w × Rw w)) :=
  orderedResultMap (factorRankOne? hn hw Q)

private def firstMismatch2 {w : ℕ} (Q : FormalQuadraticForm 2 w) :
    Option (ℕ × ℕ) :=
  let e := formContent Q
  if he : e < w then
    match computeParamsAt Q e (formContent_le_width Q) with
    | none => none
    | some params =>
      ([(i0, i0), (i0, i1), (i1, i1)] : List (Fin 2 × Fin 2))
        |>.find? (fun ij => !(ramCheckCellMatches Q he params ij.1 ij.2))
        |>.map (fun ij => (ij.1.val, ij.2.val))
  else none

private def validate {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) : Bool :=
  let init := ramInitState n w (packedInput Q)
  let res := monitorGo (solverFuel n w) init 0 0 0 0 0 0 0 0 false [] []
    (decide (∀ c, init.ctrl c < ctrlBound n w))
    false true none true true
  let done := res.done
  let s := res.state
  let steps := res.steps
  let newtons := res.newtons
  let evals := res.evals
  let comparisons := res.comparisons
  let checkerEvals := res.checkerEvals
  let emitterEvals := res.emitterEvals
  let zeroStores := res.zeroStores
  let activeStores := res.activeStores
  let loads := res.loads
  let stores := res.stores
  let safe := res.safe
  let expected := resultPairs hn hw Q
  let params := computeParamsAt Q (formContent Q) (formContent_le_width Q)
  let activeExpected := decide (formContent Q < w)
  let expectedCheckerEntries :=
    if activeExpected && params.isSome then triangular n else 0
  let expectedEvalEntries :=
    expectedCheckerEntries +
      if activeExpected && expected.isSome then n else 0
  let expectedEmitterEntries := if s.pc == 907 then n else 0
  let expectedZeroStores := if s.pc == pcZeroDone then 2 * n else 0
  let expectedActiveStores := if s.pc == 907 then 2 * n else 0
  done && safe && terminalShape s &&
    decide (s.input = packedInput Q) &&
    decide (terminalResult s = expected) &&
    decide (newtons ≤ 2) &&
    decide (comparisons = expectedCheckerEntries) &&
    decide (evals = expectedEvalEntries) &&
    decide (checkerEvals = expectedCheckerEntries) &&
    decide (emitterEvals = expectedEmitterEntries) &&
    decide (checkerEvals = comparisons) &&
    decide (evals = checkerEvals + emitterEvals) &&
    decide (zeroStores = expectedZeroStores) &&
    decide (activeStores = expectedActiveStores) &&
    res.failurePersistent && res.cachedPairPreserved && res.storeDiscipline &&
    decide (loads.take (triangular n) = List.range (triangular n)) &&
    decide (loads.length ≤ 8 * triangular n + 105 * n) &&
    decide (steps ≤ 4521 * (n * n + Nat.clog 2 w)) &&
    if expected.isNone then decide (stores = [])
    else decide (stores = List.range (2 * n))

-- End-to-end RAM interpreter: 14 unary, 584 binary and 4160 ternary forms.
-- Exhaust every one-dimensional input at widths one through three.
#guard (values1 1).length + (values1 2).length + (values1 3).length = 14
#guard (values1 1).all fun a => validate (by decide) (by decide) (form1 a)
#guard (values1 2).all fun a => validate (by decide) (by decide) (form1 a)
#guard (values1 3).all fun a => validate (by decide) (by decide) (form1 a)

#guard (triples2 1).length + (triples2 2).length + (triples2 3).length = 584
#guard (triples2 1).all fun ⟨a, b, c⟩ =>
  validate (by decide) (by decide) (form2 a b c)
#guard (triples2 2).all fun ⟨a, b, c⟩ =>
  validate (by decide) (by decide) (form2 a b c)
#guard (triples2 3).all fun ⟨a, b, c⟩ =>
  validate (by decide) (by decide) (form2 a b c)

-- Exhaust every packed three-variable form at widths one and two: 64 + 4096
-- inputs. This includes zero, maximal coefficients, all mismatch positions,
-- and the success/rejection paths for every small branch shape.
#guard (forms3 1).length = 64
#guard (forms3 2).length = 4096
#guard (forms3 1).all fun Q => validate (by decide) (by decide) Q
#guard (forms3 2).all fun Q => validate (by decide) (by decide) Q

-- Larger-width reachable paths: nonzero content, residual-one/two/three
-- square shapes, Newton-derived inverses and both verifier outcomes.
#guard validate (by decide) (by decide) (form2 (6 : Rw 5) 0 0)
#guard validate (by decide) (by decide) (form2 (3 : Rw 4) 0 4)
#guard validate (by decide) (by decide) (form2 (3 : Rw 4) 2 4)
#guard validate (by decide) (by decide) (form2 (1 : Rw 5) 0 0)
#guard validate (by decide) (by decide) (form2 (3 : Rw 5) 0 0)
#guard validate (by decide) (by decide) (form2 (7 : Rw 6) 2 4)

-- Explicit strict-check failures: one rejects at the first cell, the other
-- reaches the final diagonal cell before rejecting. The real interpreter
-- monitor above still checks N comparisons, a persistent failure flag and
-- no output stores for both executions.
private def earlyMismatch : FormalQuadraticForm 2 2 :=
  form2 (2 : Rw 2) 2 1
private def lateMismatch : FormalQuadraticForm 2 2 :=
  form2 (1 : Rw 2) 0 1
#guard firstMismatch2 earlyMismatch = some (0, 0)
#guard firstMismatch2 lateMismatch = some (1, 1)
#guard validate (by decide) (by decide) earlyMismatch
#guard validate (by decide) (by decide) lateMismatch

-- Three-dimensional checker/emitter paths at the smallest widths, including
-- zero, diagonal-only and off-diagonal-only inputs.
#guard validate (by decide) (by decide)
  (form3 (0 : Rw 1) 0 0 0 0 0)
#guard validate (by decide) (by decide)
  (form3 (1 : Rw 1) 0 0 0 0 0)
#guard validate (by decide) (by decide)
  (form3 (0 : Rw 1) 1 0 0 0 0)
#guard validate (by decide) (by decide)
  (form3 (0 : Rw 2) 0 0 1 0 0)
#guard validate (by decide) (by decide)
  (form3 (1 : Rw 2) 2 3 0 1 2)
#guard validate (by decide) (by decide)
  (form3 (3 : Rw 3) 2 0 5 1 4)

end RamSolverRegression
