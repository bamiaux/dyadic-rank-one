module

import Dyadic.RankOne.CandidateExecution
public meta import Dyadic.RankOne.CandidateExecution

open Dyadic.RankOne

private def i0 : Fin 1 := ⟨0, by decide⟩
private def a0 : Fin 2 := ⟨0, by decide⟩
private def a1 : Fin 2 := ⟨1, by decide⟩
private def b0 : Fin 3 := ⟨0, by decide⟩
private def b1 : Fin 3 := ⟨1, by decide⟩

private def zeroOne : FormalQuadraticForm 1 1 := fun _ => 0
private def zeroTwo : FormalQuadraticForm 2 3 := fun _ => 0
private def zeroTwoWide : FormalQuadraticForm 2 5 := fun _ => 0
private def zeroTwoFullResidual : FormalQuadraticForm 2 4 := fun _ => 0
private def zeroThree : FormalQuadraticForm 3 5 := fun _ => 0
private def badDiagonal : FormalQuadraticForm 2 3 := fun p =>
  if p = s(a1, a1) then 1 else 0
private def badFirstDiagonal : FormalQuadraticForm 2 3 := fun p =>
  if p = s(a0, a0) then 1 else 0
private def offDiagonal : FormalQuadraticForm 2 3 := fun p =>
  if p = s(a0, a1) then 1 else 0
private def contentfulOffDiagonal : FormalQuadraticForm 2 3 := fun p =>
  if p = s(a0, a1) then 2 else 0
private def xSqMinus4YSq : FormalQuadraticForm 2 3 := fun p =>
  if p = s(a0, a0) then 1 else if p = s(a1, a1) then 4 else 0
private def xSqMinusYSq : FormalQuadraticForm 2 3 := fun p =>
  if p = s(a0, a0) then 1 else if p = s(a1, a1) then 7 else 0

private def localAgrees {n w e : Nat} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (params : CandidateBranch n (w - e))
    (k : Fin n) : Bool :=
  let run := evalLMExecute Q he hstrict params k
  decide (run.value = evalLM (activeFormAt Q e he) params k ∧
    run.chargedSteps ≤ 57 ∧ run.originalReads ≤ 5 ∧ run.peakAuxWords ≤ 20)

private def branchCheck {n w e : Nat} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (params : CandidateBranch n (w - e)) : Bool :=
  let run := candidatePhaseExecute Q he hstrict params
  decide (run.accepted = true ∧ run.triangleChecks = triangular n ∧
    run.peakAuxWords ≤ 47 ∧
    run.chargedSteps ≤ 13 + 76 * n + 131 * triangular n ∧
    run.originalReads ≤ 5 * n + 11 * triangular n)

-- Every candidate branch uses the same on-demand evaluator contract.
#guard localAgrees (n := 2) (w := 3) (e := 0) offDiagonal (by decide) (by decide)
  (.oddCross a0 a1 0 (-1)) a0
#guard localAgrees (n := 2) (w := 3) (e := 0) zeroTwo (by decide) (by decide)
  (.diagonalZero a0 1) a1
#guard localAgrees (n := 2) (w := 3) (e := 0) zeroTwo (by decide) (by decide)
  (.diagonalSquare a0 a1 0 1 (by decide) 0) a1
#guard localAgrees (n := 2) (w := 3) (e := 0) zeroTwo (by decide) (by decide)
  (.diagonalSquare a0 a1 0 1 (by decide) 0) a0
#guard localAgrees (n := 2) (w := 4) (e := 0) zeroTwoFullResidual (by decide) (by decide)
  (.diagonalSquare a0 a1 0 2 (by decide) 0) a1
#guard branchCheck (n := 2) (w := 3) (e := 0) offDiagonal (by decide) (by decide)
  (.oddCross a0 a1 0 (-1))
#guard branchCheck (n := 2) (w := 3) (e := 0) zeroTwo (by decide) (by decide)
  (.diagonalZero a0 1)
#guard branchCheck (n := 2) (w := 3) (e := 0) zeroTwo (by decide) (by decide)
  (.diagonalSquare a0 a1 0 1 (by decide) 0)

-- An off-diagonal-only rank-one form checks and emits the same two factors.
private def offDiagonalRun := candidatePhaseExecute (n := 2) (w := 3) (e := 0) offDiagonal
  (by decide : 0 ≤ 3) (by decide : 0 < 3) (.oddCross a0 a1 0 (-1))

#guard offDiagonalRun.accepted
#guard offDiagonalRun.outputs =
  [((1 : Rw 3), (0 : Rw 3)), ((0 : Rw 3), (1 : Rw 3))]
#guard offDiagonalRun.outputWrites = 4
#guard offDiagonalRun.outputIterations = 2
#guard offDiagonalRun.triangleChecks = 3
#guard offDiagonalRun.originalReads ≤ 43
#guard offDiagonalRun.peakAuxWords ≤ 47
#guard offDiagonalRun.chargedSteps ≤ 13 + 76 * 2 + 131 * 3

-- Zero inputs cover width one and a larger dimension; zero forms are emitted
-- only after the verifier has checked every triangular coefficient.
private def zeroOneRun := candidatePhaseExecute (n := 1) (w := 1) (e := 0) zeroOne
  (by decide : 0 ≤ 1) (by decide : 0 < 1) (.diagonalZero i0 1)
private def zeroThreeRun := candidatePhaseExecute (n := 3) (w := 5) (e := 0) zeroThree
  (by decide : 0 ≤ 5) (by decide : 0 < 5) (.diagonalZero b0 1)

#guard zeroOneRun.accepted && zeroOneRun.outputs = [((0 : Rw 1), 0)] &&
  zeroOneRun.triangleChecks = 1 && zeroOneRun.outputWrites = 2
#guard zeroThreeRun.accepted && zeroThreeRun.outputs =
  [((0 : Rw 5), 0), ((0 : Rw 5), 0), ((0 : Rw 5), 0)] &&
  zeroThreeRun.triangleChecks = 6 && zeroThreeRun.outputWrites = 6

-- The square-root branch is also executed through check and output.
private def squareZeroRun := candidatePhaseExecute (n := 2) (w := 5) (e := 0) zeroTwoWide
  (by decide) (by decide)
  (.diagonalSquare a0 a1 0 1 (by decide) 0)
#guard squareZeroRun.accepted && squareZeroRun.outputs.length = 2 &&
  squareZeroRun.outputWrites = 4 && squareZeroRun.triangleChecks = 3

-- Residual width zero is handled by the same guarded branch computation.
private def residualZeroRun := candidatePhaseExecute (n := 2) (w := 4) (e := 0)
  zeroTwoFullResidual (by decide) (by decide)
  (.diagonalSquare a0 a1 0 2 (by decide) 0)
#guard residualZeroRun.accepted && residualZeroRun.outputs.length = 2 &&
  residualZeroRun.triangleChecks = 3

-- Nonzero diagonal-square cases distinguish the residual-one and residual-
-- three paths, including the sign of the second factor.
private def squareResidualOneRun := candidatePhaseExecute (n := 2) (w := 3) (e := 0)
  xSqMinus4YSq (by decide) (by decide)
  (.diagonalSquare a0 a1 1 1 (by decide) 1)
#guard squareResidualOneRun.accepted && squareResidualOneRun.outputs =
  [((1 : Rw 3), (1 : Rw 3)), ((2 : Rw 3), (6 : Rw 3))]
#guard squareResidualOneRun.originalReads = 33 &&
  squareResidualOneRun.outputWrites = 4 && squareResidualOneRun.triangleChecks = 3

private def squareResidualThreeRun := candidatePhaseExecute (n := 2) (w := 3) (e := 0)
  xSqMinusYSq (by decide) (by decide)
  (.diagonalSquare a0 a1 1 0 (by decide) 1)
#guard squareResidualThreeRun.accepted && squareResidualThreeRun.outputs =
  [((1 : Rw 3), (1 : Rw 3)), ((1 : Rw 3), (7 : Rw 3))]
#guard squareResidualThreeRun.originalReads = 33 &&
  squareResidualThreeRun.outputWrites = 4 && squareResidualThreeRun.triangleChecks = 3

-- The evaluator reads the original form at nonzero content and still emits
-- factors at the original width after successful active-width verification.
private def contentRun := candidatePhaseExecute (n := 2) (w := 3) (e := 1)
  contentfulOffDiagonal (by decide) (by decide) (.oddCross a0 a1 0 (-1))
#guard contentRun.accepted && contentRun.outputs =
  [((2 : Rw 3), (0 : Rw 3)), ((0 : Rw 3), (1 : Rw 3))]
#guard contentRun.triangleChecks = 3 && contentRun.outputWrites = 4

private def rejectedRun := candidatePhaseExecute (n := 2) (w := 3) (e := 0)
  badDiagonal (by decide) (by decide) (.diagonalZero a0 1)
#guard !rejectedRun.accepted && rejectedRun.outputs = [] &&
  rejectedRun.outputWrites = 0 && rejectedRun.outputIterations = 0 &&
  rejectedRun.triangleChecks = 3

-- For n=2 the ordered triangular coordinates are (0,0), (0,1), (1,1).
-- This input matches at the first two updates and mismatches only at the last.
private def lastMatchFirst := candidateCheckUpdate badDiagonal
  (by decide : 0 ≤ 3) (by decide : 0 < 3) (.diagonalZero a0 1) true a0 a0
private def lastMatchSecond := candidateCheckUpdate badDiagonal
  (by decide : 0 ≤ 3) (by decide : 0 < 3) (.diagonalZero a0 1)
  lastMatchFirst.value a0 a1
private def lastMismatch := candidateCheckUpdate badDiagonal
  (by decide : 0 ≤ 3) (by decide : 0 < 3) (.diagonalZero a0 1)
  lastMatchSecond.value a1 a1
#guard lastMatchFirst.value && lastMatchSecond.value && !lastMismatch.value

-- A first mismatch also completes the strict full pass and emits nothing.
private def firstMismatchRun := candidatePhaseExecute (n := 2) (w := 3) (e := 0)
  badFirstDiagonal (by decide) (by decide) (.diagonalZero a0 0)
private def firstMismatch := candidateCheckUpdate badFirstDiagonal
  (by decide : 0 ≤ 3) (by decide : 0 < 3) (.diagonalZero a0 0) true a0 a0
#guard !firstMismatch.value
#guard !firstMismatchRun.accepted && firstMismatchRun.outputs = [] &&
  firstMismatchRun.outputWrites = 0 && firstMismatchRun.outputIterations = 0 &&
  firstMismatchRun.triangleChecks = 3
