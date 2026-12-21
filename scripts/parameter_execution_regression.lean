module

import Dyadic.RankOne.ParameterSolverExecution
public meta import Dyadic.RankOne.ParameterSolverExecution

open Dyadic.RankOne

private def valueList (w : Nat) : List (Rw w) :=
  (List.range (2 ^ w)).map fun k => (k : Rw w)

private def f0 : Fin 2 := ⟨0, by decide⟩
private def f1 : Fin 2 := ⟨1, by decide⟩
private def g0 : Fin 3 := ⟨0, by decide⟩
private def g1 : Fin 3 := ⟨1, by decide⟩
private def g2 : Fin 3 := ⟨2, by decide⟩
private def h0 : Fin 1 := ⟨0, by decide⟩

private def form2 {w : Nat} (a b c : Rw w) : FormalQuadraticForm 2 w := fun p =>
  if p = s(f0, f0) then a else
  if p = s(f0, f1) then b else c

private def form3 {w : Nat} (a b c : Rw w) (cross : Rw w) : FormalQuadraticForm 3 w := fun p =>
  if p = s(g0, g0) then a else
  if p = s(g1, g1) then b else
  if p = s(g2, g2) then c else
  if p = s(g0, g1) then cross else 0

private def formOne {w : Nat} (a : Rw w) : FormalQuadraticForm 1 w := fun _ => a

private def runCheck {n w : Nat} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) : Bool :=
  let run := factorRankOneExecute Q hn hw
  let reference := orderedResultMap (factorRankOne? hn hw Q)
  decide (run.observable = reference ∧
    run.resources.chargedSteps ≤
      195 + 202 * n + 153 * triangular n + 146 * Nat.clog 2 w ∧
    run.resources.chargedSteps ≤ 550 * (n * n + Nat.clog 2 w) ∧
    run.resources.originalReads ≤ 5 + 14 * n + 13 * triangular n ∧
    run.resources.peakAuxWords ≤ 58 ∧
    (run.runtime.accepted = true →
      run.runtime.outputs.length = n ∧ run.resources.outputWrites = 2 * n) ∧
    (run.runtime.accepted = false →
      run.runtime.outputs = [] ∧ run.resources.outputWrites = 0))

private def successCheck {n w : Nat} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) : Bool :=
  let run := factorRankOneExecute Q hn hw
  runCheck hn hw Q && decide (run.runtime.accepted = true ∧
    run.runtime.outputs.length = n ∧ run.resources.outputWrites = 2 * n)

private def rejectCheck {n w : Nat} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) : Bool :=
  let run := factorRankOneExecute Q hn hw
  runCheck hn hw Q && decide (run.runtime.accepted = false ∧
    run.runtime.outputs = [] ∧ run.resources.outputWrites = 0)

private def allForms2 (w : Nat) (hw : 1 ≤ w) : Bool :=
  (valueList w).all fun a => (valueList w).all fun b => (valueList w).all fun c =>
    runCheck (by decide) hw (form2 a b c)

private def allForms1 (w : Nat) (hw : 1 ≤ w) : Bool :=
  (valueList w).all fun a => runCheck (by decide) hw (formOne a)

-- Exhaustive small dimensions and widths.
#guard allForms1 1 (by decide) = true
#guard allForms1 2 (by decide) = true
#guard allForms2 1 (by decide) = true
#guard allForms2 2 (by decide) = true
#guard allForms2 3 (by decide) = true

-- Canonical zero form: active-width dispatch is skipped and the canonical
-- first basis vector is emitted, including n = 1.
private def zeroOne : FormalQuadraticForm 1 1 := fun _ => 0
private def zeroTwo : FormalQuadraticForm 2 3 := fun _ => 0
#guard successCheck (by decide) (by decide) zeroOne
#guard successCheck (by decide) (by decide) zeroTwo
#guard (factorRankOneExecute zeroOne (by decide) (by decide)).runtime.outputs =
  [(canonicalFirstBasis 1 1 h0, (0 : Rw 1))]

-- Width one and dimension one nonzero inputs.
private def widthOneRankOne : FormalQuadraticForm 2 1 := form2 1 0 1
private def oneDimNonzero : FormalQuadraticForm 1 3 := formOne 3
#guard successCheck (by decide) (by decide) widthOneRankOne
#guard successCheck (by decide) (by decide) oneDimNonzero

-- Nonzero content: the computed content is retained and the active-width
-- branch still emits factors restored at the original width.
private def contentfulCross : FormalQuadraticForm 2 3 := form2 0 2 0
#guard formContent contentfulCross = 1
#guard successCheck (by decide) (by decide) contentfulCross
#guard (factorRankOneExecute contentfulCross (by decide) (by decide)).runtime.outputs =
  [((2 : Rw 3), (0 : Rw 3)), ((0 : Rw 3), (1 : Rw 3))]

-- Odd-cross branch.
private def oddCross : FormalQuadraticForm 2 3 := form2 0 1 0
#guard successCheck (by decide) (by decide) oddCross

-- Diagonal-zero branch, including width three.
private def diagonalZeroForm : FormalQuadraticForm 2 3 := form2 1 0 0
#guard successCheck (by decide) (by decide) diagonalZeroForm

-- Odd diagonal-content rejection.
private def oddContentReject : FormalQuadraticForm 2 3 := form2 1 0 2
#guard rejectCheck (by decide) (by decide) oddContentReject

-- First tie selection: the earliest odd diagonal pivot and earliest minimum
-- square pivot are retained.
private def tieForm : FormalQuadraticForm 3 3 := form3 1 7 7 0
private def tieBranchCheck : Bool :=
  match computeParamsAt tieForm 0 (by decide) with
  | some (.diagonalSquare pivot squarePivot _ _ _ _) =>
      decide (pivot = g0 ∧ squarePivot = g1)
  | _ => false
#guard tieBranchCheck
#guard runCheck (by decide) (by decide) tieForm

-- Residual widths one, two and three. The width-two example has square
-- target diagonal `(0, 4)` at width four, so `d = 2`, `s = 1`, and the
-- residual width is `4 - 2 = 2` (not the diagonal-zero branch).
private def residualOne : FormalQuadraticForm 2 3 := form2 1 0 4
private def residualTwo : FormalQuadraticForm 2 4 := form2 1 0 12
private def residualThree : FormalQuadraticForm 2 3 := form2 1 0 7
#guard successCheck (by decide) (by decide) residualOne
#guard successCheck (by decide) (by decide) residualTwo
#guard successCheck (by decide) (by decide) residualThree

-- Direct charged branch execution at content `e = 0`: constructor, pivots,
-- residual width and composed Newton call counts from the same executions.
private def branchRun {n w : ℕ} (Q : FormalQuadraticForm n w) (hw : 1 ≤ w) :=
  computeBranchExecute Q (Nat.zero_le w) hw

private def oddCrossBranchCheck : Bool :=
  match (branchRun oddCross (by decide)).value with
  | some (.oddCross i j _ _) => decide (i = f0 ∧ j = f1)
  | _ => false
#guard oddCrossBranchCheck
#guard (branchRun oddCross (by decide)).newtonCalls = 1

private def diagonalZeroBranchCheck : Bool :=
  match (branchRun diagonalZeroForm (by decide)).value with
  | some (.diagonalZero p _) => decide (p = f0)
  | _ => false
#guard diagonalZeroBranchCheck
#guard (branchRun diagonalZeroForm (by decide)).newtonCalls = 1

#guard decide ((branchRun oddContentReject (by decide)).value = none)
#guard (branchRun oddContentReject (by decide)).newtonCalls = 1

private def residualOneBranchCheck : Bool :=
  match (branchRun residualOne (by decide)).value with
  | some (.diagonalSquare p sp _ s _ _) =>
      decide (p = f0 ∧ sp = f1 ∧ s = 1 ∧ 3 - (s + s) = 1)
  | _ => false
#guard residualOneBranchCheck
#guard (branchRun residualOne (by decide)).newtonCalls = 1

private def residualTwoBranchCheck : Bool :=
  match (branchRun residualTwo (by decide)).value with
  | some (.diagonalSquare p sp _ s _ _) =>
      decide (p = f0 ∧ sp = f1 ∧ s = 1 ∧ 4 - (s + s) = 2)
  | _ => false
#guard residualTwoBranchCheck
#guard (branchRun residualTwo (by decide)).newtonCalls = 1

private def residualThreeBranchCheck : Bool :=
  match (branchRun residualThree (by decide)).value with
  | some (.diagonalSquare p sp _ s _ _) =>
      decide (p = f0 ∧ sp = f1 ∧ s = 0 ∧ 3 - (s + s) = 3)
  | _ => false
#guard residualThreeBranchCheck
#guard (branchRun residualThree (by decide)).newtonCalls = 2

private def tieChargedBranchCheck : Bool :=
  match (branchRun tieForm (by decide)).value with
  | some (.diagonalSquare p sp _ s _ _) =>
      decide (p = g0 ∧ sp = g1 ∧ s = 0 ∧ 3 - (s + s) = 3)
  | _ => false
#guard tieChargedBranchCheck
#guard (branchRun tieForm (by decide)).newtonCalls = 2

-- Late verification failure: branch selection succeeds, but the first two
-- triangular checks agree and the final diagonal coefficient mismatches.
private def lateMismatch : FormalQuadraticForm 2 3 := form2 1 0 3
private def lateBranchExists : Bool :=
  match computeParamsAt lateMismatch 0 (by decide) with
  | some _ => true
  | none => false
#guard lateBranchExists
#guard rejectCheck (by decide) (by decide) lateMismatch

-- Successful nonzero square output, compared with the reference payload by
-- runCheck and required to emit both coordinate pairs.
private def nonzeroSquare : FormalQuadraticForm 2 3 := form2 1 0 4
#guard successCheck (by decide) (by decide) nonzeroSquare
#guard (factorRankOneExecute nonzeroSquare (by decide) (by decide)).runtime.outputs.length = 2
