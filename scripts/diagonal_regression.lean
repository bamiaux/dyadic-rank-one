module

import Dyadic.RankOne.DiagonalPivotExecution
public meta import Dyadic.RankOne.DiagonalPivotExecution

open Dyadic.RankOne

private def diagonal3 (a b c : Rw 5) : FormalQuadraticForm 3 5 := fun p =>
  if p = s((0 : Fin 3), 0) then a else
  if p = s((1 : Fin 3), 1) then b else
  if p = s((2 : Fin 3), 2) then c else 0

private def contentCheck {n m : Nat} (S : FormalQuadraticForm n m) (expected : Nat) : Bool :=
  let e := executeDiagonalContent S
  decide (e.result = expected ∧ e.logicalReads = n ∧ e.peakAuxWords ≤ 8 ∧
    e.chargedSteps ≤ 13 + 7 * n + 17 * Nat.clog 2 m)

private def oddCheck {n m : Nat} (S : FormalQuadraticForm n m)
    (expected : Option (Fin n)) : Bool :=
  let e := firstOddDiagonalExecute S
  decide (e.value = expected ∧ e.reads = n ∧ e.peak ≤ 6 ∧
    e.steps ≤ 5 + 10 * n)

private def minCheck {n m : Nat} (S : FormalQuadraticForm n m) (d : Nat)
    (expected : Option (Fin n)) : Bool :=
  let e := firstMinDiagonalExecute S d
  decide (e.value = expected ∧ e.reads = n ∧ e.peak ≤ 8 ∧
    e.steps ≤ 5 + 21 * n)

private def contentPivotCheck {n m : Nat} (S : FormalQuadraticForm n m)
    (content : Nat) (pivot : Option (Fin n)) : Bool :=
  let e := executeDiagonalContentMinimumPivot S
  decide (e.content = content ∧ e.pivot = pivot ∧ e.logicalReads = 2 * n ∧
    e.peakAuxWords ≤ 8 ∧
    e.chargedSteps ≤ 19 + 28 * n + 17 * Nat.clog 2 m)

private def allZeroDiagOffDiagonal : FormalQuadraticForm 3 5 := fun p =>
  if p = s((0 : Fin 3), 2) then 4 else 0

private def oddFirstAndLast : FormalQuadraticForm 3 5 := fun p =>
  if p = s((0 : Fin 3), 0) then 1 else
  if p = s((2 : Fin 3), 2) then 3 else 0

private def oddLastOnly : FormalQuadraticForm 3 5 := fun p =>
  if p = s((2 : Fin 3), 2) then 3 else 0

private def competingMinimum : FormalQuadraticForm 3 5 :=
  diagonal3 8 4 16

private def tiedMinimum : FormalQuadraticForm 3 5 :=
  diagonal3 4 8 12

/-- info: true -/
#guard_msgs in
#eval contentCheck (fun _ => 0 : FormalQuadraticForm 0 5) 5 &&
  oddCheck (fun _ => 0 : FormalQuadraticForm 0 5) none &&
  minCheck (fun _ => 0 : FormalQuadraticForm 0 5) 0 none &&
  contentCheck (fun _ => 0 : FormalQuadraticForm 3 0) 0 &&
  contentCheck (fun p => if p = s((0 : Fin 2), 0) then 2 else
    if p = s((1 : Fin 2), 1) then 4 else 0 : FormalQuadraticForm 2 3) 1 &&
  contentCheck allZeroDiagOffDiagonal 5 &&
  contentCheck (fun p => if p = s((0 : Fin 1), 0) then 1 else 0 :
    FormalQuadraticForm 1 1) 0 &&
  contentCheck (fun p => if p = s((0 : Fin 1), 0) then 4 else 0 :
    FormalQuadraticForm 1 3) 2 &&
  contentCheck (fun p => if p = s((0 : Fin 1), 0) then 128 else 0 :
    FormalQuadraticForm 1 8) 7 &&
  oddCheck (fun _ => 0 : FormalQuadraticForm 3 0) (some 0) &&
  oddCheck allZeroDiagOffDiagonal none &&
  oddCheck (fun p => if p = s((0 : Fin 1), 0) then 1 else 0 :
    FormalQuadraticForm 1 1) (some 0) &&
  oddCheck (fun p => if p = s((0 : Fin 1), 0) then 4 else 0 :
    FormalQuadraticForm 1 3) none &&
  oddCheck (fun p => if p = s((0 : Fin 1), 0) then 128 else 0 :
    FormalQuadraticForm 1 8) none &&
  oddCheck oddFirstAndLast (some 0) &&
  oddCheck oddLastOnly (some 2) &&
  minCheck (fun _ => 0 : FormalQuadraticForm 3 0) 0 (some 0) &&
  minCheck (fun _ => 0 : FormalQuadraticForm 3 0) 1 none &&
  minCheck (fun p => if p = s((0 : Fin 1), 0) then 1 else 0 :
    FormalQuadraticForm 1 1) 0 (some 0) &&
  minCheck (fun p => if p = s((0 : Fin 1), 0) then 1 else 0 :
    FormalQuadraticForm 1 1) 1 none &&
  minCheck (fun p => if p = s((0 : Fin 1), 0) then 4 else 0 :
    FormalQuadraticForm 1 3) 2 (some 0) &&
  minCheck (fun p => if p = s((0 : Fin 1), 0) then 4 else 0 :
    FormalQuadraticForm 1 3) 3 none &&
  minCheck (fun p => if p = s((0 : Fin 1), 0) then 128 else 0 :
    FormalQuadraticForm 1 8) 7 (some 0) &&
  minCheck (fun p => if p = s((0 : Fin 1), 0) then 128 else 0 :
    FormalQuadraticForm 1 8) 8 none &&
  minCheck (fun p => if p = s((0 : Fin 2), 0) then 2 else
    if p = s((1 : Fin 2), 1) then 4 else 0 : FormalQuadraticForm 2 3) 1 (some 0) &&
  minCheck competingMinimum 2 (some 1) &&
  minCheck competingMinimum 1 none &&
  minCheck competingMinimum 4 (some 2) &&
  minCheck competingMinimum 5 none &&
  minCheck competingMinimum 6 none &&
  minCheck tiedMinimum 2 (some 0) &&
  contentPivotCheck (fun _ => 0 : FormalQuadraticForm 0 0) 0 none &&
  contentPivotCheck (fun _ => 0 : FormalQuadraticForm 3 0) 0 (some 0) &&
  contentPivotCheck competingMinimum 2 (some 1) &&
  contentPivotCheck tiedMinimum 2 (some 0) &&
  contentPivotCheck allZeroDiagOffDiagonal 5 (some 0)
