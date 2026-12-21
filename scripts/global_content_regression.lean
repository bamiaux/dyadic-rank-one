module

import Dyadic.RankOne.GlobalContentExecution
public meta import Dyadic.RankOne.GlobalContentExecution

open Dyadic.RankOne

private def check {n w : Nat} (Q : FormalQuadraticForm n w) (value reads : Nat) : Bool :=
  let execution := executeFormContent Q
  decide (execution.result = value ∧
    execution.logicalReads = reads ∧
    execution.peakAuxWords ≤ 9 ∧
    execution.chargedSteps ≤
      14 + 11 * n + 8 * (n * (n + 1) / 2) + 17 * Nat.clog 2 w)

example : (executeFormContent (fun _ => 0 : FormalQuadraticForm 0 0)).result = 0 := by decide
example : (executeFormContent (fun _ => 0 : FormalQuadraticForm 1 5)).result = 5 := by decide
example : (executeFormContent (fun p => if p = s((0 : Fin 1), 0) then 1 else 0 :
    FormalQuadraticForm 1 5)).result = 0 := by decide
example : (executeFormContent (fun p => if p = s((0 : Fin 2), 0) then 16 else 0 :
    FormalQuadraticForm 2 5)).result = 4 := by decide
example : (executeFormContent (fun p => if p = s((0 : Fin 3), 2) then 4 else 0 :
    FormalQuadraticForm 3 5)).result = 2 := by decide

/-- info: true -/
#guard_msgs in
#eval check (fun _ => 0 : FormalQuadraticForm 0 0) 0 0 &&
  check (fun _ => 0 : FormalQuadraticForm 2 0) 0 3 &&
  check (fun _ => 0 : FormalQuadraticForm 3 5) 5 6 &&
  check (fun p => if p = s((0 : Fin 1), 0) then 1 else 0 :
    FormalQuadraticForm 1 5) 0 1 &&
  check (fun p => if p = s((0 : Fin 2), 0) then 16 else 0 :
    FormalQuadraticForm 2 5) 4 3 &&
  check (fun p => if p = s((0 : Fin 3), 2) then 4 else 0 :
    FormalQuadraticForm 3 5) 2 6
