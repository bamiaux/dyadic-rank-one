module

import Dyadic.RankOne.TriangleExecution
public meta import Dyadic.RankOne.TriangleExecution

open Dyadic.RankOne

-- Cons is order sensitive. This accumulator is only used to observe order.
private def visit (n : Nat) :=
  triangleExecute (n := n) (fun (xs : List (Nat × Nat)) i j =>
    ⟨(i.val, j.val) :: xs, 0, 0, 0⟩) List.length []

example : (visit 0).value = [] ∧ (visit 0).updates = 0 := by decide
example : (visit 1).value = [(0, 0)] ∧ (visit 1).updates = 1 := by decide
example : (visit 2).value.reverse = [(0, 0), (0, 1), (1, 1)] ∧
    (visit 2).updates = 3 := by decide
example : (visit 3).value.reverse = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)] ∧
    (visit 3).updates = 6 := by decide

private def check {n w : Nat} (Q : FormalQuadraticForm n w) (value reads : Nat) : Bool :=
  let r := aggregateFormBitsExecute Q
  decide (r.value = value ∧ r.reads = reads ∧ r.updates = reads ∧ r.peak ≤ 9)

/-- info: true -/
#guard_msgs in
#eval check (fun _ => 0 : FormalQuadraticForm 0 0) 0 0 &&
  check (fun _ => 0 : FormalQuadraticForm 1 4) 0 1 &&
  check (fun _ => 15 : FormalQuadraticForm 2 4) 15 3 &&
  check (fun p => if p = s((0 : Fin 3), 0) then 1 else
    if p = s((2 : Fin 3), 2) then 8 else 0 : FormalQuadraticForm 3 4) 9 6 &&
  check (fun p => if p = s((0 : Fin 3), 2) then 4 else 0 : FormalQuadraticForm 3 4) 4 6
