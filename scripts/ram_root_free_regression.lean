module

import Dyadic.RankOne.RamRootFreeCorrect
public meta import Dyadic.RankOne.RamRootFreeCorrect

open Dyadic.RankOne Dyadic.RamRootFree

#print axioms noStores
#print axioms storage
#print axioms front_correct
#print axioms ramRootFree_correct

private def flattenState {n w : Nat} (s : RamState n w) : RamState n w :=
  let d := Array.ofFn s.data
  let c := Array.ofFn s.ctrl
  { s with
    data := fun i => d[i.val]'(by simp [d])
    ctrl := fun i => c[i.val]'(by simp [c]) }

private theorem flattenState_eq {n w : Nat} (s : RamState n w) : flattenState s = s := by
  simp [flattenState]

#print axioms flattenState_eq

-- Observe the terminal state at the budget boundary without stepping past it.
private def ramDecision {n w : Nat} (Q : FormalQuadraticForm n w) : Option Bool := Id.run do
  let mut state := ramInitState n w (packedInput Q)
  for step in [:stepBudget n w] do
    if state.st != .running then
      if !state.output.isEmpty then return none
      if state.st == RamStatus.exitZero then return some true
      if state.st == RamStatus.exitActive then return some false
      return none
    state := stepAt prog state
    if step % 16 == 15 then state := flattenState state
  if !state.output.isEmpty then return none
  if state.st == RamStatus.exitZero then return some true
  if state.st == RamStatus.exitActive then return some false
  return none

private def agrees {n w : Nat} (Q : FormalQuadraticForm n w) : Bool :=
  ramDecision Q == some (decideRankOne Q)

-- Pack by columns, with the diagonal last. The oracle computes products by
-- natural arithmetic directly, without calling formalProduct or the solver.
private def unpack (n w code : Nat) : FormalQuadraticForm n w :=
  Sym2.lift ⟨fun i j =>
    let k := max i.val j.val
    (code / (2 ^ w) ^ (k * (k + 1) / 2 + min i.val j.val) : Nat),
    by intro i j; simp [_root_.max_comm, _root_.min_comm]⟩

private def packedProduct (n w u v : Nat) : Nat := Id.run do
  let base := 2 ^ w
  let digit := fun x i => x / base ^ i % base
  let mut code := 0
  let mut place := 1
  for j in [:n] do
    for i in [:j+1] do
      let extra := if i = j then 0 else digit u j * digit v i
      code := code + place * ((digit u i * digit v j + extra) % base)
      place := place * base
  return code

private def exhaustive (n w : Nat) : IO Unit := do
  let count := (2^w)^(triangular n)
  let vectors := (2^w)^n
  let mut table := Array.replicate count false
  for u in [:vectors] do
    for v in [:vectors] do
      table := table.set! (packedProduct n w u v) true
  for code in [:count] do
    unless ramDecision (unpack n w code) == some table[code]! do
      throw <| IO.userError s!"RAM mismatch n={n} w={w} code={code}"
  IO.println s!"n={n} w={w} checked {count}"

#eval do
  for w in [1,2,3] do
    exhaustive 1 w
    exhaustive 2 w
  exhaustive 3 1
  for c in [0, 1, 21, 64, 83, 511, 4095] do
    unless agrees (unpack 3 2 c) do throw <| IO.userError s!"ternary mismatch {c}"
  exhaustive 4 1
  if (← IO.getEnv "DYADIC_ROOT_FREE_SLOW") == some "1" then
    exhaustive 2 4
    exhaustive 3 2

-- Wide inputs, including reduction down to one or two active bits.
private def binary64 (a b c : Nat) : Bool :=
  let Q := unpack 2 64 (a + 2^64 * (b + 2^64 * c))
  let r := decideRankOneExecute Q
  if agrees Q && r.value == decideRankOne Q then r.value else panic! "wide decision mismatch"

#guard binary64 1 0 7  -- -7 is an odd square
#guard !binary64 1 0 1
#guard binary64 1 1 0
#guard !binary64 1 1 1
#guard binary64 (2^63) 0 (2^63)
#guard !binary64 (2^62) 0 (2^62)
#guard !binary64 (2^63) (2^63) (2^63)
#guard binary64 1 0 (3 * 2^62)
#guard !binary64 1 0 (2^61)
