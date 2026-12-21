module

import Dyadic.RankOne.RootFreeExecution
public meta import Dyadic.RankOne.RootFreeExecution

open Dyadic.RankOne

#print axioms RootFree.crossTest_iff
#print axioms RootFree.squarePivot_iff
#print axioms RootFree.squareTest_iff
#print axioms RootFree.primitiveTest_iff
#print axioms decideRankOne_iff
#print axioms decideRankOne_eq_isSome

#print axioms RootFree.targetContent_spec
#print axioms RootFree.crossRun_spec
#print axioms RootFree.reducedRun_spec
#print axioms RootFree.targetRun_spec
#print axioms RootFree.activeRun_spec
#print axioms decideRankOneExecute_spec
#print axioms decideRankOneExecute_contract

-- Pack by columns, with the diagonal last. The oracle computes coefficients
-- by natural arithmetic directly, without calling formalProduct or the solver.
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
  let count := (2 ^ w) ^ (n * (n + 1) / 2)
  let vectors := (2 ^ w) ^ n
  let mut table := Array.replicate count false
  for u in [:vectors] do
    for v in [:vectors] do
      table := table.set! (packedProduct n w u v) true
  for code in [:count] do
    let Q := unpack n w code
    let r := decideRankOneExecute Q
    let actual := r.value
    unless actual == decideRankOne Q &&
        r.chargedSteps ≤ 128 + 96*n + 138*triangular n + 34*Nat.clog 2 w &&
        r.originalReads ≤ 3 + 4*n + 10*triangular n && r.peakAuxWords ≤ 37 do
      throw <| IO.userError s!"contract mismatch n={n} w={w} code={code}"
    unless actual == table[code]! do
      throw <| IO.userError s!"mismatch n={n} w={w} code={code}"
  IO.println s!"n={n} w={w} checked {count} forms"

#eval do
  for w in [1,2,3,4,5] do
    exhaustive 1 w
    exhaustive 2 w
  exhaustive 3 1
  exhaustive 3 2
  exhaustive 4 1

-- Wide inputs, including reduction down to one or two active bits.
private def binary64 (a b c : Nat) : Bool :=
  let Q := unpack 2 64 (a + 2^64 * (b + 2^64 * c))
  let r := decideRankOneExecute Q
  if r.value == decideRankOne Q then r.value else panic! "wide decision mismatch"

#guard binary64 1 0 7  -- -7 is an odd square
#guard !binary64 1 0 1
#guard binary64 1 1 0
#guard !binary64 1 1 1
#guard binary64 (2^63) 0 (2^63)
#guard !binary64 (2^62) 0 (2^62)
#guard !binary64 (2^63) (2^63) (2^63)
#guard binary64 1 0 (3 * 2^62)
#guard !binary64 1 0 (2^61)

-- For n=2 the initial OR takes three reads, then the cross scan one.
-- Cross acceptance adds two gate reads and 3 × 8 cell reads.
-- Diagonal selection adds two reads, then the cached pivot one and the
-- target OR nine. Residual selection takes six, the gate two, the sweep 3 × 5.
private def reads (a b c : Nat) : Nat :=
  (decideRankOneExecute (unpack 2 4 (a + 16*b + 256*c))).originalReads

#guard reads 0 0 0 == 3
#guard reads 1 1 1 == 6
#guard reads 1 1 0 == 30
#guard reads 1 0 0 == 16
#guard reads 1 0 2 == 16
#guard reads 1 0 1 == 24
#guard reads 1 0 15 == 39
