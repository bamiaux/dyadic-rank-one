module

import Dyadic.RankOne.RamSolverContent
import Dyadic.RankOne.RamNewton
import Dyadic.RankOne.RamLinked
public meta import Dyadic.RankOne.RamSolverContent
public meta import Dyadic.RankOne.RamNewton
public meta import Dyadic.RankOne.RamLinked

open Dyadic.RankOne
open Dyadic.RamFinish

namespace RamRegression

private def valueList (w : Nat) : List (Rw w) :=
  (List.range (2 ^ w)).map fun k => (k : Rw w)

private def f0 : Fin 2 := ⟨0, by decide⟩
private def f1 : Fin 2 := ⟨1, by decide⟩

private def form2 {w : Nat} (a b c : Rw w) : FormalQuadraticForm 2 w := fun p =>
  if p = s(f0, f0) then a else
  if p = s(f0, f1) then b else c

private def formOne {w : Nat} (a : Rw w) : FormalQuadraticForm 1 w := fun _ => a

private def g0 : Fin 3 := ⟨0, by decide⟩
private def g1 : Fin 3 := ⟨1, by decide⟩
private def g2 : Fin 3 := ⟨2, by decide⟩

private def form3 {w : Nat} (a b c d e f : Rw w) : FormalQuadraticForm 3 w :=
  fun p =>
    if p = s(g0, g0) then a else
    if p = s(g0, g1) then b else
    if p = s(g0, g2) then c else
    if p = s(g1, g1) then d else
    if p = s(g1, g2) then e else f

private def boundOf (n w : ℕ) : ℕ :=
  21 + 18 * n + 6 * triangular n + 11 * Nat.clog 2 w

private def runFinal {n w : ℕ} (Q : FormalQuadraticForm n w) : RamState n w :=
  runStepsAt ramInstrAt (boundOf n w) (ramInitState n w (packedInput Q))

/-- Full trace check for one packed form at the certified step bound. -/
private def contentCheck {n w : ℕ} (Q : FormalQuadraticForm n w) : Bool :=
  let y := runFinal Q
  let e := formContent Q
  decide (y.ctrl rE = e) &&
  (List.finRange 16).all (fun c => decide (y.ctrl c < ctrlBound n w)) &&
  decide (y.input = packedInput Q) &&
  decide (loadAddrsAt ramInstrAt (boundOf n w)
      (ramInitState n w (packedInput Q)) = List.range (triangular n)) &&
  if decide (e = w) then
    decide (y.st = RamStatus.exitZero ∧ y.output = zeroScalarPairs n w ∧
      y.output.length = 2 * n ∧
      storeAddrsAt ramInstrAt (boundOf n w)
          (ramInitState n w (packedInput Q)) = List.range (2 * n))
  else
    decide (y.st = RamStatus.exitActive ∧ y.ctrl rM = w - e ∧ y.output = [] ∧
      storeAddrsAt ramInstrAt (boundOf n w)
          (ramInitState n w (packedInput Q)) = [])

private def allForms2 (w : Nat) : Bool :=
  (valueList w).all fun a => (valueList w).all fun b => (valueList w).all fun c =>
    contentCheck (form2 a b c)

private def allForms1 (w : Nat) : Bool :=
  (valueList w).all fun a => contentCheck (formOne a)

-- Exhaustive small dimensions and widths (powers of two included).
#guard allForms1 1 = true
#guard allForms1 2 = true
#guard allForms1 3 = true
#guard allForms2 1 = true
#guard allForms2 2 = true
#guard allForms2 3 = true

-- n = 3 targeted forms: zero, last-cell-only minimum, cross-only minimum,
-- low single bit at width 5, high single bit (content 3) at width 4,
-- and a width-8 form whose only nonzero entry is the last diagonal.
private def zero3 : FormalQuadraticForm 3 4 := fun _ => 0
private def lastOnly3 : FormalQuadraticForm 3 4 := form3 0 0 0 0 0 2
private def crossOnly3 : FormalQuadraticForm 3 4 := form3 0 0 1 0 0 0
private def lowBit5 : FormalQuadraticForm 3 5 := form3 1 0 0 0 0 0
private def highBit4 : FormalQuadraticForm 3 4 := form3 8 0 0 0 0 0
private def lastDiag8 : FormalQuadraticForm 3 8 := form3 0 0 0 0 0 128

#guard contentCheck zero3
#guard contentCheck lastOnly3
#guard contentCheck crossOnly3
#guard contentCheck lowBit5
#guard contentCheck highBit4
#guard contentCheck lastDiag8
#guard formContent lastOnly3 = 1
#guard formContent crossOnly3 = 0
#guard formContent highBit4 = 3
#guard formContent lastDiag8 = 7

-- Explicit zero-output sentinels at n = 2, w = 3: pairs (1,0), (0,0).
#guard zeroScalarPairs 2 3 =
  [BitVec.ofNat 3 1, BitVec.ofNat 3 0, BitVec.ofNat 3 0, BitVec.ofNat 3 0]

-- Random-access block: reversed indices (i=1, j=0) load cell (0,1) at
-- address 1; maximum address for n = 3 is cell (2,2) at address 5.
private def randState {n w : ℕ} (Q : FormalQuadraticForm n w)
    (i j : Fin n) : RamState n w :=
  let s := ramInitState n w (packedInput Q)
  { s with pc := pcRand, ctrl := fun c => if c = rI then i.val else if c = rRowEnd then j.val else if c = rOne then 1 else s.ctrl c, data := fun _ => BitVec.ofNat w 0 }

private def randCheck {n w : ℕ} (Q : FormalQuadraticForm n w)
    (i j : Fin n) : Bool :=
  let s := randState Q i j
  let y := runStepsAt ramInstrAt 13 s
  decide (y.pc = pcRandEnd ∧ y.st = RamStatus.running ∧
    y.data dCell = coeffData Q s(i, j) ∧
    y.ctrl rAddr = triAddr n i.val j.val ∧
    loadAddrsAt ramInstrAt 13 s = [triAddr n i.val j.val] ∧
    storeAddrsAt ramInstrAt 13 s = [] ∧ y.output = [] ∧
    y.input = s.input)

private def revQ : FormalQuadraticForm 2 3 := form2 1 3 5
private def maxQ : FormalQuadraticForm 3 4 := form3 1 2 3 4 5 6

-- Random access preserves a nonempty initial output exactly (no stores,
-- no output-as-scratch), for arbitrary initial output.
private def randSentinelCheck {n w : ℕ} (Q : FormalQuadraticForm n w)
    (i j : Fin n) : Bool :=
  let s : RamState n w := { randState Q i j with output := [BitVec.ofNat w 2] }
  let y := runStepsAt ramInstrAt 13 s
  decide (y.output = [BitVec.ofNat w 2] ∧
    storeAddrsAt ramInstrAt 13 s = [] ∧
    y.data dCell = coeffData Q s(i, j))

#guard randSentinelCheck revQ f1 f0
#guard randSentinelCheck revQ f0 f1
#guard randSentinelCheck maxQ g2 g0

#guard randCheck revQ f1 f0
#guard randCheck revQ f0 f1
#guard randCheck maxQ g2 g2
#guard randCheck maxQ g0 g2
#guard randCheck maxQ g2 g0

-- Invalid operations fault explicitly: out-of-range load, shift by `w`,
-- and out-of-range store; a valid shift computes correctly.
private def faultLoadState : RamState 2 3 where
  pc := 9
  st := RamStatus.running
  data := fun _ => BitVec.ofNat 3 0
  ctrl := fun c => if c = rCursor then 99 else 0
  input := [BitVec.ofNat 3 1]
  output := []

private def faultShiftState : RamState 2 3 where
  pc := 27
  st := RamStatus.running
  data := fun _ => BitVec.ofNat 3 0
  ctrl := fun c => if c = rMid then 5 else 0
  input := []
  output := []

private def faultStoreState : RamState 2 3 where
  pc := 45
  st := RamStatus.running
  data := fun _ => BitVec.ofNat 3 0
  ctrl := fun c => if c = rAddr then 5 else 0
  input := []
  output := []

private def validShiftState : RamState 2 3 where
  pc := 27
  st := RamStatus.running
  data := fun d => if d = dX then BitVec.ofNat 3 6 else BitVec.ofNat 3 0
  ctrl := fun c => if c = rMid then 1 else 0
  input := []
  output := []

#guard decide ((stepAt ramInstrAt faultLoadState).st = RamStatus.faulted)
#guard decide ((stepAt ramInstrAt faultShiftState).st = RamStatus.faulted)
#guard decide ((stepAt ramInstrAt faultStoreState).st = RamStatus.faulted)
#guard decide ((stepAt ramInstrAt validShiftState).data dSh1 =
  BitVec.ofNat 3 3)
#guard ramInstrAt 71 = .faultI
#guard ramInstrAt 100 = .faultI

-- Shift by exactly `w` faults (data shifts); control overflow at the
-- maximal control bound and subtraction underflow fault; fetching beyond the
-- program (an invalid jump target) faults.
private def shiftExactState : RamState 2 3 where
  pc := 27
  st := RamStatus.running
  data := fun _ => BitVec.ofNat 3 0
  ctrl := fun c => if c = rMid then 3 else 0
  input := []
  output := []

private def overflowState : RamState 2 1 where
  pc := 11
  st := RamStatus.running
  data := fun _ => BitVec.ofNat 1 0
  ctrl := fun c => if c = rCursor then ctrlBound 2 1 - 1
    else if c = rOne then 1 else 0
  input := []
  output := []

private def underflowState : RamState 2 3 where
  pc := 5
  st := RamStatus.running
  data := fun _ => BitVec.ofNat 3 0
  ctrl := fun c => if c = rI then 1 else 0
  input := []
  output := []

private def badFetchState : RamState 2 3 where
  pc := 71
  st := RamStatus.running
  data := fun _ => BitVec.ofNat 3 0
  ctrl := fun _ => 0
  input := []
  output := []

#guard decide ((stepAt ramInstrAt shiftExactState).st = RamStatus.faulted)
#guard decide ((stepAt ramInstrAt overflowState).st = RamStatus.faulted)
#guard decide ((stepAt ramInstrAt underflowState).st = RamStatus.faulted)
#guard decide ((stepAt ramInstrAt badFetchState).st = RamStatus.faulted)

-- Minimal dimensions n = w = 1, zero and nonzero.
#guard contentCheck (formOne (0 : Rw 1))
#guard contentCheck (formOne (1 : Rw 1))

-- Coupled Newton on the combined program (labels ≥ 71): width-16 example
-- `t² - 3t + 2` with root `2` (the stale-derivative variant fails this).
private def newtonState16 : RamState 1 16 where
  pc := pcNewton
  st := RamStatus.running
  data := fun d =>
    if d = dAcc then BitVec.ofNat 16 1
    else if d = dCell then BitVec.ofNat 16 (2 ^ 16 - 3)
    else if d = dX then BitVec.ofNat 16 2
    else BitVec.ofNat 16 0
  ctrl := fun c =>
    if c = rM then 16
    else if c = rMid then 0
    else if c = rOne then 1
    else 0
  input := []
  output := []

#guard decide ((runStepsAt ramInstrAt2 (14 + 52 * 4) newtonState16).pc =
  pcNewtonExit ∧
  (runStepsAt ramInstrAt2 (14 + 52 * 4) newtonState16).data dSh1 =
    BitVec.ofNat 16 2 ∧
  (runStepsAt ramInstrAt2 (14 + 52 * 4) newtonState16).data dOne =
    BitVec.ofNat 16 1 ∧
  storeAddrsAt ramInstrAt2 (14 + 52 * 4) newtonState16 = [])

-- Width-1 Newton: zero rounds, initial state returned.
private def newtonState1 : RamState 1 1 where
  pc := pcNewton
  st := RamStatus.running
  data := fun d =>
    if d = dAcc then BitVec.ofNat 1 0
    else if d = dCell then BitVec.ofNat 1 1
    else if d = dX then BitVec.ofNat 1 1
    else BitVec.ofNat 1 0
  ctrl := fun c =>
    if c = rM then 1
    else if c = rMid then 0
    else if c = rOne then 1
    else 0
  input := []
  output := []

#guard decide ((runStepsAt ramInstrAt2 (14 + 52 * 0) newtonState1).data dSh1 =
  BitVec.ofNat 1 1 ∧
  (runStepsAt ramInstrAt2 (14 + 52 * 0) newtonState1).data dOne =
    BitVec.ofNat 1 1)

-- D-entry transition regression (n = w = 1, Q = X², e = 0): the cross scan
-- exhausts (the only entry is diagonal), the exhaustion edge must reset
-- `rI` to 0 exactly once, and the diagonal scan must then hit the odd
-- diagonal entry at pc 419 (before repair it jumped straight to 498).
private def dEntryState11 : RamState 1 1 where
  pc := 375
  st := RamStatus.running
  data := fun _ => BitVec.ofNat 1 0
  ctrl := fun c =>
    if c = rN then 1
    else if c = rOne then 1
    else if c = rM then 1
    else if c = rW then 1
    else 0
  input := packedInput (formOne 1)
  output := []

#guard decide ((runStepsAt ramInstrAt2 41 dEntryState11).pc = 419 ∧
  (runStepsAt ramInstrAt2 41 dEntryState11).st = RamStatus.running ∧
  (runStepsAt ramInstrAt2 41 dEntryState11).ctrl rI = 0 ∧
  (runStepsAt ramInstrAt2 41 dEntryState11).data dCell = BitVec.ofNat 1 1 ∧
  loadAddrsAt ramInstrAt2 41 dEntryState11 = [0] ∧
  storeAddrsAt ramInstrAt2 41 dEntryState11 = [])

-- Diagonal scan regressions (labels 430–480, read block at 463).
private def diagScanState (a b c : Rw 3) (e : ℕ) : RamState 2 3 where
  pc := 430
  st := RamStatus.running
  data := fun d => if d = dAcc then BitVec.ofNat 3 5 else BitVec.ofNat 3 0
  ctrl := fun x =>
    if x = rN then 2
    else if x = rOne then 1
    else if x = rE then e
    else if x = rM then 3 - e
    else if x = rW then 3
    else if x = rCursor then 123
    else 0
  input := packedInput (form2 a b c)
  output := []

-- Later-only hit: diagonal (0,0) even, (1,1) odd; loop must not reset.
#guard decide (((List.finRange 16).all (fun c =>
    decide ((diagScanState 2 0 1 0).ctrl c < ctrlBound 2 3)) = true) ∧
  (runStepsAt ramInstrAt2 41 (diagScanState 2 0 1 0)).pc = 419 ∧
  (runStepsAt ramInstrAt2 41 (diagScanState 2 0 1 0)).ctrl rI = 1 ∧
  (runStepsAt ramInstrAt2 41 (diagScanState 2 0 1 0)).data dCell =
    BitVec.ofNat 3 1 ∧
  (runStepsAt ramInstrAt2 41 (diagScanState 2 0 1 0)).data dAcc =
    BitVec.ofNat 3 5 ∧
  (runStepsAt ramInstrAt2 41 (diagScanState 2 0 1 0)).ctrl rCursor = 123 ∧
  loadAddrsAt ramInstrAt2 41 (diagScanState 2 0 1 0) = [0, 2] ∧
  storeAddrsAt ramInstrAt2 41 (diagScanState 2 0 1 0) = [])

-- Tie: both diagonal entries odd; first hit wins at index 0.
#guard decide ((runStepsAt ramInstrAt2 20 (diagScanState 1 0 1 0)).pc = 419 ∧
  (runStepsAt ramInstrAt2 20 (diagScanState 1 0 1 0)).ctrl rI = 0 ∧
  loadAddrsAt ramInstrAt2 20 (diagScanState 1 0 1 0) = [0])

-- No odd diagonal: exhausts to the reject label 498, still running.
#guard decide ((runStepsAt ramInstrAt2 45 (diagScanState 2 0 0 0)).pc = 498 ∧
  (runStepsAt ramInstrAt2 45 (diagScanState 2 0 0 0)).st =
    RamStatus.running ∧
  (runStepsAt ramInstrAt2 45 (diagScanState 2 0 0 0)).ctrl rI = 2 ∧
  loadAddrsAt ramInstrAt2 45 (diagScanState 2 0 0 0) = [0, 2] ∧
  storeAddrsAt ramInstrAt2 45 (diagScanState 2 0 0 0) = [])

-- Nonzero content shift e = 1: coefficient 2 becomes active value 1 (odd).
#guard decide ((runStepsAt ramInstrAt2 20 (diagScanState 2 0 0 1)).pc = 419 ∧
  (runStepsAt ramInstrAt2 20 (diagScanState 2 0 0 1)).data dCell =
    BitVec.ofNat 3 1 ∧
  loadAddrsAt ramInstrAt2 20 (diagScanState 2 0 0 1) = [0])

-- Diagonal copy site at 440 (the other copy site is exercised above at 463).
private def diagCopyState440 (a b c : Rw 3) (idx : ℕ) : RamState 2 3 where
  pc := 440
  st := RamStatus.running
  data := fun _ => BitVec.ofNat 3 0
  ctrl := fun x =>
    if x = rI then idx
    else if x = rN then 2
    else if x = rOne then 1
    else if x = rM then 3
    else if x = rW then 3
    else 0
  input := packedInput (form2 a b c)
  output := []

#guard decide ((runStepsAt ramInstrAt2 11 (diagCopyState440 2 0 1 1)).pc =
    451 ∧
  (runStepsAt ramInstrAt2 11 (diagCopyState440 2 0 1 1)).data dCell =
    BitVec.ofNat 3 1 ∧
  (runStepsAt ramInstrAt2 11 (diagCopyState440 2 0 1 1)).ctrl rAddr = 2 ∧
  loadAddrsAt ramInstrAt2 11 (diagCopyState440 2 0 1 1) = [2] ∧
  storeAddrsAt ramInstrAt2 11 (diagCopyState440 2 0 1 1) = [])

-- First odd cross from parameter entry 375, cross (0,1) odd hits at 412.
private def dEntryState21 (a b c : Rw 3) : RamState 2 3 where
  pc := 375
  st := RamStatus.running
  data := fun _ => BitVec.ofNat 3 0
  ctrl := fun x =>
    if x = rN then 2
    else if x = rOne then 1
    else if x = rM then 3
    else if x = rW then 3
    else 0
  input := packedInput (form2 a b c)
  output := []

#guard decide ((runStepsAt ramInstrAt2 34 (dEntryState21 0 1 0)).pc = 412 ∧
  (runStepsAt ramInstrAt2 34 (dEntryState21 0 1 0)).ctrl rI = 0 ∧
  (runStepsAt ramInstrAt2 34 (dEntryState21 0 1 0)).ctrl rRowEnd = 1 ∧
  (runStepsAt ramInstrAt2 34 (dEntryState21 0 1 0)).data dCell =
    BitVec.ofNat 3 1)

-- Diagonal content via Newton inversion, diagonal OR and relocated CTZ,
-- from the diagonal hit at 419 to the dispatch head 534.
private def diagContentState {n w : ℕ} (Q : FormalQuadraticForm n w)
    (e piv acell : ℕ) : RamState n w where
  pc := 419
  st := RamStatus.running
  data := fun d => if d = dCell then BitVec.ofNat w acell else BitVec.ofNat w 0
  ctrl := fun x =>
    if x = rN then n
    else if x = rOne then 1
    else if x = rE then e
    else if x = rM then w - e
    else if x = rW then w
    else if x = rI then piv
    else 0
  input := packedInput Q
  output := []

-- w = 4, Q = 3X² + 4Y²: pivot 0, inverse 11, d = 2, exact 4n loads.
#guard decide ((runStepsAt ramInstrAt2 384
    (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3)).pc = 534 ∧
  (runStepsAt ramInstrAt2 384 (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3)).ctrl
    rRowEnd = 2 ∧
  (runStepsAt ramInstrAt2 384 (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3)).data
    dOne = BitVec.ofNat 4 11 ∧
  (runStepsAt ramInstrAt2 384 (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3)).ctrl
    rI = 0 ∧
  (runStepsAt ramInstrAt2 384 (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3)).ctrl
    rE = 0 ∧
  loadAddrsAt ramInstrAt2 384 (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3) =
    [0, 0, 0, 0, 2, 1, 1, 0] ∧
  storeAddrsAt ramInstrAt2 384 (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3) = [])

-- w = 5, Q = 6X²: e = 1, m = 4, physical CTZ would give 5; clamp gives d = 4.
#guard decide ((runStepsAt ramInstrAt2 253
    (diagContentState (formOne (6 : Rw 5)) 1 0 3)).pc = 534 ∧
  (runStepsAt ramInstrAt2 253 (diagContentState (formOne (6 : Rw 5)) 1 0 3)).ctrl
    rRowEnd = 4 ∧
  (runStepsAt ramInstrAt2 253 (diagContentState (formOne (6 : Rw 5)) 1 0 3)).data
    dOne = BitVec.ofNat 5 11 ∧
  (runStepsAt ramInstrAt2 253 (diagContentState (formOne (6 : Rw 5)) 1 0 3)).ctrl
    rE = 1 ∧
  (runStepsAt ramInstrAt2 253 (diagContentState (formOne (6 : Rw 5)) 1 0 3)).ctrl
    rM = 4 ∧
  loadAddrsAt ramInstrAt2 253 (diagContentState (formOne (6 : Rw 5)) 1 0 3) =
    [0, 0, 0, 0] ∧
  storeAddrsAt ramInstrAt2 253 (diagContentState (formOne (6 : Rw 5)) 1 0 3) = [])

-- n = w = 1, Q = X²: d = m = 1 (zero aggregate), inverse 1.
#guard decide ((runStepsAt ramInstrAt2 149
    (diagContentState (formOne (1 : Rw 1)) 0 0 1)).pc = 534 ∧
  (runStepsAt ramInstrAt2 149 (diagContentState (formOne (1 : Rw 1)) 0 0 1)).ctrl
    rRowEnd = 1 ∧
  (runStepsAt ramInstrAt2 149 (diagContentState (formOne (1 : Rw 1)) 0 0 1)).data
    dOne = BitVec.ofNat 1 1 ∧
  loadAddrsAt ramInstrAt2 149 (diagContentState (formOne (1 : Rw 1)) 0 0 1) =
    [0, 0, 0, 0])

-- Later pivot (index 1), coincident square-target indices.
#guard decide ((runStepsAt ramInstrAt2 384
    (diagContentState (form2 (2 : Rw 3) 0 1) 0 1 1)).pc = 534 ∧
  (runStepsAt ramInstrAt2 384 (diagContentState (form2 (2 : Rw 3) 0 1) 0 1 1)).ctrl
    rRowEnd = 1 ∧
  (runStepsAt ramInstrAt2 384 (diagContentState (form2 (2 : Rw 3) 0 1) 0 1 1)).data
    dOne = BitVec.ofNat 3 1 ∧
  (runStepsAt ramInstrAt2 384 (diagContentState (form2 (2 : Rw 3) 0 1) 0 1 1)).ctrl
    rI = 1 ∧
  loadAddrsAt ramInstrAt2 384 (diagContentState (form2 (2 : Rw 3) 0 1) 0 1 1) =
    [0, 1, 1, 2, 2, 2, 2, 2])

-- Odd diagonal content d = 1.
#guard decide ((runStepsAt ramInstrAt2 384
    (diagContentState (form2 (3 : Rw 4) 0 2) 0 0 3)).pc = 534 ∧
  (runStepsAt ramInstrAt2 384 (diagContentState (form2 (3 : Rw 4) 0 2) 0 0 3)).ctrl
    rRowEnd = 1 ∧
  (runStepsAt ramInstrAt2 384 (diagContentState (form2 (3 : Rw 4) 0 2) 0 0 3)).data
    dOne = BitVec.ofNat 4 11 ∧
  loadAddrsAt ramInstrAt2 384 (diagContentState (form2 (3 : Rw 4) 0 2) 0 0 3) =
    [0, 0, 0, 0, 2, 1, 1, 0])

-- Cross term b = 2: d = 0 despite the nonzero cross entry.
#guard decide ((runStepsAt ramInstrAt2 384
    (diagContentState (form2 (3 : Rw 4) 2 4) 0 0 3)).pc = 534 ∧
  (runStepsAt ramInstrAt2 384 (diagContentState (form2 (3 : Rw 4) 2 4) 0 0 3)).ctrl
    rRowEnd = 0 ∧
  (runStepsAt ramInstrAt2 384 (diagContentState (form2 (3 : Rw 4) 2 4) 0 0 3)).data
    dOne = BitVec.ofNat 4 11 ∧
  loadAddrsAt ramInstrAt2 384 (diagContentState (form2 (3 : Rw 4) 2 4) 0 0 3) =
    [0, 0, 0, 0, 2, 1, 1, 0] ∧
  storeAddrsAt ramInstrAt2 384 (diagContentState (form2 (3 : Rw 4) 2 4) 0 0 3) = [])

-- Diagonal dispatch at 534 to the running boundary 496 (both
-- Newton outputs selected) or the reject boundary 498.

-- A: d=2 < m=4 even; min-scan finds j=1 (s=1), SMALL k=1: root inverse 1,
-- deriv inverse 11 preserved in dAcc.
#guard decide ((runStepsAt ramInstrAt2 672
    (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3)).pc = 496 ∧
  (runStepsAt ramInstrAt2 672 (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3)).ctrl
    rRowEnd = 1 ∧
  (runStepsAt ramInstrAt2 672 (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3)).ctrl
    rI = 0 ∧
  (runStepsAt ramInstrAt2 672 (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3)).ctrl
    rLo = 1 ∧
  (runStepsAt ramInstrAt2 672 (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3)).ctrl
    rDiff = 2 ∧
  (runStepsAt ramInstrAt2 672 (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3)).data
    dOne = BitVec.ofNat 4 1 ∧
  (runStepsAt ramInstrAt2 672 (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3)).data
    dAcc = BitVec.ofNat 4 11 ∧
  loadAddrsAt ramInstrAt2 672 (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3) =
    [0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 2, 1, 1, 0] ∧
  storeAddrsAt ramInstrAt2 672 (diagContentState (form2 (3 : Rw 4) 0 4) 0 0 3) = [])

-- B: d=m=4 (diagonalZero): both inverses coincide in dAcc/dOne, k=1.
#guard decide ((runStepsAt ramInstrAt2 258
    (diagContentState (formOne (6 : Rw 5)) 1 0 3)).pc = 496 ∧
  (runStepsAt ramInstrAt2 258 (diagContentState (formOne (6 : Rw 5)) 1 0 3)).ctrl
    rDiff = 1 ∧
  (runStepsAt ramInstrAt2 258 (diagContentState (formOne (6 : Rw 5)) 1 0 3)).data
    dAcc = BitVec.ofNat 5 11 ∧
  (runStepsAt ramInstrAt2 258 (diagContentState (formOne (6 : Rw 5)) 1 0 3)).data
    dOne = BitVec.ofNat 5 11 ∧
  storeAddrsAt ramInstrAt2 258 (diagContentState (formOne (6 : Rw 5)) 1 0 3) = [])

-- C: n=w=1, d=m=1 (diagonalZero).
#guard decide ((runStepsAt ramInstrAt2 154
    (diagContentState (formOne (1 : Rw 1)) 0 0 1)).pc = 496 ∧
  (runStepsAt ramInstrAt2 154 (diagContentState (formOne (1 : Rw 1)) 0 0 1)).ctrl
    rDiff = 1 ∧
  (runStepsAt ramInstrAt2 154 (diagContentState (formOne (1 : Rw 1)) 0 0 1)).data
    dAcc = BitVec.ofNat 1 1 ∧
  storeAddrsAt ramInstrAt2 154 (diagContentState (formOne (1 : Rw 1)) 0 0 1) = [])

-- D: d=1 < m=3 odd: reject at 498.
#guard decide ((runStepsAt ramInstrAt2 392
    (diagContentState (form2 (2 : Rw 3) 0 1) 0 1 1)).pc = 498 ∧
  storeAddrsAt ramInstrAt2 392 (diagContentState (form2 (2 : Rw 3) 0 1) 0 1 1) = [])

-- E: d=1 odd: reject at 498.
#guard decide ((runStepsAt ramInstrAt2 392
    (diagContentState (form2 (3 : Rw 4) 0 2) 0 0 3)).pc = 498 ∧
  storeAddrsAt ramInstrAt2 392 (diagContentState (form2 (3 : Rw 4) 0 2) 0 0 3) = [])

-- F: d=0 even; min-scan finds j=1 (s=2), SMALL k=2: root inverse 1.
#guard decide ((runStepsAt ramInstrAt2 820
    (diagContentState (form2 (3 : Rw 4) 2 4) 0 0 3)).pc = 496 ∧
  (runStepsAt ramInstrAt2 820 (diagContentState (form2 (3 : Rw 4) 2 4) 0 0 3)).ctrl
    rRowEnd = 1 ∧
  (runStepsAt ramInstrAt2 820 (diagContentState (form2 (3 : Rw 4) 2 4) 0 0 3)).ctrl
    rLo = 0 ∧
  (runStepsAt ramInstrAt2 820 (diagContentState (form2 (3 : Rw 4) 2 4) 0 0 3)).data
    dOne = BitVec.ofNat 4 1 ∧
  (runStepsAt ramInstrAt2 820 (diagContentState (form2 (3 : Rw 4) 2 4) 0 0 3)).data
    dAcc = BitVec.ofNat 4 11 ∧
  storeAddrsAt ramInstrAt2 820 (diagContentState (form2 (3 : Rw 4) 2 4) 0 0 3) = [])

-- K: w=8, d=2, s=1, k=6: NORMALIZE path with coupled Newton (tag 2);
-- root inverse 61, pivot inverse 171 preserved.
#guard decide ((runStepsAt ramInstrAt2 946
    (diagContentState (form2 (3 : Rw 8) 0 4) 0 0 3)).pc = 496 ∧
  (runStepsAt ramInstrAt2 946 (diagContentState (form2 (3 : Rw 8) 0 4) 0 0 3)).ctrl
    rRowEnd = 1 ∧
  (runStepsAt ramInstrAt2 946 (diagContentState (form2 (3 : Rw 8) 0 4) 0 0 3)).ctrl
    rI = 0 ∧
  (runStepsAt ramInstrAt2 946 (diagContentState (form2 (3 : Rw 8) 0 4) 0 0 3)).ctrl
    rLo = 1 ∧
  (runStepsAt ramInstrAt2 946 (diagContentState (form2 (3 : Rw 8) 0 4) 0 0 3)).ctrl
    rDiff = 2 ∧
  (runStepsAt ramInstrAt2 946 (diagContentState (form2 (3 : Rw 8) 0 4) 0 0 3)).data
    dOne = BitVec.ofNat 8 61 ∧
  (runStepsAt ramInstrAt2 946 (diagContentState (form2 (3 : Rw 8) 0 4) 0 0 3)).data
    dAcc = BitVec.ofNat 8 171 ∧
  storeAddrsAt ramInstrAt2 946 (diagContentState (form2 (3 : Rw 8) 0 4) 0 0 3) = [])

-- Parameter selection from label 375 (entry state with
-- zeroed scratch), covering oddCross, diagonalZero, diagonalSquare
-- (SMALL and Newton2) and both rejection shapes.

private def dEntryState {n w : ℕ} (Q : FormalQuadraticForm n w)
    (e : ℕ) : RamState n w where
  pc := 375
  st := RamStatus.running
  data := fun _ => BitVec.ofNat w 0
  ctrl := fun x =>
    if x = rN then n
    else if x = rOne then 1
    else if x = rE then e
    else if x = rM then w - e
    else if x = rW then w
    else 0
  input := packedInput Q
  output := []

-- Odd cross b = 1 (w = 3): tag 0 at 496, i = 0, j = 1, both Newton
-- outputs 5, exact loads [1, 0, 2].
#guard decide ((runStepsAt ramInstrAt2 203
    (dEntryState (form2 (1 : Rw 3) 1 1) 0)).pc = 496 ∧
  (runStepsAt ramInstrAt2 203 (dEntryState (form2 (1 : Rw 3) 1 1) 0)).ctrl
    rDiff = 0 ∧
  (runStepsAt ramInstrAt2 203 (dEntryState (form2 (1 : Rw 3) 1 1) 0)).ctrl
    rI = 0 ∧
  (runStepsAt ramInstrAt2 203 (dEntryState (form2 (1 : Rw 3) 1 1) 0)).ctrl
    rRowEnd = 1 ∧
  (runStepsAt ramInstrAt2 203 (dEntryState (form2 (1 : Rw 3) 1 1) 0)).data
    dSh1 = BitVec.ofNat 3 5 ∧
  (runStepsAt ramInstrAt2 203 (dEntryState (form2 (1 : Rw 3) 1 1) 0)).data
    dOne = BitVec.ofNat 3 5 ∧
  loadAddrsAt ramInstrAt2 203 (dEntryState (form2 (1 : Rw 3) 1 1) 0) =
    [1, 0, 2] ∧
  storeAddrsAt ramInstrAt2 203 (dEntryState (form2 (1 : Rw 3) 1 1) 0) = [])

-- Diagonal square via SMALL from 375 (w = 4, 3X² + 4Y²).
#guard decide ((runStepsAt ramInstrAt2 751
    (dEntryState (form2 (3 : Rw 4) 0 4) 0)).pc = 496 ∧
  (runStepsAt ramInstrAt2 751 (dEntryState (form2 (3 : Rw 4) 0 4) 0)).ctrl
    rDiff = 2 ∧
  (runStepsAt ramInstrAt2 751 (dEntryState (form2 (3 : Rw 4) 0 4) 0)).ctrl
    rRowEnd = 1 ∧
  (runStepsAt ramInstrAt2 751 (dEntryState (form2 (3 : Rw 4) 0 4) 0)).ctrl
    rLo = 1 ∧
  (runStepsAt ramInstrAt2 751 (dEntryState (form2 (3 : Rw 4) 0 4) 0)).data
    dOne = BitVec.ofNat 4 1 ∧
  (runStepsAt ramInstrAt2 751 (dEntryState (form2 (3 : Rw 4) 0 4) 0)).data
    dAcc = BitVec.ofNat 4 11 ∧
  loadAddrsAt ramInstrAt2 751 (dEntryState (form2 (3 : Rw 4) 0 4) 0) =
    [1, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 2, 1, 1, 0] ∧
  storeAddrsAt ramInstrAt2 751 (dEntryState (form2 (3 : Rw 4) 0 4) 0) = [])

-- Odd diagonal content rejection from 375 (w = 4, 3X² + 2Y²).
#guard decide ((runStepsAt ramInstrAt2 471
    (dEntryState (form2 (3 : Rw 4) 0 2) 0)).pc = 498 ∧
  storeAddrsAt ramInstrAt2 471 (dEntryState (form2 (3 : Rw 4) 0 2) 0) = [])

-- Diagonal zero from 375 (w = 5, 6X², e = 1).
#guard decide ((runStepsAt ramInstrAt2 299
    (dEntryState (formOne (6 : Rw 5)) 1)).pc = 496 ∧
  (runStepsAt ramInstrAt2 299 (dEntryState (formOne (6 : Rw 5)) 1)).ctrl
    rDiff = 1 ∧
  (runStepsAt ramInstrAt2 299 (dEntryState (formOne (6 : Rw 5)) 1)).data
    dAcc = BitVec.ofNat 5 11 ∧
  (runStepsAt ramInstrAt2 299 (dEntryState (formOne (6 : Rw 5)) 1)).data
    dOne = BitVec.ofNat 5 11 ∧
  loadAddrsAt ramInstrAt2 299 (dEntryState (formOne (6 : Rw 5)) 1) =
    [0, 0, 0, 0, 0] ∧
  storeAddrsAt ramInstrAt2 299 (dEntryState (formOne (6 : Rw 5)) 1) = [])

-- Diagonal square via Newton2 from 375 (w = 4, 3X² + 2XY + 4Y², d = 0).
#guard decide ((runStepsAt ramInstrAt2 899
    (dEntryState (form2 (3 : Rw 4) 2 4) 0)).pc = 496 ∧
  (runStepsAt ramInstrAt2 899 (dEntryState (form2 (3 : Rw 4) 2 4) 0)).ctrl
    rDiff = 2 ∧
  (runStepsAt ramInstrAt2 899 (dEntryState (form2 (3 : Rw 4) 2 4) 0)).ctrl
    rRowEnd = 1 ∧
  (runStepsAt ramInstrAt2 899 (dEntryState (form2 (3 : Rw 4) 2 4) 0)).ctrl
    rLo = 0 ∧
  (runStepsAt ramInstrAt2 899 (dEntryState (form2 (3 : Rw 4) 2 4) 0)).data
    dOne = BitVec.ofNat 4 1 ∧
  (runStepsAt ramInstrAt2 899 (dEntryState (form2 (3 : Rw 4) 2 4) 0)).data
    dAcc = BitVec.ofNat 4 11 ∧
  storeAddrsAt ramInstrAt2 899 (dEntryState (form2 (3 : Rw 4) 2 4) 0) = [])

-- No odd diagonal rejection from 375 (w = 3, 2X² + Y²).
#guard decide ((runStepsAt ramInstrAt2 492
    (dEntryState (form2 (2 : Rw 3) 0 1) 0)).pc = 498 ∧
  storeAddrsAt ramInstrAt2 492 (dEntryState (form2 (2 : Rw 3) 0 1) 0) = [])

-- Exhaustive linked-program differential tests:
-- every n = 2 form at widths 1, 2, 3 from `ramInitState` on the linked
-- program, single-pass monitored to the first exit. The observed result
-- is decoded from registers only and compared against `computeParamsAt`.

private def linkedStopped {n w : ℕ} (s : RamState n w) : Bool :=
  decide (s.st ≠ RamStatus.running ∨ s.pc = 496 ∨ s.pc = 498)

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

private def monitorGo {n w : ℕ} : ℕ → RamState n w → ℕ → ℕ → Bool →
    List ℕ → List ℕ →
    (Bool × RamState n w × ℕ × ℕ × Bool × List ℕ × List ℕ)
  | 0, s, steps, entries, handoff, loads, stores =>
      (linkedStopped s, s, steps, entries, handoff, loads.reverse, stores.reverse)
  | fuel + 1, s, steps, entries, handoff, loads, stores =>
      if linkedStopped s then
        (true, s, steps, entries, handoff, loads.reverse, stores.reverse)
      else
        let next := stepAt linkedInstrAt2 s
        let s' := if steps % 16 == 15 then flattenState next else next
        monitorGo fuel s' (steps + 1)
          (entries + (if s.st = RamStatus.running ∧ s.pc = 71 then 1 else 0))
          (handoff || (s.pc == pcActiveHalt && s'.pc == pcDEntry))
          (recordEvents loads (loadAddrsAt linkedInstrAt2 1 s))
          (recordEvents stores (storeAddrsAt linkedInstrAt2 1 s))

private def linkedFuel (w : ℕ) : ℕ :=
  2021 + 1018 * 2 + 506 * triangular 2 + 511 * Nat.clog 2 w

/-- Common layout validity at a parameter exit: running status,
documented constant registers, bounded controls and canonical (in-range)
payload encodings. Malformed layouts are rejected here, never conflated
with legitimate rejection at 498. -/
private def layoutCommonOk {n w : ℕ} (y : RamState n w) : Bool :=
  decide (y.st = RamStatus.running) &&
  decide (y.ctrl rN = n) && decide (y.ctrl rW = w) &&
  decide (y.ctrl rOne = 1) && decide (y.ctrl rE ≤ w) &&
  decide (y.data dZero = BitVec.ofNat w 0) &&
  ((List.finRange 16).all (fun c => decide (y.ctrl c < ctrlBound n w))) &&
  decide ((y.data dOne).toNat < 2 ^ (w - y.ctrl rE)) &&
  decide ((y.data dAcc).toNat < 2 ^ (w - y.ctrl rE)) &&
  decide ((y.data dSh1).toNat < 2 ^ (w - y.ctrl rE))

/-- Register-only decoder for the parameter exit layout, returning
`(valid, payload)`: `valid` is false for every malformed layout (wrong
status/PC, bad tag, out-of-range index, non-canonical payload, pre-498
state), while `none` with `valid = true` is exactly legitimate rejection
at a running 498. It reads only machine registers and dimensions; the
observed content is `rE` itself. -/
private def decodeFull {n w : ℕ} (y : RamState n w) :
    Bool × Option (CandidateBranch n (w - y.ctrl rE)) :=
  if y.pc = 498 then
    (layoutCommonOk y, none)
  else if y.pc = 496 then
    if hI : y.ctrl rI < n then
      match y.ctrl rDiff with
      | 0 => if hR : y.ctrl rRowEnd < n then
          (layoutCommonOk y, some (.oddCross ⟨y.ctrl rI, hI⟩ ⟨y.ctrl rRowEnd, hR⟩
            ((y.data dSh1).toNat : Rw (w - y.ctrl rE))
            ((y.data dOne).toNat : Rw (w - y.ctrl rE))))
        else (false, none)
      | 1 => (layoutCommonOk y && decide (y.ctrl rRowEnd = w - y.ctrl rE),
          some (.diagonalZero ⟨y.ctrl rI, hI⟩
            ((y.data dOne).toNat : Rw (w - y.ctrl rE))))
      | 2 => if hR : y.ctrl rRowEnd < n then
          if hle : y.ctrl rLo + y.ctrl rLo ≤ w - y.ctrl rE then
            (layoutCommonOk y &&
              decide ((y.data dOne).toNat <
                2 ^ ((w - y.ctrl rE) - (y.ctrl rLo + y.ctrl rLo))),
            some (.diagonalSquare ⟨y.ctrl rI, hI⟩ ⟨y.ctrl rRowEnd, hR⟩
              ((y.data dAcc).toNat : Rw (w - y.ctrl rE)) (y.ctrl rLo) hle
              ((y.data dOne).toNat :
                Rw ((w - y.ctrl rE) - (y.ctrl rLo + y.ctrl rLo)))))
          else (false, none)
        else (false, none)
      | _ => (false, none)
    else (false, none)
  else (false, none)

private def branchEq {n m : ℕ} (x y : CandidateBranch n m) : Bool :=
  match x, y with
  | .oddCross i j t u, .oddCross i' j' t' u' =>
      decide (i = i') && decide (j = j') && decide (t = t') && decide (u = u')
  | .diagonalZero i a, .diagonalZero i' a' =>
      decide (i = i') && decide (a = a')
  | .diagonalSquare i j a s _ r, .diagonalSquare i' j' a' s' _ r' =>
      decide (i = i') && decide (j = j') && decide (a = a') &&
      decide (s = s') && decide (r.val = r'.val)
  | _, _ => false

private def branchOptionEq {n m : ℕ} (x y : Option (CandidateBranch n m)) :
    Bool :=
  match x, y with
  | none, none => true
  | some a, some b => branchEq a b
  | _, _ => false

/-- Validate one monitored linked run against the reference parameters:
malformed layouts (`decodeFull` invalid, or 498 for expected success,
or 496 for expected rejection) always fail. -/
private def linkedValidate {w : ℕ} (Q : FormalQuadraticForm 2 w)
    (res : Bool × RamState 2 w × ℕ × ℕ × Bool × List ℕ × List ℕ) : Bool :=
  let ok := res.1
  let y := res.2.1
  let steps := res.2.2.1
  let entries := res.2.2.2.1
  let handoff := res.2.2.2.2.1
  let loads := res.2.2.2.2.2.1
  let stores := res.2.2.2.2.2.2
  let dec := decodeFull y
  let entriesOk : Bool := match dec.2 with
    | none => entries ≤ 1
    | some (.oddCross _ _ _ _) => entries == 1
    | some (.diagonalZero _ _) => entries == 1
    | some (.diagonalSquare _ _ _ s0 _ _) =>
        entries == (if (w - y.ctrl rE) - (s0 + s0) < 3 then 1 else 2)
  let decodeOk : Bool :=
    if hE : y.ctrl rE = formContent Q then
      branchOptionEq (hE ▸ dec.2)
        (computeParamsAt Q (formContent Q) (formContent_le_width Q))
    else false
  ok &&
  decide (y.input = packedInput Q) &&
  ((List.finRange 16).all (fun c => decide (y.ctrl c < ctrlBound 2 w))) &&
  if decide (y.st = RamStatus.exitZero) then
    !handoff && entries == 0 &&
    decide (y.ctrl rE = w) && decide (formContent Q = w) &&
    decide (y.pc = pcZeroDone) &&
    decide (y.output = zeroScalarPairs 2 w) &&
    decide (stores = List.range (2 * 2)) &&
    decide (loads = List.range (triangular 2)) &&
    decide (steps ≤ boundOf 2 w)
  else
    decide (y.st = RamStatus.running) && handoff &&
    dec.1 &&
    decide (stores = []) &&
    decide (loads.take (triangular 2) = List.range (triangular 2)) &&
    decide (loads.length ≤ triangular 2 + (triangular 2 + 100 * 2)) &&
    decide (steps ≤ linkedFuel w) &&
    entriesOk && decodeOk

private def linkedCheck2 (w : ℕ) (a b c : Rw w) : Bool :=
  linkedValidate (form2 a b c)
    (monitorGo (linkedFuel w) (ramInitState 2 w (packedInput (form2 a b c)))
      0 0 false [] [])

-- Negative decoder tests: mutated terminal layouts must be rejected as
-- malformed, never conflated with legitimate rejection or success.
private def resNone3 :=
  monitorGo (linkedFuel 3) (ramInitState 2 3 (packedInput (form2 (2 : Rw 3) 0 1)))
    0 0 false [] []

private def resSome2 :=
  monitorGo (linkedFuel 2) (ramInitState 2 2 (packedInput (form2 (0 : Rw 2) 0 1)))
    0 0 false [] []

private def resSome3 :=
  monitorGo (linkedFuel 3) (ramInitState 2 3 (packedInput (form2 (2 : Rw 3) 0 2)))
    0 0 false [] []

#guard decide (resNone3.2.1.pc = 498)
#guard decide (resSome2.2.1.pc = 496)
#guard decide (resSome3.2.1.pc = 496)
#guard !(linkedValidate (form2 (2 : Rw 3) 0 1)
  (true, { resNone3.2.1 with pc := 496 }, resNone3.2.2.1, resNone3.2.2.2.1,
    resNone3.2.2.2.2.1, resNone3.2.2.2.2.2.1, resNone3.2.2.2.2.2.2))
#guard !(linkedValidate (form2 (0 : Rw 2) 0 1)
  (true, { resSome2.2.1 with pc := 498 }, resSome2.2.2.1, resSome2.2.2.2.1,
    resSome2.2.2.2.2.1, resSome2.2.2.2.2.2.1, resSome2.2.2.2.2.2.2))
#guard !(linkedValidate (form2 (0 : Rw 2) 0 1)
  (true, { resSome2.2.1 with ctrl := Function.update resSome2.2.1.ctrl rDiff 3 },
    resSome2.2.2.1, resSome2.2.2.2.1, resSome2.2.2.2.2.1,
    resSome2.2.2.2.2.2.1, resSome2.2.2.2.2.2.2))
#guard !(linkedValidate (form2 (0 : Rw 2) 0 1)
  (true, { resSome2.2.1 with ctrl := Function.update resSome2.2.1.ctrl rI 2 },
    resSome2.2.2.1, resSome2.2.2.2.1, resSome2.2.2.2.2.1,
    resSome2.2.2.2.2.2.1, resSome2.2.2.2.2.2.2))
#guard !(linkedValidate (form2 (2 : Rw 3) 0 2)
  (true, { resSome3.2.1 with data := Function.update resSome3.2.1.data dOne (BitVec.ofNat 3 4) },
    resSome3.2.2.1, resSome3.2.2.2.1, resSome3.2.2.2.2.1,
    resSome3.2.2.2.2.2.1, resSome3.2.2.2.2.2.2))

private def triples2 (w : ℕ) : List (Rw w × Rw w × Rw w) :=
  (valueList w).flatMap fun a => (valueList w).flatMap fun b =>
    (valueList w).map fun c => (a, b, c)

private def countZeros (w : ℕ) : ℕ :=
  (triples2 w).countP (fun ⟨a, b, c⟩ => decide (formContent (form2 a b c) = w))

-- Exhaustion totals: 8 + 64 + 512 = 584 forms, 3 of them zero.
#guard (triples2 1).length + (triples2 2).length + (triples2 3).length = 584
#guard countZeros 1 + countZeros 2 + countZeros 3 = 3
#guard (triples2 1).all fun ⟨a, b, c⟩ => linkedCheck2 1 a b c
#guard (triples2 2).all fun ⟨a, b, c⟩ => linkedCheck2 2 a b c
#guard (triples2 3).all fun ⟨a, b, c⟩ => linkedCheck2 3 a b c



end RamRegression
