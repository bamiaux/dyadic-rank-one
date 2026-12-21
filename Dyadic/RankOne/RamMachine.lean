module

public import Dyadic.RankOne.GlobalContentExecution
import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-!
# Concrete word-RAM machine

One uniform, executable, first-order machine. The program text is a fixed
finite function `ℕ → Instr` (see `RamProgram.lean`), independent of `n`, `w`
and the input. A machine state has:

- a finite program counter `pc : ℕ` (a static label; all programs below keep
  it below a fixed literal bound, and fetching beyond the program faults);
- eight data registers `Fin 8 → BitVec w`, each exactly `w` bits;
- sixteen control registers `Fin 16 → ℕ`, each a bounded control word:
  the invariant is `< ctrlBound n w = 2 ^ (2 * Nat.clog 2 (n + w + 2) + 2)`,
  an `O(log (n + w))`-bit word. `n` and `w` themselves live in control
  registers. Control arithmetic that would leave the bound faults, as does
  truncated subtraction; the certified program never faults.
- an immutable input memory `List (BitVec w)` (packed coefficients, read-only)
  and a write-only output memory `List (BitVec w)` (append/set by address,
  never read back). Input and output are excluded from the auxiliary-word
  footprint. The writable footprint is `8` data registers, `16` control
  registers and the program counter: 25 words.

Trusted primitives are exactly the instruction semantics below: bounded
`w`-bit data operations (OR, shifts with shift amount `< w`, equality,
constant load), bounded control arithmetic (`+`, truncated `-`, low-word
`*` with overflow fault, logical shift right, comparisons), one input load,
one output store, jumps, and halts. There is no CTZ, valuation, inversion,
square-root, variable-precision or triangular-index primitive. Every
instruction execution costs exactly one step in `runStepsAt`; there are no
runtime fuel counters or charge fields in the state. Load-address lists
below are post-hoc proof analysis of a trace and never influence transitions.
-/

/-- Bound for control words: with `c = Nat.clog 2 (n + w + 2)` the second
component is `2 ^ (2c + 2) = 4 * (2 ^ c) ^ 2`, enough for `n`, `w`, addresses,
triangular products and one-past-the-end cursors. The maximum with `8192`
gives every control word at least 13 bits, enough to encode the program
counter and status jointly (see `ramControlWord` below) even at `n = w = 1`,
where the bare formula would give only 6 bits and could not name all
71 content labels; 13 bits also accommodate the longer parameter program
(fewer than 2048 labels). -/
def ctrlBound (n w : ℕ) : ℕ :=
  max 8192 (2 ^ (2 * Nat.clog 2 (n + w + 2) + 2))

theorem ctrlBound_pos (n w : ℕ) : 0 < ctrlBound n w :=
  lt_of_lt_of_le (Nat.two_pow_pos _) (le_max_right _ _)

theorem le_512_ctrlBound (n w : ℕ) : 512 ≤ ctrlBound n w :=
  le_trans (by decide) (le_max_left _ _)

theorem le_4096_ctrlBound (n w : ℕ) : 4096 ≤ ctrlBound n w :=
  le_trans (by decide) (le_max_left _ _)

theorem le_8192_ctrlBound (n w : ℕ) : 8192 ≤ ctrlBound n w :=
  le_max_left _ _

theorem pow_le_ctrlBound (n w : ℕ) :
    2 ^ (2 * Nat.clog 2 (n + w + 2) + 2) ≤ ctrlBound n w :=
  le_max_right _ _

theorem four_sq_le_ctrlBound (n w : ℕ) :
    4 * (2 ^ Nat.clog 2 (n + w + 2)) ^ 2 ≤ ctrlBound n w := by
  have e : (2 : ℕ) ^ (2 * Nat.clog 2 (n + w + 2) + 2) =
      4 * (2 ^ Nat.clog 2 (n + w + 2)) ^ 2 := by
    rw [pow_add, ← pow_mul, Nat.mul_comm (Nat.clog 2 (n + w + 2)) 2]
    ring
  rw [← e]
  exact pow_le_ctrlBound n w

theorem le_two_pow_clog_add_two (n w : ℕ) :
    n + w + 2 ≤ 2 ^ Nat.clog 2 (n + w + 2) :=
  Nat.le_pow_clog (by decide) _

theorem sq_le_ctrlBound (n w : ℕ) : (n + w + 2) ^ 2 < ctrlBound n w := by
  have h1 : n + w + 2 ≤ 2 ^ Nat.clog 2 (n + w + 2) :=
    le_two_pow_clog_add_two n w
  have h2 : (n + w + 2) ^ 2 ≤ (2 ^ Nat.clog 2 (n + w + 2)) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have hpos : 0 < (2 ^ Nat.clog 2 (n + w + 2)) ^ 2 :=
    pow_pos (Nat.two_pow_pos _) _
  have h3 : (2 ^ Nat.clog 2 (n + w + 2)) ^ 2 <
      2 ^ (2 * Nat.clog 2 (n + w + 2) + 2) := by
    have e : (2 : ℕ) ^ (2 * Nat.clog 2 (n + w + 2) + 2) =
        4 * (2 ^ Nat.clog 2 (n + w + 2)) ^ 2 := by
      rw [pow_add, ← pow_mul, Nat.mul_comm (Nat.clog 2 (n + w + 2)) 2]
      ring
    rw [e]
    omega
  exact h2.trans_lt (lt_of_lt_of_le h3 (pow_le_ctrlBound n w))

theorem le_sq_add_two (n w : ℕ) : n + w + 2 ≤ (n + w + 2) ^ 2 := by
  conv_lhs => rw [← Nat.mul_one (n + w + 2)]
  rw [pow_two]
  exact Nat.mul_le_mul_left _ (by omega)

theorem lt_ctrlBound_of_le_sq {n w x : ℕ} (h : x ≤ (n + w + 2) ^ 2) :
    x < ctrlBound n w :=
  h.trans_lt (sq_le_ctrlBound n w)

theorem n_lt_ctrlBound (n w : ℕ) : n < ctrlBound n w :=
  lt_ctrlBound_of_le_sq (by have := le_sq_add_two n w; omega)

theorem w_lt_ctrlBound (n w : ℕ) : w < ctrlBound n w :=
  lt_ctrlBound_of_le_sq (by have := le_sq_add_two n w; omega)

theorem one_lt_ctrlBound (n w : ℕ) : 1 < ctrlBound n w :=
  lt_ctrlBound_of_le_sq (by have := le_sq_add_two n w; omega)

theorem two_lt_ctrlBound (n w : ℕ) : 2 < ctrlBound n w :=
  lt_ctrlBound_of_le_sq (by have := le_sq_add_two n w; omega)

/-- The uniform first-order instruction set. Register operands are indices
into the fixed finite banks; jump targets are static program labels. -/
inductive Instr where
  /-- `data[d] := input[ctrl[ca]]`, fault if the address is out of range. -/
  | loadD (d : Fin 8) (ca : Fin 16)
  /-- `output[ctrl[ca]] := data[ds]`; the address must be within the current
  output length or exactly prog its end (append), else fault. -/
  | storeD (ca : Fin 16) (ds : Fin 8)
  /-- `data[dd] := data[dd] ||| data[ds]` (bitwise OR on `w`-bit words). -/
  | orD (dd ds : Fin 8)
  /-- `data[dd] := data[ds]`. -/
  | movD (dd ds : Fin 8)
  /-- `data[dd] := data[d1] + data[d2]` (wraparound `w`-bit add). -/
  | addD (dd d1 d2 : Fin 8)
  /-- `data[dd] := data[d1] - data[d2]` (wraparound `w`-bit subtract). -/
  | subD (dd d1 d2 : Fin 8)
  /-- `data[dd] := data[d1] * data[d2]` (wraparound `w`-bit multiply). -/
  | mulD (dd d1 d2 : Fin 8)
  /-- `data[dd] := data[d1] &&& data[d2]` (bitwise AND on `w`-bit words). -/
  | andD (dd d1 d2 : Fin 8)
  /-- `data[dd] := data[ds] >>> ctrl[cs]`, fault if the shift is `≥ w`. -/
  | shrD (dd ds : Fin 8) (cs : Fin 16)
  /-- `data[dd] := data[ds] <<< ctrl[cs]`, fault if the shift is `≥ w`. -/
  | shlD (dd ds : Fin 8) (cs : Fin 16)
  /-- `ctrl[cd] := if data[d1] = data[d2] then 1 else 0`. -/
  | eqD (cd : Fin 16) (d1 d2 : Fin 8)
  /-- `data[dd] := BitVec.ofNat w k` (small literal, reduced modulo `2^w`). -/
  | constD (dd : Fin 8) (k : ℕ)
  /-- `ctrl[cd] := k`, fault if `k` is not below the control bound. -/
  | constC (cd : Fin 16) (k : ℕ)
  /-- `ctrl[cd] := ctrl[cs]`. -/
  | movC (cd cs : Fin 16)
  /-- `ctrl[cd] := ctrl[ca] + ctrl[cb]`, fault on reaching the bound. -/
  | addC (cd ca cb : Fin 16)
  /-- `ctrl[cd] := ctrl[ca] - ctrl[cb]`, fault if `ctrl[cb] > ctrl[ca]`. -/
  | subC (cd ca cb : Fin 16)
  /-- Low-word multiply `ctrl[cd] := ctrl[ca] * ctrl[cb]`, fault on overflow. -/
  | mulC (cd ca cb : Fin 16)
  /-- `ctrl[cd] := ctrl[ca] >>> ctrl[cb]` (logical shift right). -/
  | shrC (cd ca cb : Fin 16)
  /-- `ctrl[cd] := if ctrl[ca] < ctrl[cb] then 1 else 0`. -/
  | cmpLTC (cd ca cb : Fin 16)
  /-- `ctrl[cd] := if ctrl[ca] = ctrl[cb] then 1 else 0`. -/
  | cmpEQC (cd ca cb : Fin 16)
  /-- Unconditional jump to a static label. -/
  | jump (t : ℕ)
  /-- Jump to a static label if `ctrl[c] ≠ 0`, else fall through. -/
  | jumpIfC (c : Fin 16) (t : ℕ)
  /-- Successful zero-form exit. -/
  | haltZ
  /-- Successful active-width handoff exit. -/
  | haltA
  /-- Explicit fault (also the fetch result beyond the program). -/
  | faultI
  deriving DecidableEq, Repr

inductive RamStatus where
  | running
  | faulted
  | exitZero
  | exitActive
  deriving DecidableEq, Repr

/-- Machine state. The input memory is immutable after initialization; the
output memory is write-only. Ghost proof data (load histories, written sets)
is not part of the state. -/
structure RamState (n w : ℕ) where
  pc : ℕ
  st : RamStatus
  data : Fin 8 → BitVec w
  ctrl : Fin 16 → ℕ
  input : List (BitVec w)
  output : List (BitVec w)

/-- Writable auxiliary footprint in words: 8 data registers, 16 control
registers, and the program counter. Input and output storage is excluded. -/
def ramAuxWords : ℕ := 8 + 16 + 1

theorem ramAuxWords_eq_25 : ramAuxWords = 25 := by
  norm_num [ramAuxWords]

/-- Every control register holds a bounded control word. -/
def CtrlBounded {n w : ℕ} (s : RamState n w) : Prop :=
  ∀ c, s.ctrl c < ctrlBound n w

def ramFaultedState {n w : ℕ} (s : RamState n w) : RamState n w :=
  { s with st := RamStatus.faulted }

def ramNextPc {n w : ℕ} (s : RamState n w) : RamState n w :=
  { s with pc := s.pc + 1 }

@[simp] theorem ramNextPc_pc {n w : ℕ} (s : RamState n w) :
    (ramNextPc s).pc = s.pc + 1 := rfl
@[simp] theorem ramNextPc_st {n w : ℕ} (s : RamState n w) :
    (ramNextPc s).st = s.st := rfl
@[simp] theorem ramNextPc_data {n w : ℕ} (s : RamState n w) :
    (ramNextPc s).data = s.data := rfl
@[simp] theorem ramNextPc_ctrl {n w : ℕ} (s : RamState n w) :
    (ramNextPc s).ctrl = s.ctrl := rfl
@[simp] theorem ramNextPc_input {n w : ℕ} (s : RamState n w) :
    (ramNextPc s).input = s.input := rfl
@[simp] theorem ramNextPc_output {n w : ℕ} (s : RamState n w) :
    (ramNextPc s).output = s.output := rfl
@[simp] theorem ramFaultedState_st {n w : ℕ} (s : RamState n w) :
    (ramFaultedState s).st = RamStatus.faulted := rfl
@[simp] theorem ramFaultedState_ctrl {n w : ℕ} (s : RamState n w) :
    (ramFaultedState s).ctrl = s.ctrl := rfl
@[simp] theorem ramFaultedState_data {n w : ℕ} (s : RamState n w) :
    (ramFaultedState s).data = s.data := rfl
@[simp] theorem ramFaultedState_pc {n w : ℕ} (s : RamState n w) :
    (ramFaultedState s).pc = s.pc := rfl
@[simp] theorem ramFaultedState_input {n w : ℕ} (s : RamState n w) :
    (ramFaultedState s).input = s.input := rfl
@[simp] theorem ramFaultedState_output {n w : ℕ} (s : RamState n w) :
    (ramFaultedState s).output = s.output := rfl

/-- One deterministic machine step for fetching from program `prog`. A halted
or faulted state is stuck. All other instructions advance `pc` by one unless
they jump. Faults are explicit status transitions, never partial updates. -/
def stepAt {n w : ℕ} (prog : ℕ → Instr) (s : RamState n w) : RamState n w :=
  if s.st = RamStatus.running then
    match prog s.pc with
    | .loadD d ca =>
        (if h : s.ctrl ca < s.input.length then
          { ramNextPc s with data := Function.update s.data d (s.input[s.ctrl ca]'h) }
        else ramFaultedState s)
    | .storeD ca ds =>
        let a := s.ctrl ca
        if a < s.output.length then
          { ramNextPc s with output := s.output.set a (s.data ds) }
        else if a = s.output.length then
          { ramNextPc s with output := s.output ++ [s.data ds] }
        else ramFaultedState s
    | .orD dd ds =>
        { ramNextPc s with data := Function.update s.data dd (s.data dd ||| s.data ds) }
    | .movD dd ds =>
        { ramNextPc s with data := Function.update s.data dd (s.data ds) }
    | .addD dd d1 d2 =>
        { ramNextPc s with data := Function.update s.data dd (s.data d1 + s.data d2) }
    | .subD dd d1 d2 =>
        { ramNextPc s with data := Function.update s.data dd (s.data d1 - s.data d2) }
    | .mulD dd d1 d2 =>
        { ramNextPc s with data := Function.update s.data dd (s.data d1 * s.data d2) }
    | .andD dd d1 d2 =>
        { ramNextPc s with data := Function.update s.data dd (s.data d1 &&& s.data d2) }
    | .shrD dd ds cs =>
        if s.ctrl cs < w then
          { ramNextPc s with data := Function.update s.data dd (s.data ds >>> s.ctrl cs) }
        else ramFaultedState s
    | .shlD dd ds cs =>
        if s.ctrl cs < w then
          { ramNextPc s with data := Function.update s.data dd (s.data ds <<< s.ctrl cs) }
        else ramFaultedState s
    | .eqD cd d1 d2 =>
        { ramNextPc s with ctrl := Function.update s.ctrl cd (if s.data d1 = s.data d2 then 1 else 0) }
    | .constD dd k =>
        { ramNextPc s with data := Function.update s.data dd (BitVec.ofNat w k) }
    | .constC cd k =>
        if k < ctrlBound n w then
          { ramNextPc s with ctrl := Function.update s.ctrl cd k }
        else ramFaultedState s
    | .movC cd cs =>
        { ramNextPc s with ctrl := Function.update s.ctrl cd (s.ctrl cs) }
    | .addC cd ca cb =>
        let v := s.ctrl ca + s.ctrl cb
        if v < ctrlBound n w then
          { ramNextPc s with ctrl := Function.update s.ctrl cd v }
        else ramFaultedState s
    | .subC cd ca cb =>
        if s.ctrl cb ≤ s.ctrl ca then
          { ramNextPc s with ctrl := Function.update s.ctrl cd (s.ctrl ca - s.ctrl cb) }
        else ramFaultedState s
    | .mulC cd ca cb =>
        let v := s.ctrl ca * s.ctrl cb
        if v < ctrlBound n w then
          { ramNextPc s with ctrl := Function.update s.ctrl cd v }
        else ramFaultedState s
    | .shrC cd ca cb =>
        { ramNextPc s with ctrl := Function.update s.ctrl cd (s.ctrl ca >>> s.ctrl cb) }
    | .cmpLTC cd ca cb =>
        { ramNextPc s with ctrl := Function.update s.ctrl cd (if s.ctrl ca < s.ctrl cb then 1 else 0) }
    | .cmpEQC cd ca cb =>
        { ramNextPc s with ctrl := Function.update s.ctrl cd (if s.ctrl ca = s.ctrl cb then 1 else 0) }
    | .jump t => { s with pc := t }
    | .jumpIfC c t =>
        if s.ctrl c ≠ 0 then { s with pc := t } else ramNextPc s
    | .haltZ => { s with st := RamStatus.exitZero }
    | .haltA => { s with st := RamStatus.exitActive }
    | .faultI => ramFaultedState s
  else s

/-- `runStepsAt prog k s` is the state after exactly `k` machine steps. This is
the actual transition semantics; fuel here is only the trace length being
analyzed by a proof, never a runtime counter. -/
def runStepsAt {n w : ℕ} (prog : ℕ → Instr) : ℕ → RamState n w → RamState n w
  | 0, s => s
  | k + 1, s => runStepsAt prog k (stepAt prog s)

theorem runStepsAt_zero {n w : ℕ} (prog : ℕ → Instr) (s : RamState n w) :
    runStepsAt prog 0 s = s := rfl

theorem runStepsAt_succ {n w : ℕ} (prog : ℕ → Instr) (k : ℕ) (s : RamState n w) :
    runStepsAt prog (k + 1) s = runStepsAt prog k (stepAt prog s) := rfl

/-- Sequencing: traces compose by adding their lengths. -/
theorem runStepsAt_add {n w : ℕ} (prog : ℕ → Instr) (a b : ℕ) (s : RamState n w) :
    runStepsAt prog (a + b) s = runStepsAt prog b (runStepsAt prog a s) := by
  induction a generalizing s with
  | zero => simp [runStepsAt]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 from by omega, runStepsAt_succ,
        runStepsAt_succ, ih]

theorem runStepsAt_succ' {n w : ℕ} (prog : ℕ → Instr) (k : ℕ)
    (s : RamState n w) :
    runStepsAt prog (k + 1) s = stepAt prog (runStepsAt prog k s) :=
  runStepsAt_add prog k 1 s

theorem stepAt_of_not_running {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    (h : s.st ≠ RamStatus.running) : stepAt prog s = s := by
  unfold stepAt
  rw [ite_eq_right h]

theorem runStepsAt_of_not_running {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    (h : s.st ≠ RamStatus.running) (k : ℕ) : runStepsAt prog k s = s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      rw [runStepsAt_succ, stepAt_of_not_running h]
      exact ih h

/-- Program-counter bound: the uniform program assigns labels `0, …, 70`
only. `PcBounded` below and the fetch lemma in `RamProgram.lean` tie this
constant to actual program safety: every jump target is `< ramProgLen`, and
fetching at or beyond it yields the fault instruction. -/
def ramProgLen : ℕ := 71

/-- The program counter stays within the program text. -/
def PcBounded {n w : ℕ} (s : RamState n w) : Prop :=
  s.pc < ramProgLen

/-- Two-bit status code for the joint PC/status control word. -/
def statusCode : RamStatus → ℕ
  | .running => 0
  | .faulted => 1
  | .exitZero => 2
  | .exitActive => 3

theorem statusCode_le (st : RamStatus) : statusCode st ≤ 3 := by
  cases st <;> decide

/-- Joint encoding of program counter and status in one control word:
`pc * 4 + statusCode`. With `pc < 71` this is at most `283 < 512`, so it
fits the minimum 9-bit control width. -/
def ramControlWord {n w : ℕ} (s : RamState n w) : ℕ :=
  s.pc * 4 + statusCode s.st

theorem ramControlWord_lt_ctrlBound {n w : ℕ} {s : RamState n w}
    (hpc : PcBounded s) : ramControlWord s < ctrlBound n w := by
  have hcode := statusCode_le s.st
  have h512 := le_512_ctrlBound n w
  have h71 : ramProgLen = 71 := rfl
  unfold ramControlWord PcBounded at *
  omega

/-- Storage certificate for one machine state: bounded control registers,
bounded program counter, and the joint PC/status word within bound. Data
registers are `w`-bit words by type. -/
def RamStorageBounded {n w : ℕ} (s : RamState n w) : Prop :=
  CtrlBounded s ∧ PcBounded s ∧ ramControlWord s < ctrlBound n w

theorem ramStorageBounded_of {n w : ℕ} {s : RamState n w}
    (h1 : CtrlBounded s) (h2 : PcBounded s) : RamStorageBounded s :=
  ⟨h1, h2, ramControlWord_lt_ctrlBound h2⟩

/-- The input memory is unchanged by every transition. -/
theorem stepAt_input {n w : ℕ} (prog : ℕ → Instr) (s : RamState n w) :
    (stepAt prog s).input = s.input := by
  unfold stepAt
  by_cases hrun : s.st = RamStatus.running
  · rw [ite_eq_left hrun]
    cases h : prog s.pc <;> dsimp only <;> (try split_ifs) <;> simp
  · rw [ite_eq_right hrun]

theorem runStepsAt_input {n w : ℕ} (prog : ℕ → Instr) (k : ℕ) (s : RamState n w) :
    (runStepsAt prog k s).input = s.input := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      rw [runStepsAt_succ, ih, stepAt_input]

/-- Post-hoc trace analysis: the input addresses loaded by the next `k`
steps, in execution order. This is a function of the run for proof purposes
only; the machine itself stores no history. -/
def loadAddrsAt {n w : ℕ} (prog : ℕ → Instr) : ℕ → RamState n w → List ℕ
  | 0, _ => []
  | k + 1, s =>
      (if s.st = RamStatus.running then
        (match prog s.pc with
        | .loadD _ ca => [s.ctrl ca]
        | _ => [])
       else []) ++ loadAddrsAt prog k (stepAt prog s)

theorem loadAddrsAt_succ {n w : ℕ} (prog : ℕ → Instr) (k : ℕ) (s : RamState n w) :
    loadAddrsAt prog (k + 1) s =
      (if s.st = RamStatus.running then
        (match prog s.pc with | .loadD _ ca => [s.ctrl ca] | _ => [])
       else []) ++ loadAddrsAt prog k (stepAt prog s) := rfl

theorem loadAddrsAt_add {n w : ℕ} (prog : ℕ → Instr) (a b : ℕ) (s : RamState n w) :
    loadAddrsAt prog (a + b) s =
      loadAddrsAt prog a s ++ loadAddrsAt prog b (runStepsAt prog a s) := by
  induction a generalizing s with
  | zero => simp [loadAddrsAt, runStepsAt]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 from by omega, loadAddrsAt_succ,
        loadAddrsAt_succ, runStepsAt_succ, ih]
      simp [List.append_assoc]

/-- All control registers stay bounded along a run: non-faulting control
updates check the bound (or produce `0`/`1`, or a right shift of a bounded
word), and faulting updates change no register. -/
theorem stepAt_ctrlBounded {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    (hs : CtrlBounded s) (hrun : s.st = RamStatus.running) :
    CtrlBounded (stepAt prog s) := by
  intro c
  have h1 : (1 : ℕ) < ctrlBound n w := one_lt_ctrlBound n w
  have hsub : ∀ a b : Fin 16, s.ctrl a - s.ctrl b < ctrlBound n w :=
    fun a b => (Nat.sub_le _ _).trans_lt (hs a)
  have hshr : ∀ a b : Fin 16, (s.ctrl a >>> s.ctrl b) < ctrlBound n w :=
    fun a b => (Nat.shiftRight_le _ _).trans_lt (hs a)
  unfold stepAt
  rw [ite_eq_left hrun]
  cases h : prog s.pc <;> simp <;> (try rw [Function.update_apply]) <;>
    (try split_ifs) <;> (try simp) <;> (try rw [Function.update_apply]) <;>
    (try split_ifs) <;>
    first
      | exact hs c
      | assumption
      | omega
      | exact hsub _ _
      | exact hshr _ _
      | exact hs _


/-- Step lemma for a load whose address is in range. -/
theorem stepAt_loadD {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {d : Fin 8} {ca : Fin 16} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .loadD d ca) (haddr : s.ctrl ca < s.input.length) :
    stepAt prog s =
      { s with pc := s.pc + 1, data := Function.update s.data d (s.input[s.ctrl ca]'haddr) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]; rw [dite_eq_left haddr]
  rfl

/-- Step lemma for a store at the append position. -/
theorem stepAt_storeD_append {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {ca : Fin 16} {ds : Fin 8} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .storeD ca ds)
    (haddr : s.ctrl ca = s.output.length) :
    stepAt prog s =
      { s with pc := s.pc + 1, output := s.output ++ [s.data ds] } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]
  have hnot : ¬ s.ctrl ca < s.output.length := by omega
  rw [ite_eq_right hnot, ite_eq_left haddr]
  rfl

theorem stepAt_orD {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {dd ds : Fin 8} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .orD dd ds) :
    stepAt prog s =
      { s with pc := s.pc + 1, data := Function.update s.data dd (s.data dd ||| s.data ds) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]
  rfl

theorem stepAt_addD {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {dd d1 d2 : Fin 8} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .addD dd d1 d2) :
    stepAt prog s =
      { s with pc := s.pc + 1, data := Function.update s.data dd (s.data d1 + s.data d2) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]
  rfl

theorem stepAt_subD {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {dd d1 d2 : Fin 8} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .subD dd d1 d2) :
    stepAt prog s =
      { s with pc := s.pc + 1, data := Function.update s.data dd (s.data d1 - s.data d2) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]
  rfl

theorem stepAt_mulD {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {dd d1 d2 : Fin 8} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .mulD dd d1 d2) :
    stepAt prog s =
      { s with pc := s.pc + 1, data := Function.update s.data dd (s.data d1 * s.data d2) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]
  rfl

theorem stepAt_andD {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {dd d1 d2 : Fin 8} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .andD dd d1 d2) :
    stepAt prog s =
      { s with pc := s.pc + 1, data := Function.update s.data dd (s.data d1 &&& s.data d2) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]
  rfl

theorem stepAt_movD {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {dd ds : Fin 8} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .movD dd ds) :
    stepAt prog s =
      { s with pc := s.pc + 1, data := Function.update s.data dd (s.data ds) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]
  rfl

theorem stepAt_shrD {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {dd ds : Fin 8} {cs : Fin 16} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .shrD dd ds cs) (hsh : s.ctrl cs < w) :
    stepAt prog s =
      { s with pc := s.pc + 1, data := Function.update s.data dd (s.data ds >>> s.ctrl cs) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]; rw [ite_eq_left hsh]
  rfl

theorem stepAt_shlD {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {dd ds : Fin 8} {cs : Fin 16} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .shlD dd ds cs) (hsh : s.ctrl cs < w) :
    stepAt prog s =
      { s with pc := s.pc + 1, data := Function.update s.data dd (s.data ds <<< s.ctrl cs) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]; rw [ite_eq_left hsh]
  rfl

theorem stepAt_eqD {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {cd : Fin 16} {d1 d2 : Fin 8} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .eqD cd d1 d2) :
    stepAt prog s =
      { s with pc := s.pc + 1, ctrl := Function.update s.ctrl cd (if s.data d1 = s.data d2 then 1 else 0) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]
  rfl

theorem stepAt_constD {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {dd : Fin 8} {k : ℕ} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .constD dd k) :
    stepAt prog s =
      { s with pc := s.pc + 1, data := Function.update s.data dd (BitVec.ofNat w k) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]
  rfl

theorem stepAt_constC {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {cd : Fin 16} {k : ℕ} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .constC cd k) (hk : k < ctrlBound n w) :
    stepAt prog s =
      { s with pc := s.pc + 1, ctrl := Function.update s.ctrl cd k } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]; rw [ite_eq_left hk]
  rfl

theorem stepAt_movC {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {cd cs : Fin 16} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .movC cd cs) :
    stepAt prog s =
      { s with pc := s.pc + 1, ctrl := Function.update s.ctrl cd (s.ctrl cs) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]
  rfl

theorem stepAt_addC {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {cd ca cb : Fin 16} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .addC cd ca cb)
    (hsum : s.ctrl ca + s.ctrl cb < ctrlBound n w) :
    stepAt prog s =
      { s with pc := s.pc + 1, ctrl := Function.update s.ctrl cd (s.ctrl ca + s.ctrl cb) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]; rw [ite_eq_left hsum]
  rfl

theorem stepAt_subC {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {cd ca cb : Fin 16} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .subC cd ca cb) (hle : s.ctrl cb ≤ s.ctrl ca) :
    stepAt prog s =
      { s with pc := s.pc + 1, ctrl := Function.update s.ctrl cd (s.ctrl ca - s.ctrl cb) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]; rw [ite_eq_left hle]
  rfl

theorem stepAt_mulC {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {cd ca cb : Fin 16} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .mulC cd ca cb)
    (hprod : s.ctrl ca * s.ctrl cb < ctrlBound n w) :
    stepAt prog s =
      { s with pc := s.pc + 1, ctrl := Function.update s.ctrl cd (s.ctrl ca * s.ctrl cb) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]; rw [ite_eq_left hprod]
  rfl

theorem stepAt_shrC {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {cd ca cb : Fin 16} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .shrC cd ca cb) :
    stepAt prog s =
      { s with pc := s.pc + 1, ctrl := Function.update s.ctrl cd (s.ctrl ca >>> s.ctrl cb) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]
  rfl

theorem stepAt_cmpLTC {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {cd ca cb : Fin 16} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .cmpLTC cd ca cb) :
    stepAt prog s =
      { s with pc := s.pc + 1, ctrl := Function.update s.ctrl cd (if s.ctrl ca < s.ctrl cb then 1 else 0) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]
  rfl

theorem stepAt_cmpEQC {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {cd ca cb : Fin 16} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .cmpEQC cd ca cb) :
    stepAt prog s =
      { s with pc := s.pc + 1, ctrl := Function.update s.ctrl cd (if s.ctrl ca = s.ctrl cb then 1 else 0) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]
  rfl

theorem stepAt_jump {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {t : ℕ} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .jump t) :
    stepAt prog s = { s with pc := t } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]

theorem stepAt_jumpIfC {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {c : Fin 16} {t : ℕ} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .jumpIfC c t) :
    stepAt prog s =
      { s with pc := (if s.ctrl c ≠ 0 then t else s.pc + 1) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]
  split <;> rfl

theorem stepAt_haltZ {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : prog s.pc = .haltZ) :
    stepAt prog s = { s with st := RamStatus.exitZero } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]

theorem stepAt_haltA {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : prog s.pc = .haltA) :
    stepAt prog s = { s with st := RamStatus.exitActive } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]

theorem stepAt_storeD_set {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    {ca : Fin 16} {ds : Fin 8} (hrun : s.st = RamStatus.running)
    (hpc : prog s.pc = .storeD ca ds)
    (haddr : s.ctrl ca < s.output.length) :
    stepAt prog s =
      { s with pc := s.pc + 1, output := s.output.set (s.ctrl ca) (s.data ds) } := by
  unfold stepAt
  rw [ite_eq_left hrun]; simp only [hpc]; rw [ite_eq_left haddr]
  rfl

/-- If no fetched instruction in the next `k` steps is a load, the trace
contains no load addresses. -/
theorem loadAddrsAt_eq_nil {n w : ℕ} {prog : ℕ → Instr} :
    ∀ (k : ℕ) (x : RamState n w),
      (∀ t, t < k → ∀ d ca, prog (runStepsAt prog t x).pc ≠ .loadD d ca) →
      loadAddrsAt prog k x = [] := by
  intro k
  induction k with
  | zero => intro x h; rfl
  | succ k ih =>
      intro x h
      rw [loadAddrsAt_succ]
      have htail : loadAddrsAt prog k (stepAt prog x) = [] := by
        apply ih
        intro t ht d ca
        have ht1 := h (t + 1) (by omega) d ca
        rwa [runStepsAt_succ] at ht1
      cases hh : prog x.pc with
      | loadD d ca => exact absurd hh (h 0 (by omega) d ca)
      | _ =>
          by_cases hrunx : x.st = RamStatus.running
          · rw [ite_eq_left hrunx, htail]
            rfl
          · rw [ite_eq_right hrunx, htail]
            rfl

/-- Post-hoc trace analysis: the output addresses stored by the next `k`
steps, in execution order. Like `loadAddrsAt`, this never influences
transitions; it makes exact write traces provable (no overwrites, no
skipped slots) beyond final output length. -/
def storeAddrsAt {n w : ℕ} (prog : ℕ → Instr) : ℕ → RamState n w → List ℕ
  | 0, _ => []
  | k + 1, s =>
      (if s.st = RamStatus.running then
        (match prog s.pc with
        | .storeD ca _ => [s.ctrl ca]
        | _ => [])
       else []) ++ storeAddrsAt prog k (stepAt prog s)

theorem storeAddrsAt_succ {n w : ℕ} (prog : ℕ → Instr) (k : ℕ)
    (s : RamState n w) :
    storeAddrsAt prog (k + 1) s =
      (if s.st = RamStatus.running then
        (match prog s.pc with | .storeD ca _ => [s.ctrl ca] | _ => [])
       else []) ++ storeAddrsAt prog k (stepAt prog s) := rfl

theorem storeAddrsAt_add {n w : ℕ} (prog : ℕ → Instr) (a b : ℕ)
    (s : RamState n w) :
    storeAddrsAt prog (a + b) s =
      storeAddrsAt prog a s ++ storeAddrsAt prog b (runStepsAt prog a s) := by
  induction a generalizing s with
  | zero => simp [storeAddrsAt, runStepsAt]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 from by omega, storeAddrsAt_succ,
        storeAddrsAt_succ, runStepsAt_succ, ih]
      simp [List.append_assoc]

/-- If no fetched instruction in the next `k` steps is a store, the trace
contains no store addresses. -/
theorem storeAddrsAt_eq_nil {n w : ℕ} {prog : ℕ → Instr} :
    ∀ (k : ℕ) (x : RamState n w),
      (∀ t, t < k → ∀ ca ds, prog (runStepsAt prog t x).pc ≠ .storeD ca ds) →
      storeAddrsAt prog k x = [] := by
  intro k
  induction k with
  | zero => intro x h; rfl
  | succ k ih =>
      intro x h
      rw [storeAddrsAt_succ]
      have htail : storeAddrsAt prog k (stepAt prog x) = [] := by
        apply ih
        intro t ht ca ds
        have ht1 := h (t + 1) (by omega) ca ds
        rwa [runStepsAt_succ] at ht1
      cases hh : prog x.pc with
      | storeD ca ds => exact absurd hh (h 0 (by omega) ca ds)
      | _ =>
          by_cases hrunx : x.st = RamStatus.running
          · rw [ite_eq_left hrunx, htail]
            rfl
          · rw [ite_eq_right hrunx, htail]
            rfl

/-- A step fetching a non-store instruction (or a stuck step) preserves the
output list exactly. -/
theorem stepAt_output_of_not_storeD {n w : ℕ} {prog : ℕ → Instr} {s : RamState n w}
    (h : ∀ ca ds, prog s.pc ≠ .storeD ca ds) :
    (stepAt prog s).output = s.output := by
  unfold stepAt
  by_cases hrun : s.st = RamStatus.running
  · rw [ite_eq_left hrun]
    cases hh : prog s.pc <;> dsimp only <;> (try split_ifs) <;> simp_all
  · rw [ite_eq_right hrun]

/-- A run fetching no store instruction preserves the output list exactly. -/
theorem runStepsAt_output_of_no_storeD {n w : ℕ} {prog : ℕ → Instr} :
    ∀ (k : ℕ) (x : RamState n w),
      (∀ t, t < k → ∀ ca ds, prog (runStepsAt prog t x).pc ≠ .storeD ca ds) →
      (runStepsAt prog k x).output = x.output := by
  intro k
  induction k with
  | zero => intro x _; rfl
  | succ k ih =>
      intro x hx
      rw [runStepsAt_succ]
      have htail : (runStepsAt prog k (stepAt prog x)).output =
          (stepAt prog x).output := by
        apply ih
        intro t ht ca ds
        have ht1 := hx (t + 1) (by omega) ca ds
        rwa [runStepsAt_succ] at ht1
      exact htail.trans (stepAt_output_of_not_storeD (hx 0 (by omega)))

/-- An empty store trace means the output list is unchanged: stores are the
only steps that modify it, and a storeD fetch by a running state contributes
a nonempty head to the trace. -/
theorem runStepsAt_output_of_storeAddrsAt_eq_nil {n w : ℕ} {prog : ℕ → Instr} :
    ∀ (k : ℕ) (x : RamState n w), storeAddrsAt prog k x = [] →
      (runStepsAt prog k x).output = x.output := by
  intro k
  induction k with
  | zero => intro x _; rfl
  | succ k ih =>
      intro x hx
      rw [storeAddrsAt_succ] at hx
      have htail_eq : storeAddrsAt prog k (stepAt prog x) = [] := by
        have h := List.append_eq_nil_iff.mp hx
        exact h.2
      have hstep : (stepAt prog x).output = x.output := by
        by_cases hrun : x.st = RamStatus.running
        · apply stepAt_output_of_not_storeD
          intro ca ds heq
          rw [ite_eq_left hrun] at hx
          simp only [heq] at hx
          cases hx
        · rw [stepAt_of_not_running hrun]
      rw [runStepsAt_succ, ih (stepAt prog x) htail_eq]
      exact hstep

end Dyadic.RankOne
