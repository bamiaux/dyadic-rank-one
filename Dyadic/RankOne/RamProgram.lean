module

public import Dyadic.RankOne.RamMachine

@[expose] public section

namespace Dyadic.RankOne

/-!
# Uniform RAM content program

One finite program text `ramInstrAt : ℕ → Instr`, independent of `n`, `w`
and the input. It concatenates five blocks:

- initialization (pc 0–1): load the data constant `1` and the control
  constant `1` into registers;
- triangular OR scan (pc 2–14): nested row/column control with a single
  forward input cursor, exactly one load per packed cell;
- bounded CTZ search (pc 15–36): binary search on `[lo, hi)` with the
  two-shift low-bits test on `w`-bit data words, no CTZ primitive;
- dispatch (pc 37–40): compare the computed content `e` with `w`; the
  active exit returns `n, w, e, m = w - e` in control registers with the
  input untouched and no output writes;
- zero emission (pc 41–53): indexed stores of the canonical zero-form pairs
  `(e₀, 0)` at output addresses `2k, 2k + 1`;
- random-access block (pc 54–70): a reusable constant-instruction segment
  computing a packed triangular address by one bounded multiplication and
  loading one coefficient; it is not executed by the sequential scan.

Register allocation (all 8 data and 16 control registers are allocated;
the writable footprint is these 24 registers plus the program counter):

- data: `dAcc` OR accumulator, `dCell` loaded cell, `dX` preserved CTZ
  operand, `dSh1` shift temporary, `dOne` constant one, `dZero` constant
  zero (initial state), `dOut` current zero-path output value, `dTmp` spare.
- control: `rN = n`, `rW = w`, `rOne = 1`, `rI` row, `rRowEnd` row-end
  cursor, `rCursor` input cursor, `rLo`/`rHi` CTZ interval, `rMid`
  midpoint (also random-access base), `rDiff` interval length (also
  random-access column offset), `rTmp` scratch (row length, then
  interval half, then `2n` in the zero path), `rTmp2` scratch,
  `rCond` branch condition, `rE` computed content, `rM = w - e`,
  `rAddr` output/random-access address. The random-access block takes its
  two indices in `rI` and `rRowEnd` (both scratch outside the block) and
  returns the loaded coefficient in `dCell`.

Initial state contract: `pc = 0`, running, all data registers zero, all
control registers zero except `rN = n` and `rW = w`, output empty, input
the packed encoding. Derived quantities (`N`, row offsets, logarithms) are
never preloaded; the scan maintains `rCursor`/`rRowEnd` incrementally and
CTZ maintains its interval explicitly.
-/

/-- Data register allocation. -/
def dAcc : Fin 8 := 0
def dCell : Fin 8 := 1
def dX : Fin 8 := 2
def dSh1 : Fin 8 := 3
def dOne : Fin 8 := 4
def dZero : Fin 8 := 5
def dOut : Fin 8 := 6
def dTmp : Fin 8 := 7

/-- Control register allocation. -/
def rN : Fin 16 := 0
def rW : Fin 16 := 1
def rOne : Fin 16 := 2
def rI : Fin 16 := 3
def rRowEnd : Fin 16 := 4
def rCursor : Fin 16 := 5
def rLo : Fin 16 := 6
def rHi : Fin 16 := 7
def rMid : Fin 16 := 8
def rDiff : Fin 16 := 9
def rTmp : Fin 16 := 10
def rTmp2 : Fin 16 := 11
def rCond : Fin 16 := 12
def rE : Fin 16 := 13
def rM : Fin 16 := 14
def rAddr : Fin 16 := 15

/-- Static program labels. -/
def pcOuter : ℕ := 2
def pcInner : ℕ := 7
def pcRowDone : ℕ := 13
def pcCtzInit : ℕ := 15
def pcCtzHead : ℕ := 20
def pcCtzBody : ℕ := 25
def pcSetLo : ℕ := 33
def pcZeroE : ℕ := 35
def pcDispatch : ℕ := 37
def pcActive : ℕ := 39
def pcZeroInit : ℕ := 41
def pcZeroHead : ℕ := 43
def pcZeroDone : ℕ := 53
def pcActiveHalt : ℕ := 40
def pcRand : ℕ := 54
def pcRandCalc : ℕ := 62
def pcRandEnd : ℕ := 70

/-- The uniform program. Fetching any unlisted label faults. -/
def ramInstrAt : ℕ → Instr
  | 0 => .constD dOne 1
  | 1 => .constC rOne 1
  | 2 => .cmpEQC rCond rI rN
  | 3 => .jumpIfC rCond 15
  | 4 => .movC rRowEnd rCursor
  | 5 => .subC rTmp rN rI
  | 6 => .addC rRowEnd rRowEnd rTmp
  | 7 => .cmpEQC rCond rCursor rRowEnd
  | 8 => .jumpIfC rCond 13
  | 9 => .loadD dCell rCursor
  | 10 => .orD dAcc dCell
  | 11 => .addC rCursor rCursor rOne
  | 12 => .jump 7
  | 13 => .addC rI rI rOne
  | 14 => .jump 2
  | 15 => .eqD rCond dAcc dZero
  | 16 => .jumpIfC rCond 35
  | 17 => .constC rLo 0
  | 18 => .movC rHi rW
  | 19 => .movD dX dAcc
  | 20 => .subC rDiff rHi rLo
  | 21 => .cmpLTC rCond rOne rDiff
  | 22 => .jumpIfC rCond 25
  | 23 => .movC rE rLo
  | 24 => .jump 37
  | 25 => .shrC rTmp rDiff rOne
  | 26 => .addC rMid rLo rTmp
  | 27 => .shrD dSh1 dX rMid
  | 28 => .shlD dSh1 dSh1 rMid
  | 29 => .eqD rCond dSh1 dX
  | 30 => .jumpIfC rCond 33
  | 31 => .movC rHi rMid
  | 32 => .jump 20
  | 33 => .movC rLo rMid
  | 34 => .jump 20
  | 35 => .movC rE rW
  | 36 => .jump 37
  | 37 => .cmpEQC rCond rE rW
  | 38 => .jumpIfC rCond 41
  | 39 => .subC rM rW rE
  | 40 => .haltA
  | 41 => .movD dOut dOne
  | 42 => .addC rTmp rN rN
  | 43 => .cmpEQC rCond rAddr rTmp
  | 44 => .jumpIfC rCond 53
  | 45 => .storeD rAddr dOut
  | 46 => .addC rDiff rAddr rOne
  | 47 => .storeD rDiff dZero
  | 48 => .constD dOut 0
  | 49 => .addC rAddr rAddr rOne
  | 50 => .addC rAddr rAddr rOne
  | 51 => .jump 43
  | 52 => .faultI
  | 53 => .haltZ
  | 54 => .cmpLTC rCond rI rRowEnd
  | 55 => .jumpIfC rCond 59
  | 56 => .movC rLo rRowEnd
  | 57 => .movC rHi rI
  | 58 => .jump 62
  | 59 => .movC rLo rI
  | 60 => .movC rHi rRowEnd
  | 61 => .jump 62
  | 62 => .subC rDiff rHi rLo
  | 63 => .addC rTmp rN rN
  | 64 => .addC rTmp rTmp rOne
  | 65 => .subC rTmp2 rTmp rLo
  | 66 => .mulC rMid rLo rTmp2
  | 67 => .shrC rMid rMid rOne
  | 68 => .addC rAddr rMid rDiff
  | 69 => .loadD dCell rAddr
  | 70 => .haltA
  | _ => .faultI

/-- Specified initial machine state: only `n`, `w`, the packed input and
zeros elsewhere. -/
def ramInitState (n w : ℕ) (input : List (BitVec w)) : RamState n w where
  pc := 0
  st := RamStatus.running
  data := fun _ => BitVec.ofNat w 0
  ctrl := fun c => if c = rN then n else if c = rW then w else 0
  input := input
  output := []

theorem ramInitState_ctrlBounded (n w : ℕ) (input : List (BitVec w)) :
    CtrlBounded (ramInitState n w input) := by
  intro c
  show (if c = rN then n else if c = rW then w else 0) < ctrlBound n w
  split_ifs
  · exact n_lt_ctrlBound n w
  · exact w_lt_ctrlBound n w
  · exact ctrlBound_pos n w

theorem ramInitState_rN (n w : ℕ) (input : List (BitVec w)) :
    (ramInitState n w input).ctrl rN = n := by
  simp [ramInitState, rN]

theorem ramInitState_rW (n w : ℕ) (input : List (BitVec w)) :
    (ramInitState n w input).ctrl rW = w := by
  simp [ramInitState, rN, rW]

theorem ramInitState_rOne (n w : ℕ) (input : List (BitVec w)) :
    (ramInitState n w input).ctrl rOne = 0 := by
  simp [ramInitState, rN, rW, rOne]

theorem ramInitState_data_zero (n w : ℕ) (input : List (BitVec w)) (d : Fin 8) :
    (ramInitState n w input).data d = BitVec.ofNat w 0 := rfl

theorem ramInstrAt_jumpTarget_lt :
    ∀ pc, pc < ramProgLen →
      (match ramInstrAt pc with
      | .jump t => t
      | .jumpIfC _ t => t
      | _ => 0) < ramProgLen := by
  decide

/-- Every step of the uniform program keeps the program counter within
`ramProgLen`: fall-through increments stay below the bound (the last label
70 is the active halt, which does not advance), and every jump target is
below the bound by `ramInstrAt_jumpTarget_lt`. -/
theorem ramStepAt_pc_lt {n w : ℕ} {s : RamState n w}
    (hpc : s.pc < ramProgLen) :
    (stepAt ramInstrAt s).pc < ramProgLen := by
  have h71 : ramProgLen = 71 := rfl
  by_cases hrun : s.st = RamStatus.running
  · unfold stepAt
    rw [ite_eq_left hrun]
    by_cases h70 : s.pc = 70
    · rw [show ramInstrAt s.pc = .haltA from by rw [h70]; rfl]
      exact hpc
    · have hpc70 : s.pc < 70 := by omega
      cases hh : ramInstrAt s.pc with
      | jump t =>
          have h1 := ramInstrAt_jumpTarget_lt s.pc hpc
          rw [hh] at h1
          exact h1
      | jumpIfC c t =>
          have h1 := ramInstrAt_jumpTarget_lt s.pc hpc
          rw [hh] at h1
          simp only []
          split_ifs
          · exact h1
          · rw [ramNextPc_pc]
            omega
      | _ =>
          dsimp only
          (try split_ifs) <;> first
            | exact hpc
            | (show s.pc + 1 < ramProgLen; omega)
  · rw [stepAt_of_not_running hrun]
    exact hpc

theorem ramRunStepsAt_pc_lt {n w : ℕ} {s : RamState n w}
    (hpc : s.pc < ramProgLen) (k : ℕ) :
    (runStepsAt ramInstrAt k s).pc < ramProgLen := by
  induction k generalizing s with
  | zero => exact hpc
  | succ k ih =>
      rw [runStepsAt_succ]
      exact ih (ramStepAt_pc_lt hpc)

end Dyadic.RankOne
