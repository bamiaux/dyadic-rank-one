module

public import Dyadic.RankOne.RamCheckerTerminal
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

theorem runningPcVisitsAt_eq_zero_of_stores_empty {n w : ℕ}
    (prog : ℕ → Instr) (target steps : ℕ) {ca : Fin 16} {d : Fin 8}
    {s : RamState n w}
    (hinstr : prog target = .storeD ca d)
    (hprefix : ∀ q, q < steps →
      (runStepsAt prog q s).st = RamStatus.running)
    (hstores : storeAddrsAt prog steps s = []) :
    runningPcVisitsAt prog target steps s = 0 := by
  apply runningPcVisitsAt_eq_zero_of_pc_ne
  intro q hq hvisit
  let state := runStepsAt prog q s
  have hr : state.st = RamStatus.running := hprefix q hq
  have hi : prog state.pc = .storeD ca d := by
    rw [hvisit]
    exact hinstr
  have hone : storeAddrsAt prog 1 state = [state.ctrl ca] := by
    simp [storeAddrsAt, hr, hi]
  have hleft : storeAddrsAt prog (q + 1) s = [] := by
    have hsplit : storeAddrsAt prog (q + 1) s ++
        storeAddrsAt prog (steps - (q + 1))
          (runStepsAt prog (q + 1) s) = [] := by
      rw [← storeAddrsAt_add, Nat.add_sub_of_le (by omega), hstores]
    exact (List.append_eq_nil_iff.mp hsplit).1
  have hprefixSplit : storeAddrsAt prog (q + 1) s =
      storeAddrsAt prog q s ++ storeAddrsAt prog 1 state := by
    rw [show q + 1 = q + 1 by rfl, storeAddrsAt_add]
  rw [hprefixSplit, hone] at hleft
  simp at hleft

/-- Shifting an evaluated `w-e` bit word by `e` is exactly the canonical
`scaleLift` representative in the physical word. The high physical bits of
the evaluator scratch cannot leak into the shifted result. -/
theorem ramEmit_shift_eq_scaleLift {w e : ℕ} (he : e < w)
    (x : BitVec w) (v : Rw (w - e))
    (hx : truncBV w (w - e) x = enc w v) :
    x <<< e = enc w (scaleLift (by omega : e ≤ w) v) := by
  have hm : 1 ≤ w - e := by omega
  have hmw : w - e ≤ w := by omega
  have hrem : x.toNat % 2 ^ (w - e) = v.val := by
    calc
      x.toNat % 2 ^ (w - e) = (truncBV w (w - e) x).toNat := by
        rw [truncBV_toNat hm hmw]
      _ = (enc w v).toNat := congrArg BitVec.toNat hx
      _ = v.val := enc_toNat hmw v
  have hsmall : v.val * 2 ^ e < 2 ^ w := by
    calc
      v.val * 2 ^ e < 2 ^ (w - e) * 2 ^ e :=
        Nat.mul_lt_mul_of_pos_right (ZMod.val_lt v) (by positivity)
      _ = 2 ^ w := by rw [← Nat.pow_add]; congr 1; omega
  have hscale : (scaleLift (by omega : e ≤ w) v).val = v.val * 2 ^ e := by
    rw [scaleLift_apply]
    rw [show (2 ^ e : Rw w) * (v.val : Rw w) =
      ((2 ^ e * v.val : ℕ) : Rw w) by simp [Nat.cast_mul]]
    rw [ZMod.val_natCast_of_lt]
    · rw [Nat.mul_comm]
    · rw [Nat.mul_comm]
      exact hsmall
  let d := 2 ^ (w - e)
  have hdecomp : x.toNat = v.val + d * (x.toNat / d) := by
    calc
      x.toNat = x.toNat % d + d * (x.toNat / d) :=
        (Nat.mod_add_div x.toNat d).symm
      _ = v.val + d * (x.toNat / d) := by rw [hrem]
  have hmul : x.toNat * 2 ^ e = v.val * 2 ^ e +
      d * (x.toNat / d * 2 ^ e) := by
    calc
      x.toNat * 2 ^ e = (v.val + d * (x.toNat / d)) * 2 ^ e :=
        congrArg (fun z : ℕ => z * 2 ^ e) hdecomp
      _ = v.val * 2 ^ e + d * (x.toNat / d * 2 ^ e) := by ring
  have hpow : 2 ^ (w - e) * 2 ^ e = 2 ^ w := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hmultiple : 2 ^ w ∣ d * (x.toNat / d * 2 ^ e) := by
    refine ⟨x.toNat / d, ?_⟩
    calc
      d * (x.toNat / d * 2 ^ e) = (d * 2 ^ e) * (x.toNat / d) := by ring
      _ = 2 ^ w * (x.toNat / d) := by rw [hpow]
  have hmod := congrArg (fun z : ℕ => z % 2 ^ w) hmul
  have hmodEq : x.toNat * 2 ^ e % 2 ^ w = v.val * 2 ^ e := by
    calc
    x.toNat * 2 ^ e % 2 ^ w =
        (v.val * 2 ^ e + d * (x.toNat / d * 2 ^ e)) % 2 ^ w := hmod
    _ = v.val * 2 ^ e := by
      simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd hmultiple,
        Nat.add_zero, Nat.mod_eq_of_lt hsmall]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    enc_toNat (by omega : w ≤ w), hscale]
  exact hmodEq

/-- Widening a residual word with `reprLift` preserves its physical encoding.
The representation is already canonical because the residual representative
is below `2^(w-e) ≤ 2^w`. -/
theorem ramEmit_reprLift_enc {w e : ℕ} (x : Rw (w - e)) :
    enc w (reprLift (Nat.sub_le w e) x) = enc w x := by
  apply BitVec.eq_of_toNat_eq
  rw [enc_toNat (Nat.le_refl w) (reprLift (Nat.sub_le w e) x),
    enc_toNat (Nat.sub_le w e) x]
  unfold reprLift
  exact ZMod.val_natCast_of_lt
    (lt_of_lt_of_le (ZMod.val_lt x)
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le w e)))

/-! ## Streaming output for a successful candidate

The output loop keeps the emitted list in the output channel, outside the
auxiliary control state.  The segment below certifies the real seven
instructions that scale and append one factor pair, including the two
store-address events. -/

/-- Execute the actual two-store suffix for one candidate coordinate. The
left word is scaled by the stored content exponent before being appended;
the right word is appended unchanged. -/
theorem ramEmitPairAt911 {n w i : ℕ} {s : RamState n w}
    (hw : 1 ≤ w) (hi : i < n)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 911)
    (hE : s.ctrl rE < w) (hOne : s.ctrl rOne = 1)
    (hLo : s.ctrl rLo = i) (hLength : s.output.length = 2 * i)
    (hbd : CtrlBounded s) :
    ∃ out : RamState n w,
      runStepsAt solverInstrAt 7 s = out ∧
      out.pc = 905 ∧ out.st = RamStatus.running ∧
      out.ctrl rLo = i + 1 ∧
      (∀ c' : Fin 16, c' ≠ rAddr → c' ≠ rLo →
        out.ctrl c' = s.ctrl c') ∧
      out.output = s.output ++ [s.data dX <<< s.ctrl rE, s.data dCell] ∧
      out.input = s.input ∧
      (∀ d' : Fin 8, d' ≠ dX → out.data d' = s.data d') ∧
      loadAddrsAt solverInstrAt 7 s = [] ∧
      storeAddrsAt solverInstrAt 7 s = [2 * i, 2 * i + 1] ∧
      newtonEntriesAt solverInstrAt 7 s = 0 ∧
      runningPcVisitsAt solverInstrAt 913 7 s = 1 ∧
      runningPcVisitsAt solverInstrAt 896 7 s = 0 ∧
      ∀ q, q < 7 →
        (runStepsAt solverInstrAt q s).st = RamStatus.running ∧
        (runStepsAt solverInstrAt q s).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q s) := by
  have h2i : 2 * i < ctrlBound n w := by
    apply lt_ctrlBound_of_le_two_mul
    omega
  have h2i1 : 2 * i + 1 < ctrlBound n w := by
    apply lt_ctrlBound_of_le_two_mul
    omega
  have hi1 : i + 1 < ctrlBound n w := by
    exact lt_of_le_of_lt (by omega) (n_lt_ctrlBound n w)
  have twice : i + i = 2 * i := by omega
  refine ⟨runStepsAt solverInstrAt 7 s,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    SolverLoopSafe.beforeExit (by rw [hpc]; decide) hbd ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, newtonEntriesAt, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, true_and,
      hrun, hpc, solverInstrAt_911, solverInstrAt_912, solverInstrAt_913, solverInstrAt_914,
      solverInstrAt_915, solverInstrAt_916, solverInstrAt_917, runningPcVisitsAt, hE, hOne, hLo,
      hLength, twice, h2i, h2i1, hi1, lt_self_iff_false, List.length_append, List.length_cons,
      List.length_nil, List.append_assoc, List.cons_append]
  all_goals intros; simp_all

/-- One complete successful output iteration, from the loop test at PC 905
through the local evaluator, both ordered stores, and the return to PC 905.
The pair returned by the evaluator is the same one used by the output
instructions; no second evaluation is hidden in the postcondition. -/
theorem ramEmitOneAt905 {n w e i : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w)
    (params : CandidateBranch n (w - e)) {s : RamState n w}
    (hi : i < n) (hrun : s.st = RamStatus.running) (hpc : s.pc = 905)
    (hLo : s.ctrl rLo = i) (hN : s.ctrl rN = n)
    (hDiff : s.ctrl rDiff = evalTagOf params)
    (hW : s.ctrl rW = (evalPivOf params).val)
    (hM : s.ctrl rM = evalMOf params) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e)
    (hdAcc : s.data dAcc = enc w (evalAccOf params))
    (hdOne : EvalOneSpec params (s.data dOne))
    (hsq : ∀ (piv sqp : Fin n) (aInv : Rw (w - e)) (s0 : ℕ)
        (h2s : s0 + s0 ≤ w - e) (rInv : Rw (w - e - (s0 + s0))),
      params = .diagonalSquare piv sqp aInv s0 h2s rInv →
      w - e - (s0 + s0) ≠ 1 →
      1 ≤ w - e - (s0 + s0) ∧
        2 ^ (s0 + s0) ∣
          ((squareTarget (activeFormAt Q e he.le) piv) s(sqp, sqp)).val)
    (hinput : s.input = packedInput Q)
    (hLength : s.output.length = 2 * i) (hbd : CtrlBounded s) :
    ∃ (evalSteps : ℕ) (entry evaluated out : RamState n w),
      evalSteps ≤ 288 ∧
      runStepsAt solverInstrAt 5 s = entry ∧
      runStepsAt solverInstrAt evalSteps entry = evaluated ∧
      runStepsAt solverInstrAt 7 evaluated = out ∧
      out.pc = 905 ∧ out.st = RamStatus.running ∧
      out.ctrl rLo = i + 1 ∧
      out.ctrl rN = n ∧
      out.ctrl rDiff = evalTagOf params ∧
      out.ctrl rW = (evalPivOf params).val ∧
      out.ctrl rM = evalMOf params ∧
      out.ctrl rOne = 1 ∧ out.ctrl rE = e ∧
      out.data dAcc = enc w (evalAccOf params) ∧
      EvalOneSpec params (out.data dOne) ∧
      out.output = s.output ++
        [evaluated.data dX <<< e, evaluated.data dCell] ∧
      out.output = s.output ++
        [enc w (candidateEmitValue Q he.le he params ⟨i, hi⟩).1,
         enc w (candidateEmitValue Q he.le he params ⟨i, hi⟩).2] ∧
      evaluated.data dCell =
        enc w (evalLM (activeFormAt Q e he.le) params ⟨i, hi⟩).2 ∧
      truncBV w (w - e) (evaluated.data dX) =
        enc w (evalLM (activeFormAt Q e he.le) params ⟨i, hi⟩).1 ∧
      loadAddrsAt solverInstrAt (5 + evalSteps + 7) s =
        evalLoadsOf params ⟨i, hi⟩ ∧
      storeAddrsAt solverInstrAt (5 + evalSteps + 7) s = [2 * i, 2 * i + 1] ∧
      out.input = s.input ∧
      newtonEntriesAt solverInstrAt (5 + evalSteps + 7) s = 0 ∧
      runningPcVisitsAt solverInstrAt 913 (5 + evalSteps + 7) s = 1 ∧
      ∀ q, q < 5 + evalSteps + 7 →
        (runStepsAt solverInstrAt q s).st = RamStatus.running ∧
        (runStepsAt solverInstrAt q s).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q s) := by
  obtain ⟨entry, hprepare, hentryPc, hentryRun, hentryLo, hentryCursor,
      hentryN, hentryTmp, hentryInput, hentryOutput,
      hentryCtrlFrame, hentryDataFrame, hentryLoads, hentryStores, hentryNewton,
      hentryBd, hprepareSafe⟩ :=
    ramEmitPrepareAt905 hi hrun hpc hLo hN hbd
  have hentryDiff : entry.ctrl rDiff = evalTagOf params := by
    rw [hentryCtrlFrame rDiff (by decide) (by decide), hDiff]
  have hentryW : entry.ctrl rW = (evalPivOf params).val := by
    rw [hentryCtrlFrame rW (by decide) (by decide), hW]
  have hentryM : entry.ctrl rM = evalMOf params := by
    rw [hentryCtrlFrame rM (by decide) (by decide), hM]
  have hentryOne : entry.ctrl rOne = 1 := by
    rw [hentryCtrlFrame rOne (by decide) (by decide), hOne]
  have hentryE : entry.ctrl rE = e := by
    rw [hentryCtrlFrame rE (by decide) (by decide), hE]
  have hentryAcc : entry.data dAcc = enc w (evalAccOf params) := by
    rw [hentryDataFrame dAcc (by decide), hdAcc]
  have hentryOneData : EvalOneSpec params (entry.data dOne) := by
    rw [hentryDataFrame dOne (by decide)]
    exact hdOne
  have hentryInput' : entry.input = packedInput Q := by
    rw [hentryInput, hinput]
  have hzeroNeOne : BitVec.ofNat w 0 ≠ BitVec.ofNat w 1 := by
    intro h
    have hnat := congrArg BitVec.toNat h
    have hpow : 1 < 2 ^ w := by
      exact Nat.one_lt_two_pow (by omega)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.zero_mod, Nat.mod_eq_of_lt hpow] at hnat
    omega
  obtain ⟨evalSteps, evaluated, hevalBound, hevalTrace, hevalRet,
      hevalRun, hevalX, hevalCell, hevalCellCanonical, _hevalLoads,
      hevalData, hevalCtrl, hevalStores, hevalInput, hevalOutput,
      hevalBd, hevalPrefixRun, hevalPrefixNot71, hevalPrefixLt,
      hevalNewton⟩ :=
    ramEvalCall_correct hn hw he Q params ⟨i, hi⟩ entry
      hentryRun hentryPc hentryDiff hentryW hentryM hentryN hentryOne
      hentryE hentryCursor hentryAcc hentryOneData hsq hentryInput' hentryBd
  have hsuccessPc : evaluated.pc = 911 := by
    rcases hevalRet with hoff | hdiag | hsuccess
    · have hnot : ¬ entry.ctrl rCursor ≠ entry.ctrl rLo := by
        rw [hentryCursor, hentryLo]
        exact fun h => h rfl
      exact False.elim (hnot hoff.1)
    · have hnot : ¬ entry.data dTmp = BitVec.ofNat w 1 := by
        rw [hentryTmp]
        exact hzeroNeOne
      exact False.elim (hnot hdiag.2.1)
    · exact hsuccess.2.2
  have hEvalLo : evaluated.ctrl rLo = i := by
    rw [hevalCtrl rLo (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hentryLo]
  have hEvalE : evaluated.ctrl rE = e := by
    rw [hevalCtrl rE (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hentryE]
  have hEvalELt : evaluated.ctrl rE < w := by rw [hEvalE]; exact he
  have hEvalOne : evaluated.ctrl rOne = 1 := by
    rw [hevalCtrl rOne (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hentryOne]
  have hEvalLength : evaluated.output.length = 2 * i := by
    rw [hevalOutput, hentryOutput, hLength]
  obtain ⟨out, hpairTrace, hpcOut, hrunOut, hloOut, hpairCtrlFrame,
      houtputOut, hinputOut, hpairDataFrame, hloadsOut, hstoresOut,
      hnewtonOut, hpairVisit913, _hpairVisit896, hpairPrefix⟩ :=
    ramEmitPairAt911 hw hi hevalRun hsuccessPc hEvalELt hEvalOne
      hEvalLo hEvalLength hevalBd
  have htrace : runStepsAt solverInstrAt (5 + evalSteps + 7) s = out := by
    calc
      runStepsAt solverInstrAt (5 + evalSteps + 7) s =
          runStepsAt solverInstrAt (evalSteps + 7)
            (runStepsAt solverInstrAt 5 s) := by
              rw [Nat.add_assoc, runStepsAt_add]
      _ = runStepsAt solverInstrAt 7
            (runStepsAt solverInstrAt evalSteps
              (runStepsAt solverInstrAt 5 s)) := by rw [runStepsAt_add]
      _ = out := by rw [hprepare, hevalTrace]; exact hpairTrace
  have houtput : out.output = s.output ++
      [evaluated.data dX <<< e, evaluated.data dCell] := by
    rw [houtputOut, hevalOutput, hentryOutput, hEvalE]
  have hleftSemantic : evaluated.data dX <<< e =
      enc w (candidateEmitValue Q he.le he params ⟨i, hi⟩).1 := by
    change evaluated.data dX <<< e =
      enc w (scaleLift he.le
        (evalLM (activeFormAt Q e he.le) params ⟨i, hi⟩).1)
    exact ramEmit_shift_eq_scaleLift he (evaluated.data dX)
      (evalLM (activeFormAt Q e he.le) params ⟨i, hi⟩).1 hevalX
  have hrightSemantic : evaluated.data dCell =
      enc w (candidateEmitValue Q he.le he params ⟨i, hi⟩).2 := by
    change evaluated.data dCell =
      enc w (reprLift (Nat.sub_le w e)
        (evalLM (activeFormAt Q e he.le) params ⟨i, hi⟩).2)
    rw [hevalCellCanonical]
    exact (ramEmit_reprLift_enc
      (evalLM (activeFormAt Q e he.le) params ⟨i, hi⟩).2).symm
  have houtputSemantic : out.output = s.output ++
      [enc w (candidateEmitValue Q he.le he params ⟨i, hi⟩).1,
       enc w (candidateEmitValue Q he.le he params ⟨i, hi⟩).2] := by
    rw [houtput, hleftSemantic, hrightSemantic]
  have hOutN : out.ctrl rN = n := by
    rw [hpairCtrlFrame rN (by decide) (by decide),
      hevalCtrl rN (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hentryN]
  have hOutDiff : out.ctrl rDiff = evalTagOf params := by
    rw [hpairCtrlFrame rDiff (by decide) (by decide),
      hevalCtrl rDiff (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hentryDiff]
  have hOutW : out.ctrl rW = (evalPivOf params).val := by
    rw [hpairCtrlFrame rW (by decide) (by decide),
      hevalCtrl rW (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hentryW]
  have hOutM : out.ctrl rM = evalMOf params := by
    rw [hpairCtrlFrame rM (by decide) (by decide),
      hevalCtrl rM (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hentryM]
  have hOutOne : out.ctrl rOne = 1 := by
    rw [hpairCtrlFrame rOne (by decide) (by decide),
      hevalCtrl rOne (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hentryOne]
  have hOutE : out.ctrl rE = e := by
    rw [hpairCtrlFrame rE (by decide) (by decide),
      hevalCtrl rE (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hentryE]
  have hOutAcc : out.data dAcc = enc w (evalAccOf params) := by
    rw [hpairDataFrame dAcc (by decide),
      hevalData dAcc (by decide) (by decide) (by decide),
      hentryDataFrame dAcc (by decide), hdAcc]
  have hOutOneData : EvalOneSpec params (out.data dOne) := by
    rw [hpairDataFrame dOne (by decide),
      hevalData dOne (by decide) (by decide) (by decide),
      hentryDataFrame dOne (by decide)]
    exact hdOne
  have hloads : loadAddrsAt solverInstrAt (5 + evalSteps + 7) s =
      evalLoadsOf params ⟨i, hi⟩ := by
    rw [Nat.add_assoc, loadAddrsAt_add, hentryLoads,
      loadAddrsAt_add, hprepare, hevalTrace, _hevalLoads, hloadsOut]
    simp
  have hstores : storeAddrsAt solverInstrAt (5 + evalSteps + 7) s =
      [2 * i, 2 * i + 1] := by
    rw [Nat.add_assoc, storeAddrsAt_add, hentryStores,
      storeAddrsAt_add, hprepare, hevalTrace, hevalStores, hstoresOut]
    simp
  have hnewton : newtonEntriesAt solverInstrAt (5 + evalSteps + 7) s = 0 := by
    rw [Nat.add_assoc, newtonEntriesAt_add, hentryNewton,
      newtonEntriesAt_add, hprepare, hevalTrace, hevalNewton, hnewtonOut]
  have hprepareVisit913 : runningPcVisitsAt solverInstrAt 913 5 s = 0 :=
    runningPcVisitsAt_eq_zero_of_stores_empty solverInstrAt 913 5
      (by rfl) (fun q hq => (hprepareSafe q hq).1) hentryStores
  have hevalVisit913 : runningPcVisitsAt solverInstrAt 913 evalSteps entry = 0 :=
    runningPcVisitsAt_eq_zero_of_stores_empty solverInstrAt 913 evalSteps
      (by rfl) hevalPrefixRun hevalStores
  have hvisits913 :
      runningPcVisitsAt solverInstrAt 913 (5 + evalSteps + 7) s = 1 := by
    rw [show 5 + evalSteps + 7 = 5 + (evalSteps + 7) by omega,
      runningPcVisitsAt_add, hprepare,
      runningPcVisitsAt_add, hevalTrace,
      hprepareVisit913, hevalVisit913, hpairVisit913]
  have hinputOut' : out.input = s.input := by
    rw [hinputOut, hevalInput, hentryInput]
  have hprefix : SolverLoopSafe s (5 + evalSteps + 7) :=
    SolverLoopSafe.beforeExit (by rw [hpc]; decide) hbd (by rw [htrace]; exact hrunOut)
  exact ⟨evalSteps, entry, evaluated, out, hevalBound, hprepare,
    hevalTrace, hpairTrace, hpcOut, hrunOut, hloOut, hOutN, hOutDiff,
    hOutW, hOutM, hOutOne, hOutE, hOutAcc, hOutOneData, houtput,
    houtputSemantic, hevalCellCanonical, hevalX, hloads, hstores,
    hinputOut', hnewton, hvisits913, hprefix⟩

/-- Exact flattened physical-word output expected after the first `k` local
candidate evaluations. This list is the output channel, not auxiliary state. -/
def ramEmitOutputPrefix {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) (params : CandidateBranch n (w - e))
    (k : ℕ) (hk : k ≤ n) : List (BitVec w) :=
  (candidateEmitExpected Q he hstrict params k hk).flatMap
    (fun p => [enc w p.1, enc w p.2])

theorem ramEmitOutputPrefix_succ {n w e k : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) (hk : k < n) :
    ramEmitOutputPrefix Q he hstrict params (k + 1) (by omega) =
      ramEmitOutputPrefix Q he hstrict params k (by omega) ++
        [enc w (candidateEmitValue Q he hstrict params ⟨k, hk⟩).1,
         enc w (candidateEmitValue Q he hstrict params ⟨k, hk⟩).2] := by
  simp [ramEmitOutputPrefix, candidateEmitExpected, List.flatMap_append]

theorem ramEmitOutputPrefix_length {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) :
    ∀ k (hk : k ≤ n),
      (ramEmitOutputPrefix Q he hstrict params k hk).length = 2 * k := by
  intro k
  induction k with
  | zero => intro hk; simp [ramEmitOutputPrefix, candidateEmitExpected]
  | succ k ih =>
      intro hk
      rw [ramEmitOutputPrefix_succ Q he hstrict params (by omega)]
      rw [List.length_append, ih (by omega)]
      simp
      omega

/-- Concatenated coefficient-load history for the output evaluations from
coordinate `i` through `i + remaining - 1`. -/
def ramEmitLoadsFrom {n w e : ℕ} (params : CandidateBranch n (w - e)) :
    (remaining i : ℕ) → i + remaining = n → List ℕ
  | 0, _, _ => []
  | remaining + 1, i, h =>
      evalLoadsOf params ⟨i, by omega⟩ ++
        ramEmitLoadsFrom params remaining (i + 1) (by omega)
termination_by remaining i _ => remaining

/-- Induction contract for the successful output loop. The evaluator context
remains live across each call; the proof accounts for one real evaluator call
and two real stores at each coordinate. -/
theorem ramEmitRows {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w)
    (params : CandidateBranch n (w - e)) :
    ∀ (remaining i : ℕ) (h : i + remaining = n) {s : RamState n w},
      s.st = RamStatus.running → s.pc = 905 → s.ctrl rLo = i →
      s.ctrl rN = n → s.ctrl rDiff = evalTagOf params →
      s.ctrl rW = (evalPivOf params).val → s.ctrl rM = evalMOf params →
      s.ctrl rOne = 1 → s.ctrl rE = e →
      s.data dAcc = enc w (evalAccOf params) →
      EvalOneSpec params (s.data dOne) →
      (∀ (piv sqp : Fin n) (aInv : Rw (w - e)) (s0 : ℕ)
          (h2s : s0 + s0 ≤ w - e) (rInv : Rw (w - e - (s0 + s0))),
        params = .diagonalSquare piv sqp aInv s0 h2s rInv →
        w - e - (s0 + s0) ≠ 1 →
        1 ≤ w - e - (s0 + s0) ∧
          2 ^ (s0 + s0) ∣
            ((squareTarget (activeFormAt Q e he.le) piv) s(sqp, sqp)).val) →
      s.input = packedInput Q →
      s.output = ramEmitOutputPrefix Q he.le he params i (by omega) →
      CtrlBounded s →
      ∃ (steps : ℕ) (out : RamState n w),
        steps ≤ 300 * remaining ∧
        runStepsAt solverInstrAt steps s = out ∧
        out.pc = 905 ∧ out.st = RamStatus.running ∧ out.ctrl rLo = n ∧
        out.ctrl rN = n ∧ out.ctrl rDiff = evalTagOf params ∧
        out.ctrl rW = (evalPivOf params).val ∧ out.ctrl rM = evalMOf params ∧
        out.ctrl rOne = 1 ∧ out.ctrl rE = e ∧
        out.data dAcc = enc w (evalAccOf params) ∧
        EvalOneSpec params (out.data dOne) ∧
        out.input = packedInput Q ∧
        out.output = ramEmitOutputPrefix Q he.le he params n (Nat.le_refl n) ∧
        loadAddrsAt solverInstrAt steps s =
          ramEmitLoadsFrom params remaining i h ∧
        storeAddrsAt solverInstrAt steps s = List.range' (2 * i) (2 * remaining) ∧
        newtonEntriesAt solverInstrAt steps s = 0 ∧
        runningPcVisitsAt solverInstrAt 913 steps s = remaining ∧
        ∀ q, q < steps →
          (runStepsAt solverInstrAt q s).st = RamStatus.running ∧
          (runStepsAt solverInstrAt q s).pc < progLenSolver ∧
          CtrlBounded (runStepsAt solverInstrAt q s) := by
  intro remaining
  induction remaining with
  | zero =>
      intro i h s hrun hpc hlo hN hDiff hW hM hOne hE hdAcc hdOne hsq
        hinput houtput hbd
      have hi : i = n := by omega
      refine ⟨0, s, Nat.zero_le _, runStepsAt_zero solverInstrAt s,
        hpc, hrun, ?_, hN, hDiff, hW,
        hM, hOne, hE, hdAcc, hdOne, hinput, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · calc
          s.ctrl rLo = i := hlo
          _ = n := hi
      · simpa [hi] using houtput
      · simp [loadAddrsAt, ramEmitLoadsFrom]
      · simp [storeAddrsAt]
      · exact newtonEntriesAt_zero_state solverInstrAt s
      · rfl
      · intro q hq
        omega
  | succ remaining ih =>
      intro i h s hrun hpc hlo hN hDiff hW hM hOne hE hdAcc hdOne hsq
        hinput houtput hbd
      have hi : i < n := by omega
      have hlength : s.output.length = 2 * i := by
        rw [houtput]
        exact ramEmitOutputPrefix_length Q he.le he params i (by omega)
      obtain ⟨evalSteps, entry, evaluated, after, hevalBound, hprepare,
          hevalTrace, hpairTrace, hafterPc, hafterRun, hafterLo, hafterN,
          hafterDiff, hafterW, hafterM, hafterOne, hafterE, hafterAcc,
          hafterOneData, hafterOutputRaw, hafterOutput, hafterCellCanonical,
          hafterX, hloadsOne, hstoresOne, hafterInput, hnewtonOne,
          honeVisit913, honePrefix⟩ :=
        ramEmitOneAt905 hn hw he Q params hi hrun hpc hlo hN hDiff hW hM
          hOne hE hdAcc hdOne hsq hinput hlength hbd
      let oneSteps := 5 + evalSteps + 7
      have honeTrace : runStepsAt solverInstrAt oneSteps s = after := by
        dsimp [oneSteps]
        rw [Nat.add_assoc, runStepsAt_add, runStepsAt_add, hprepare,
          hevalTrace]
        exact hpairTrace
      have houtNext : after.output =
          ramEmitOutputPrefix Q he.le he params (i + 1) (by omega) := by
        rw [hafterOutput, houtput]
        exact (ramEmitOutputPrefix_succ Q he.le he params hi).symm
      have hafterBounded : CtrlBounded after := honeTrace ▸ runStepsAt_ctrlBounded hbd
      obtain ⟨tailSteps, out, htailBound, htailTrace, houtPc, houtRun,
          houtLo, houtN, houtDiff, houtW, houtM, houtOne, houtE, houtAcc,
          houtOneData, houtInput, houtOutput, hloadsTail, hstoresTail,
          hnewtonTail, htailVisit913, htailPrefix⟩ :=
        ih (i + 1) (by omega) (s := after)
          hafterRun hafterPc hafterLo hafterN
          hafterDiff hafterW hafterM hafterOne hafterE hafterAcc hafterOneData
          hsq (hafterInput.trans hinput) houtNext hafterBounded
      let steps := oneSteps + tailSteps
      have htrace : runStepsAt solverInstrAt steps s = out := by
        dsimp [steps]
        rw [runStepsAt_add, honeTrace]
        exact htailTrace
      have hloads : loadAddrsAt solverInstrAt steps s =
          ramEmitLoadsFrom params (remaining + 1) i h := by
        have hloadsDef : ramEmitLoadsFrom params (remaining + 1) i h =
            evalLoadsOf params ⟨i, hi⟩ ++
              ramEmitLoadsFrom params remaining (i + 1) (by omega) := by
          simp [ramEmitLoadsFrom]
        dsimp [steps]
        rw [loadAddrsAt_add, honeTrace, hloadsOne, hloadsTail]
        rw [hloadsDef]
      have hstores : storeAddrsAt solverInstrAt steps s =
          List.range' (2 * i) (2 * (remaining + 1)) := by
        dsimp [steps]
        rw [storeAddrsAt_add, honeTrace, hstoresOne, hstoresTail,
          show 2 * (remaining + 1) = (2 * remaining + 1) + 1 by omega,
          List.range'_succ, List.range'_succ]
        rfl
      have hnewton : newtonEntriesAt solverInstrAt steps s = 0 := by
        dsimp [steps]
        rw [newtonEntriesAt_add, honeTrace, hnewtonOne, hnewtonTail]
      have hvisit913 : runningPcVisitsAt solverInstrAt 913 steps s = remaining + 1 := by
        dsimp [steps]
        rw [runningPcVisitsAt_add, honeTrace, honeVisit913, htailVisit913]
        omega
      have hprefix : SolverLoopSafe s steps := SolverLoopSafe.join honeTrace honePrefix htailPrefix
      have hsteps : steps ≤ 300 * (remaining + 1) := by
        have honeBound : oneSteps ≤ 300 := by dsimp [oneSteps]; omega
        dsimp [steps]
        omega
      refine ⟨steps, out, hsteps, htrace, houtPc, houtRun, houtLo, houtN,
        houtDiff, houtW, houtM, houtOne, houtE, houtAcc, houtOneData,
        houtInput, houtOutput, hloads, hstores, hnewton, hvisit913, hprefix⟩

/-- The false terminal guard and real halt after the last output pair. The
success terminal is identified by PC 907 (the zero solver exits elsewhere). -/
theorem ramEmitFinishAt905 {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 905)
    (hLo : s.ctrl rLo = s.ctrl rN) (hbd : CtrlBounded s) :
    ∃ out : RamState n w,
      runStepsAt solverInstrAt 3 s = out ∧
      out.pc = 907 ∧ out.st = RamStatus.exitZero ∧
      out.ctrl rLo = s.ctrl rLo ∧ out.ctrl rN = s.ctrl rN ∧
      out.input = s.input ∧ out.output = s.output ∧ CtrlBounded out ∧
      loadAddrsAt solverInstrAt 3 s = [] ∧
      storeAddrsAt solverInstrAt 3 s = [] ∧
      newtonEntriesAt solverInstrAt 3 s = 0 ∧
      ∀ q, q < 3 →
        (runStepsAt solverInstrAt q s).st = RamStatus.running ∧
        (runStepsAt solverInstrAt q s).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q s) := by
  have safe : SolverLoopSafe s 3 := by
    apply SolverLoopSafe.ofRunning (by rw [hpc]; decide) hbd
    intro q hq
    interval_cases q <;> simp +decide [runStepsAt,stepAt,ramNextPc,hrun,hpc,hLo]
  refine ⟨runStepsAt solverInstrAt 3 s,rfl,?_,?_,?_,?_,?_,?_,runStepsAt_ctrlBounded hbd,
    ?_,?_,?_,safe⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, newtonEntriesAt, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, true_and,
      hrun, hpc, solverInstrAt_905, solverInstrAt_906, solverInstrAt_907, hLo, lt_self_iff_false]

/-! ## Composition from the successful checker boundary

The checker has already evaluated every triangular coefficient when it
reaches PC 901. The following contract keeps that same state and evaluator
context, runs the streaming emitter, and takes its real halt. -/

/-- Continue a successful checker state at PC 901 through all output pairs
and the terminal halt. The checker prefix, four-instruction output setup,
pair loop and final halt are one charged trace. -/
theorem ramEmitSuccessFrom901 {n w e : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (params : CandidateBranch n (w - e))
    {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 901)
    (hflag : s.data dZero = ramCheckFlagEncoding w true)
    (hctx : RamCheckPersistent he Q params s)
    (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (out : RamState n w),
      steps ≤ 7 + 300 * n ∧
      runStepsAt solverInstrAt steps s = out ∧
      out.pc = 907 ∧ out.st = RamStatus.exitZero ∧
      out.ctrl rN = n ∧ out.input = packedInput Q ∧
      out.output = ramEmitOutputPrefix Q he.le he params n (Nat.le_refl n) ∧
      loadAddrsAt solverInstrAt steps s =
        ramEmitLoadsFrom params n 0 (by omega) ∧
      storeAddrsAt solverInstrAt steps s = List.range (2 * n) ∧
      newtonEntriesAt solverInstrAt steps s = 0 ∧
      runningPcVisitsAt solverInstrAt 913 steps s = n ∧
      ∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running ∧
        (runStepsAt solverInstrAt q s).pc < progLenSolver ∧
        CtrlBounded (runStepsAt solverInstrAt q s) := by
  have hflagOne : s.data dZero = BitVec.ofNat w 1 := by
    simpa [ramCheckFlagEncoding] using hflag
  obtain ⟨loopStart, hsetup, hsetupPc, hsetupRun, hsetupLo, hsetupTmp,
      hsetupInput, hsetupOutput, hsetupCtrlFrame, hsetupDataFrame,
      hsetupBounded, hsetupLoads, hsetupStores, hsetupNewton, hsetupPrefix⟩ :=
    ramEmitStartAt901 hw hrun hpc hflagOne hbd
  have hctxStart : RamCheckPersistent he Q params loopStart := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hctx.squareFacts, ?_, ?_⟩
    · rw [hsetupCtrlFrame rDiff (by decide) (by decide)]; exact hctx.tag
    · rw [hsetupCtrlFrame rW (by decide) (by decide)]; exact hctx.pivot
    · rw [hsetupCtrlFrame rM (by decide) (by decide)]; exact hctx.branchIndex
    · rw [hsetupCtrlFrame rN (by decide) (by decide)]; exact hctx.dimension
    · rw [hsetupCtrlFrame rOne (by decide) (by decide)]; exact hctx.one
    · rw [hsetupCtrlFrame rE (by decide) (by decide)]; exact hctx.content
    · rw [hsetupDataFrame dAcc (by decide)]; exact hctx.accumulator
    · rw [hsetupDataFrame dOne (by decide)]; exact hctx.scalar
    · rw [hsetupInput]; exact hctx.input
    · rw [hsetupOutput]; exact hctx.output
  obtain ⟨loopSteps, afterLoop, hloopBound, hloop, hloopPc, hloopRun,
      hloopLo, hloopN, hloopDiff, hloopW, hloopM, hloopOne, hloopE,
      hloopAcc, hloopScalar, hloopInput, hloopOutput, hloopLoads,
      hloopStores, hloopNewton, hloopVisit913, hloopPrefix⟩ :=
    ramEmitRows hn hw he Q params n 0 (by omega) (s := loopStart)
      hsetupRun hsetupPc hsetupLo hctxStart.dimension hctxStart.tag
      hctxStart.pivot hctxStart.branchIndex hctxStart.one hctxStart.content
      hctxStart.accumulator hctxStart.scalar hctxStart.squareFacts
      hctxStart.input (by
        rw [hctxStart.output]
        simp [ramEmitOutputPrefix, candidateEmitExpected])
      hsetupBounded
  have hloopBounded : CtrlBounded afterLoop := hloop ▸ runStepsAt_ctrlBounded hsetupBounded
  obtain ⟨out, hfinish, hfinishPc, hfinishStatus, hfinishLo, hfinishN,
      hfinishInput, hfinishOutput, hfinishBounded, hfinishLoads,
      hfinishStores, hfinishNewton, hfinishPrefix⟩ :=
    ramEmitFinishAt905 hloopRun hloopPc (by rw [hloopLo, hloopN])
      hloopBounded
  let tailSteps := 4 + loopSteps + 3
  have htail : runStepsAt solverInstrAt tailSteps s = out := by
    dsimp [tailSteps]
    rw [Nat.add_assoc, runStepsAt_add, runStepsAt_add, hsetup, hloop]
    exact hfinish
  have htotal : loadAddrsAt solverInstrAt tailSteps s =
      ramEmitLoadsFrom params n 0 (by omega) := by
    dsimp [tailSteps]
    rw [Nat.add_assoc, loadAddrsAt_add, loadAddrsAt_add, hsetup,
      hloop, hsetupLoads, hloopLoads, hfinishLoads]
    simp
  have hstores : storeAddrsAt solverInstrAt tailSteps s =
      List.range (2 * n) := by
    dsimp [tailSteps]
    rw [Nat.add_assoc, storeAddrsAt_add, storeAddrsAt_add, hsetup,
      hloop, hsetupStores, hloopStores, hfinishStores,
      List.range_eq_range']
    simp
  have hnewton : newtonEntriesAt solverInstrAt tailSteps s = 0 := by
    dsimp [tailSteps]
    rw [Nat.add_assoc, newtonEntriesAt_add, newtonEntriesAt_add,
      hsetup, hloop, hsetupNewton, hloopNewton, hfinishNewton]
  have hsetupVisit913 : runningPcVisitsAt solverInstrAt 913 4 s = 0 :=
    runningPcVisitsAt_eq_zero_of_stores_empty solverInstrAt 913 4
      (by rfl) (fun q hq => (hsetupPrefix q hq).1) hsetupStores
  have hfinishVisit913 : runningPcVisitsAt solverInstrAt 913 3 afterLoop = 0 :=
    runningPcVisitsAt_eq_zero_of_stores_empty solverInstrAt 913 3
      (by rfl) (fun q hq => (hfinishPrefix q hq).1) hfinishStores
  have hvisit913 : runningPcVisitsAt solverInstrAt 913 tailSteps s = n := by
    dsimp [tailSteps]
    rw [Nat.add_assoc, runningPcVisitsAt_add, hsetup,
      runningPcVisitsAt_add, hloop, hsetupVisit913,
      hloopVisit913, hfinishVisit913]
    omega
  have hprefix : SolverLoopSafe s tailSteps := by
    dsimp [tailSteps]
    rw [Nat.add_assoc]
    exact SolverLoopSafe.join hsetup hsetupPrefix (SolverLoopSafe.join hloop hloopPrefix hfinishPrefix)
  refine ⟨tailSteps, out, ?_, htail, hfinishPc, hfinishStatus,
    hfinishN.trans hloopN, hfinishInput.trans hloopInput,
    hfinishOutput.trans hloopOutput, htotal, hstores, hnewton,
    hvisit913, hprefix⟩
  · dsimp [tailSteps]
    omega

end Dyadic.RankOne
