module

public import Dyadic.RankOne.RamEval
public import Dyadic.RankOne.RamEvalGenCorrect
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-! ## Unified candidate-evaluation call

Composes one constructor evaluation segment (`918 → 1198`) with the return
dispatcher (`1198 → 847 / 872 / 911`). The checker/emission loops invoke
evaluation through this single contract, parameterized by the retained
`CandidateBranch` layout. -/

/-- Register `rDiff` tag encoding of a branch at evaluation entry. -/
def evalTagOf {n m : ℕ} : CandidateBranch n m → ℕ
  | .oddCross _ _ _ _ => 0
  | .diagonalZero _ _ => 1
  | .diagonalSquare _ _ _ s0 _ _ => if m - (s0 + s0) = 1 then 2 * s0 + 3 else 2 * s0 + 2

theorem evalTagOf_odd {n m : ℕ} (i j : Fin n) (t u : Rw m) :
    evalTagOf (.oddCross i j t u) = 0 := rfl

theorem evalTagOf_zero {n m : ℕ} (i : Fin n) (a : Rw m) :
    evalTagOf (.diagonalZero i a) = 1 := rfl

theorem evalTagOf_square {n m : ℕ} (piv sqp : Fin n) (a : Rw m) (s0 : ℕ)
    (h2s : s0 + s0 ≤ m) (r : Rw (m - (s0 + s0))) :
    evalTagOf (.diagonalSquare piv sqp a s0 h2s r) =
      if m - (s0 + s0) = 1 then 2 * s0 + 3 else 2 * s0 + 2 := rfl

/-- Pivot register (`rW`) contents for a branch at evaluation entry. -/
def evalPivOf {n m : ℕ} : CandidateBranch n m → Fin n
  | .oddCross i _ _ _ => i
  | .diagonalZero i _ => i
  | .diagonalSquare i _ _ _ _ _ => i

/-- Register `rM` contents for a branch at evaluation entry. -/
def evalMOf {n m : ℕ} : CandidateBranch n m → ℕ
  | .oddCross _ j _ _ => j.val
  | .diagonalZero _ _ => m
  | .diagonalSquare _ j _ _ _ _ => j.val

/-- Register `dAcc` contents (encoded) for a branch at evaluation entry. -/
def evalAccOf {n m : ℕ} : CandidateBranch n m → Rw m
  | .oddCross _ _ t _ => t
  | .diagonalZero _ a => a
  | .diagonalSquare _ _ a _ _ _ => a

/-- Exact input loads of one evaluation segment, per branch constructor. -/
def evalLoadsOf {n m : ℕ} :
    CandidateBranch n m → Fin n → List ℕ
  | .oddCross i j _ _, k =>
      [triAddr n i.val k.val, triAddr n j.val k.val, triAddr n i.val i.val,
       triAddr n i.val k.val]
  | .diagonalZero piv _, k => [triAddr n piv.val k.val]
  | .diagonalSquare piv sqp _ s0 _ _, k =>
      if m - (s0 + s0) = 1 then
        [triAddr n piv.val piv.val, triAddr n k.val k.val, triAddr n piv.val k.val,
         triAddr n piv.val k.val]
      else
        [triAddr n piv.val piv.val, triAddr n sqp.val k.val, triAddr n piv.val sqp.val,
         triAddr n piv.val k.val, triAddr n piv.val k.val]

/-- Branch-specific payload carried in the evaluator's scalar inverse slot. -/
def EvalOneSpec {n m w : ℕ} (params : CandidateBranch n m)
    (value : BitVec w) : Prop :=
  match params with
  | .oddCross _ _ _ u => value = enc w u
  | .diagonalZero _ _ => True
  | .diagonalSquare _ _ _ _ _ rInv => value = enc w rInv

/-- Composition of one evaluation segment (`918 → 1198`) with the return
dispatcher (`1198 → 847 / 872 / 911`). The segment conclusion is taken as a
hypothesis so each constructor segment plugs in directly. -/
theorem ramEvalCall_compose {n w e : ℕ} (he : e < w) {L : List ℕ} {v1 v2 : Rw (w - e)}
    {s : RamState n w} (hE : s.ctrl rE = e)
    (hseg : ∃ (steps : ℕ) (y : RamState n w), steps ≤ 280 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1198 ∧
      y.st = RamStatus.running ∧
      truncBV w (w - e) (y.data dX) = enc w v1 ∧
      truncBV w (w - e) (y.data dCell) = enc w v2 ∧
      loadAddrsAt solverInstrAt steps s = L ∧
      (∀ d : Fin 8, d ≠ dX → d ≠ dCell → d ≠ dOut → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rI → c ≠ rRowEnd → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 288 ∧
      runStepsAt solverInstrAt steps s = y ∧
      ((s.ctrl rCursor ≠ s.ctrl rLo ∧ y.pc = 847) ∨
        (s.ctrl rCursor = s.ctrl rLo ∧ s.data dTmp = 1 ∧ y.pc = 872) ∨
        (s.ctrl rCursor = s.ctrl rLo ∧ s.data dTmp ≠ 1 ∧ y.pc = 911)) ∧
      y.st = RamStatus.running ∧
      truncBV w (w - e) (y.data dX) = enc w v1 ∧
      truncBV w (w - e) (y.data dCell) = enc w v2 ∧
      y.data dCell = enc w v2 ∧
      loadAddrsAt solverInstrAt steps s = L ∧
      (∀ d : Fin 8, d ≠ dX → d ≠ dCell → d ≠ dOut → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rI → c ≠ rRowEnd → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  classical
  obtain ⟨s1, y1, hs1le, hfin1, hpc1, hst1, hvX1, hvC1, hloads1, hdata1, hctrl1,
    hstores1, hinput1, houtput1, hb1, hpre1, h711, h20481, hnewt1⟩ := hseg
  have hw : 1 ≤ w := by omega
  have hm1 : 1 ≤ w - e := by omega
  have hm2le : w - e ≤ w := by omega
  have hE1 : y1.ctrl rE = e := by
    rw [hctrl1 rE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    exact hE
  have hcur1 : y1.ctrl rCursor = s.ctrl rCursor :=
    hctrl1 rCursor (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have hlo1 : y1.ctrl rLo = s.ctrl rLo :=
    hctrl1 rLo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have htmp1 : y1.data dTmp = s.data dTmp :=
    hdata1 dTmp (by decide) (by decide) (by decide)
  obtain ⟨s2, y2, hs2le, hfin2, hexit2, hst2, hcell2, hdata2, hctrl2, hloads2,
    hstores2, hinput2, houtput2, hb2, hpre2, h712, h20482, hnewt2,
    _h8962, _h9182⟩ :=
    ramEvalReturn_correct hw he y1 hst1 hpc1 hE1 hb1
  have hidem : ∀ y : BitVec w, truncBV w (w - e) (truncBV w (w - e) y) =
      truncBV w (w - e) y := by
    intro y
    apply BitVec.eq_of_toNat_eq
    rw [truncBV_toNat hm1 hm2le, truncBV_toNat hm1 hm2le, Nat.mod_mod]
  refine ⟨s1 + s2, y2, by omega, by rw [runStepsAt_add, hfin1, hfin2], ?_, hst2, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hb2, ?_, ?_, ?_, ?_⟩
  · rcases hexit2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left
      exact ⟨fun h => h1 (by rw [hcur1, hlo1]; exact h), h2⟩
    · right; left
      exact ⟨by rw [← hcur1, ← hlo1]; exact h1, by rw [← htmp1]; exact h2, h3⟩
    · right; right
      exact ⟨by rw [← hcur1, ← hlo1]; exact h1,
        fun h => h2 (by rw [htmp1]; exact h), h3⟩
  · rw [hdata2 dX (by decide) (by decide)]
    exact hvX1
  · rw [hcell2, shl_shr_eq_truncBV he.le, hidem]
    exact hvC1
  · rw [hcell2, shl_shr_eq_truncBV he.le]
    exact hvC1
  · rw [loadAddrsAt_add, hfin1, hloads1, hloads2]
    simp
  · intro d hdX hdCell hdOut
    rw [hdata2 d hdCell hdOut, hdata1 d hdX hdCell hdOut]
  · intro c e1 e2 e3 e4 e5 e6 e7 e8
    rw [hctrl2 c e1, hctrl1 c e1 e2 e3 e4 e5 e6 e7 e8]
  · rw [storeAddrsAt_add, hfin1, hstores1, hstores2]
    simp
  · rw [hinput2, hinput1]
  · rw [houtput2, houtput1]
  · intro q hq
    by_cases hq1 : q < s1
    · exact hpre1 q hq1
    · rw [show q = s1 + (q - s1) by omega, runStepsAt_add, hfin1]
      exact hpre2 (q - s1) (by omega)
  · intro q hq
    by_cases hq1 : q < s1
    · exact h711 q hq1
    · rw [show q = s1 + (q - s1) by omega, runStepsAt_add, hfin1]
      exact h712 (q - s1) (by omega)
  · intro q hq
    by_cases hq1 : q < s1
    · exact h20481 q hq1
    · rw [show q = s1 + (q - s1) by omega, runStepsAt_add, hfin1]
      exact h20482 (q - s1) (by omega)
  · rw [newtonEntriesAt_add, hfin1, hnewt1, hnewt2, add_zero]

/-- Event-count composition for an evaluator body followed by its return
dispatcher. The body and dispatcher observations are hypotheses about the
same two adjacent prefixes; the theorem counts the actual concatenated
`runStepsAt` trace. -/
theorem ramEvalCall_compose_pcCounts {n w e : ℕ} (he : e < w)
    {s y1 : RamState n w} (bodySteps : ℕ)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 918)
    (hE : s.ctrl rE = e) (hBodyRun : runStepsAt solverInstrAt bodySteps s = y1)
    (hBodyRunning : y1.st = RamStatus.running)
    (hBodySteps : bodySteps ≤ 280) (hBodyPc : y1.pc = 1198)
    (hBodyE : y1.ctrl rE = e) (hBodyBounded : CtrlBounded y1)
    (hBodyNo896 : runningPcAvoids solverInstrAt 896 bodySteps s)
    (hBodyNo918Tail : ∀ q, 0 < q → q < bodySteps →
      (runStepsAt solverInstrAt q s).pc ≠ 918) :
    ∃ (steps : ℕ) (out : RamState n w),
      steps ≤ 288 ∧
      runStepsAt solverInstrAt steps s = out ∧
      runningPcVisitsAt solverInstrAt 918 steps s = 1 ∧
      runningPcVisitsAt solverInstrAt 896 steps s = 0 := by
  have hw : 1 ≤ w := by omega
  obtain ⟨returnSteps, out, hreturnBound, hreturn, _, hreturnRun,
      _, _, _, _, _, _, _, _, _, _, _, _,
      hreturnNo896, hreturnNo918⟩ :=
    ramEvalReturn_correct hw he y1 hBodyRunning hBodyPc hBodyE hBodyBounded
  have hbodyPositive : 0 < bodySteps := by
    by_contra h
    have hz : bodySteps = 0 := by omega
    subst bodySteps
    have hzy : s = y1 := by simpa [runStepsAt_zero] using hBodyRun
    have hbad : s.pc = 1198 := (congrArg RamState.pc hzy).trans hBodyPc
    omega
  have hbody918 : runningPcVisitsAt solverInstrAt 918 bodySteps s = 1 := by
    have htail : ∀ q, q < bodySteps - 1 →
        (runStepsAt solverInstrAt q (stepAt solverInstrAt s)).pc ≠ 918 := by
      intro q hq
      have hq' : 0 < q + 1 ∧ q + 1 < bodySteps := by omega
      have h := hBodyNo918Tail (q + 1) hq'.1 hq'.2
      simpa [runStepsAt_succ] using h
    have hone := runningPcVisitsAt_eq_one_of_pc solverInstrAt 918
      (t := bodySteps - 1) hrun hpc htail
    simpa [Nat.sub_add_cancel hbodyPositive] using hone
  have hrightNo896 : runningPcAvoids solverInstrAt 896 returnSteps
      (runStepsAt solverInstrAt bodySteps s) := by
    intro q hq
    simpa [hBodyRun] using hreturnNo896 q hq
  have hfullNo896 : runningPcAvoids solverInstrAt 896
      (bodySteps + returnSteps) s :=
    runningPcAvoids_add solverInstrAt 896 bodySteps returnSteps s hBodyNo896
      hrightNo896
  have hfull896 : runningPcVisitsAt solverInstrAt 896
      (bodySteps + returnSteps) s = 0 :=
    runningPcVisitsAt_eq_zero_of_pc_ne solverInstrAt 896
      (bodySteps + returnSteps) s hfullNo896
  have hreturn918 : runningPcVisitsAt solverInstrAt 918 returnSteps y1 = 0 :=
    runningPcVisitsAt_eq_zero_of_pc_ne solverInstrAt 918 returnSteps y1
      (fun q hq => hreturnNo918 q hq)
  refine ⟨bodySteps + returnSteps, out, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [runStepsAt_add, hBodyRun]
    exact hreturn
  · rw [runningPcVisitsAt_add, hBodyRun, hbody918, hreturn918, add_zero]
  · exact hfull896

/-- Event-count contract for the zero-diagonal evaluator call. Its body has
one input load; the finite trace theorem certifies the strict prefixes before
the existing return dispatcher is composed. -/
theorem ramEvalZeroCall_pcCounts {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) (piv k : Fin n)
    (aInv : Rw (w - e)) (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 918)
    (hDiff : s.ctrl rDiff = 1) (hW : s.ctrl rW = piv.val)
    (hM : s.ctrl rM = w - e) (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e) (hCur : s.ctrl rCursor = k.val)
    (hdAcc : s.data dAcc = enc w aInv) (hinput : s.input = packedInput Q)
    (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (out : RamState n w), steps ≤ 288 ∧
      runStepsAt solverInstrAt steps s = out ∧
      runningPcVisitsAt solverInstrAt 918 steps s = 1 ∧
      runningPcVisitsAt solverInstrAt 896 steps s = 0 := by
  obtain ⟨bodySteps, body, hbodySteps, hbody, hbodyPc, hbodyRun,
      _hbodyX, _hbodyM, hbodyLoads, _hdata, hctrl, hbodyStores, _hinput,
      _houtput, hbodyBounded, hbodyPrefix, _hbody71, _hbodyLt, _hnewton⟩ :=
    ramEvalZero_correct hn hw he Q piv k aInv s hrun hpc hDiff hW hM hN hOne
      hE hCur hdAcc hinput hbd
  have hbodyE : body.ctrl rE = e := by
    rw [hctrl rE (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
    exact hE
  have hbodyNo : runningPcAvoids solverInstrAt 896 bodySteps s ∧
      (∀ q, 0 < q → q < bodySteps →
        (runStepsAt solverInstrAt q s).pc ≠ 918) :=
    ramEvalBody_pcAvoids_oneLoad hpc hbody hbodyPc hbodyRun
      ⟨triAddr n piv.val k.val, hbodyLoads⟩ hbodyStores hbodyPrefix
  obtain ⟨steps, out, hsteps, hfinal, hvis918, hvis896⟩ :=
    ramEvalCall_compose_pcCounts he bodySteps hrun hpc hE hbody hbodyRun
      (by omega) hbodyPc hbodyE hbodyBounded hbodyNo.1 hbodyNo.2
  exact ⟨steps, out, hsteps, hfinal, hvis918, hvis896⟩

/-- One unified evaluation call at `918` for any retained branch. The
`hsq` hypothesis carries exactly the two facts about the general square
branch that the branch value alone does not record (positive residual
width and divisibility of the square pivot), both discharged once from
`computeBranch` in the end-to-end composition. -/
theorem ramEvalCall_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (params : CandidateBranch n (w - e)) (k : Fin n)
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 918)
    (hDiff : s.ctrl rDiff = evalTagOf params)
    (hW : s.ctrl rW = (evalPivOf params).val)
    (hM : s.ctrl rM = evalMOf params) (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e) (hCur : s.ctrl rCursor = k.val)
    (hdAcc : s.data dAcc = enc w (evalAccOf params))
    (hdOne : EvalOneSpec params (s.data dOne))
    (hsq : ∀ (piv sqp : Fin n) (aInv : Rw (w - e)) (s0 : ℕ) (h2s : s0 + s0 ≤ w - e)
        (rInv : Rw (w - e - (s0 + s0))),
      params = .diagonalSquare piv sqp aInv s0 h2s rInv →
      w - e - (s0 + s0) ≠ 1 →
      1 ≤ w - e - (s0 + s0) ∧
        2 ^ (s0 + s0) ∣ ((squareTarget (activeFormAt Q e he.le) piv) s(sqp, sqp)).val)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 288 ∧
      runStepsAt solverInstrAt steps s = y ∧
      ((s.ctrl rCursor ≠ s.ctrl rLo ∧ y.pc = 847) ∨
        (s.ctrl rCursor = s.ctrl rLo ∧ s.data dTmp = 1 ∧ y.pc = 872) ∨
        (s.ctrl rCursor = s.ctrl rLo ∧ s.data dTmp ≠ 1 ∧ y.pc = 911)) ∧
      y.st = RamStatus.running ∧
      truncBV w (w - e) (y.data dX) =
        enc w (evalLM (activeFormAt Q e he.le) params k).1 ∧
      truncBV w (w - e) (y.data dCell) =
        enc w (evalLM (activeFormAt Q e he.le) params k).2 ∧
      y.data dCell = enc w (evalLM (activeFormAt Q e he.le) params k).2 ∧
      loadAddrsAt solverInstrAt steps s = evalLoadsOf params k ∧
      (∀ d : Fin 8, d ≠ dX → d ≠ dCell → d ≠ dOut → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rI → c ≠ rRowEnd → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  classical
  cases params with
  | oddCross i j t u =>
      obtain ⟨s1, y1, hs1, hfin1, hpc1, hst1, hvX1, hvC1, hloads1, hdata1, hctrl1,
        hstores1, hinput1, houtput1, hb1, hpre1, h711, h20481, hnewt1⟩ :=
        ramEvalOdd_correct hn hw he Q i j k t u s hrun hpc hDiff hW hM hN hOne hE hCur
          hdAcc hdOne hinput hbd
      obtain ⟨s2, y2, hs2, hfin2, hexit2, hst2, hvX2, hvC2, hcanon2, hloads2, hdata2, hctrl2,
        hstores2, hinput2, houtput2, hb2, hpre2, h712, h20482, hnewt2⟩ :=
        ramEvalCall_compose he hE ⟨s1, y1, by omega, hfin1, hpc1, hst1, hvX1, hvC1,
          hloads1, hdata1, hctrl1, hstores1, hinput1, houtput1, hb1, hpre1, h711,
          h20481, hnewt1⟩
      exact ⟨s2, y2, hs2, hfin2, hexit2, hst2, hvX2, hvC2, hcanon2, hloads2, hdata2, hctrl2,
        hstores2, hinput2, houtput2, hb2, hpre2, h712, h20482, hnewt2⟩
  | diagonalZero piv aInv =>
      obtain ⟨s1, y1, hs1, hfin1, hpc1, hst1, hvX1, hvC1, hloads1, hdata1, hctrl1,
        hstores1, hinput1, houtput1, hb1, hpre1, h711, h20481, hnewt1⟩ :=
        ramEvalZero_correct hn hw he Q piv k aInv s hrun hpc hDiff hW hM hN hOne hE hCur
          hdAcc hinput hbd
      obtain ⟨s2, y2, hs2, hfin2, hexit2, hst2, hvX2, hvC2, hcanon2, hloads2, hdata2, hctrl2,
        hstores2, hinput2, houtput2, hb2, hpre2, h712, h20482, hnewt2⟩ :=
        ramEvalCall_compose he hE ⟨s1, y1, by omega, hfin1, hpc1, hst1, hvX1, hvC1,
          hloads1, hdata1, hctrl1, hstores1, hinput1, houtput1, hb1, hpre1, h711,
          h20481, hnewt1⟩
      exact ⟨s2, y2, hs2, hfin2, hexit2, hst2, hvX2, hvC2, hcanon2, hloads2, hdata2, hctrl2,
        hstores2, hinput2, houtput2, hb2, hpre2, h712, h20482, hnewt2⟩
  | diagonalSquare piv sqp aInv s0 h2s rInv =>
      by_cases hres : w - e - (s0 + s0) = 1
      · have hDiff' : s.ctrl rDiff = 2 * s0 + 3 := by
          rw [hDiff, evalTagOf_square, ite_eq_left hres]
        obtain ⟨s1, y1, hs1, hfin1, hpc1, hst1, hvX1, hvC1, hloads1, hdata1, hctrl1,
          hstores1, hinput1, houtput1, hb1, hpre1, h711, h20481, hnewt1⟩ :=
          ramEvalSquareRes1_correct hn hw he Q piv sqp k s0 h2s hres aInv rInv s hrun hpc
            hDiff' hW hM hN hOne hE hCur hdAcc hinput hbd
        obtain ⟨s2, y2, hs2, hfin2, hexit2, hst2, hvX2, hvC2, hcanon2, hloads2, hdata2, hctrl2,
          hstores2, hinput2, houtput2, hb2, hpre2, h712, h20482, hnewt2⟩ :=
          ramEvalCall_compose he hE ⟨s1, y1, by omega, hfin1, hpc1, hst1, hvX1, hvC1,
            hloads1, hdata1, hctrl1, hstores1, hinput1, houtput1, hb1, hpre1, h711,
            h20481, hnewt1⟩
        refine ⟨s2, y2, hs2, hfin2, hexit2, hst2, hvX2, hvC2, hcanon2, ?_, hdata2, hctrl2,
          hstores2, hinput2, houtput2, hb2, hpre2, h712, h20482, hnewt2⟩
        rw [hloads2]
        show [triAddr n piv.val piv.val, triAddr n k.val k.val, triAddr n piv.val k.val,
            triAddr n piv.val k.val] =
          (if w - e - (s0 + s0) = 1 then
            [triAddr n piv.val piv.val, triAddr n k.val k.val, triAddr n piv.val k.val,
             triAddr n piv.val k.val]
           else
            [triAddr n piv.val piv.val, triAddr n sqp.val k.val, triAddr n piv.val sqp.val,
             triAddr n piv.val k.val, triAddr n piv.val k.val])
        rw [ite_eq_left hres]
      · have hDiff' : s.ctrl rDiff = 2 * s0 + 2 := by
          rw [hDiff, evalTagOf_square, ite_eq_right hres]
        obtain ⟨hr1', hdiv'⟩ := hsq piv sqp aInv s0 h2s rInv rfl hres
        obtain ⟨s1, y1, hs1, hfin1, hpc1, hst1, hvX1, hvC1, hloads1, hdata1, hctrl1,
          hstores1, hinput1, houtput1, hb1, hpre1, h711, h20481, hnewt1⟩ :=
          ramEvalSquareGen_correct hn hw he Q piv sqp k s0 h2s hres hr1' hdiv' aInv rInv
            s hrun hpc hDiff' hW hM hN hOne hE hCur hdAcc hdOne hinput hbd
        obtain ⟨s2, y2, hs2, hfin2, hexit2, hst2, hvX2, hvC2, hcanon2, hloads2, hdata2, hctrl2,
          hstores2, hinput2, houtput2, hb2, hpre2, h712, h20482, hnewt2⟩ :=
          ramEvalCall_compose he hE ⟨s1, y1, by omega, hfin1, hpc1, hst1, hvX1, hvC1,
            hloads1, hdata1, hctrl1, hstores1, hinput1, houtput1, hb1, hpre1, h711,
            h20481, hnewt1⟩
        refine ⟨s2, y2, hs2, hfin2, hexit2, hst2, hvX2, hvC2, hcanon2, ?_, hdata2, hctrl2,
          hstores2, hinput2, houtput2, hb2, hpre2, h712, h20482, hnewt2⟩
        rw [hloads2]
        show [triAddr n piv.val piv.val, triAddr n sqp.val k.val, triAddr n piv.val sqp.val,
            triAddr n piv.val k.val, triAddr n piv.val k.val] =
          (if w - e - (s0 + s0) = 1 then
            [triAddr n piv.val piv.val, triAddr n k.val k.val, triAddr n piv.val k.val,
             triAddr n piv.val k.val]
           else
            [triAddr n piv.val piv.val, triAddr n sqp.val k.val, triAddr n piv.val sqp.val,
             triAddr n piv.val k.val, triAddr n piv.val k.val])
        rw [ite_eq_right hres]

end Dyadic.RankOne
