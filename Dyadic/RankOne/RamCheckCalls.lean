module

public import Dyadic.RankOne.RamCheckCells
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-! ## Composed checker calls

These wrappers compose the real evaluator call with one local checker cell.
Keeping this layer separate from the loop induction keeps the latter from
unfolding the evaluator or cell-level machine traces.
-/

def ramCheckDiagonalCallDataClobbers : Finset (Fin 8) :=
  {dTmp} ∪ ramCheckEvalDataClobbers ∪ ramCheckCellDataClobbers

def ramCheckDiagonalCallCtrlClobbers : Finset (Fin 16) :=
  {rCond} ∪ ramCheckEvalCtrlClobbers ∪ ramCheckCellCtrlClobbers

def ramCheckCrossCallDataClobbers : Finset (Fin 8) :=
  ramCheckEvalDataClobbers ∪ ramCheckCrossCellDataClobbers

def ramCheckCrossCallCtrlClobbers : Finset (Fin 16) :=
  {rCond} ∪ ramCheckEvalCtrlClobbers ∪ ramCheckCrossCellCtrlClobbers

def evalSquareHalfOf {n m : ℕ} : CandidateBranch n m → ℕ
  | .oddCross _ _ _ _ => 0
  | .diagonalZero _ _ => 0
  | .diagonalSquare _ _ _ s _ _ => s

/-- A diagonal-square branch returned by `computeParamsAt` has positive
residual precision, and its selected square pivot is divisible by the
corresponding power of two. This is the sole generic-square premise needed by
the on-demand evaluator. -/
theorem computeParamsAt_diagonalSquare_spec {n w e : ℕ}
    (he : e < w) (Q : FormalQuadraticForm n w)
    (i j : Fin n) (aInv : Rw (w - e)) (s : ℕ)
    (h2s : s + s ≤ w - e)
    (rInv : Rw (w - e - (s + s)))
    (hparams : computeParamsAt Q e (le_of_lt he) =
      some (.diagonalSquare i j aInv s h2s rInv)) :
    1 ≤ w - e - (s + s) ∧
      2 ^ (s + s) ∣
        ((squareTarget (activeFormAt Q e he.le) i) s(j, j)).val := by
  let m := w - e
  let P := activeFormAt Q e he.le
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hbranch : computeBranch P =
      some (.diagonalSquare i j aInv s h2s rInv) := by
    simpa [computeParamsAt, Nat.ne_of_lt he, P] using hparams
  unfold computeBranch at hbranch
  simp only [firstOddCrossExec_eq, firstOddDiagonalExec_eq,
    firstMinDiagonalExec_eq] at hbranch
  cases hcross : firstOddCross? P with
  | some pair => simp [hcross] at hbranch
  | none =>
    cases hdiag : firstOddDiagonal? P with
    | none => simp [hcross, hdiag] at hbranch
    | some piv =>
      let S := squareTarget P piv
      let d := diagonalContent S
      have hbranch' := hbranch
      simp only [hcross, hdiag] at hbranch'
      by_cases hdm : d = m
      · have hdm' : diagonalContent (squareTarget P piv) = w - e := by
          simpa [S, d, m] using hdm
        simp only [dite_eq_left hdm'] at hbranch'
        simp at hbranch'
      · have hdm' : diagonalContent (squareTarget P piv) ≠ w - e := by
          simpa [S, d, m] using hdm
        simp only [dite_eq_right hdm'] at hbranch'
        by_cases hodd : d % 2 = 1
        · have hodd' : diagonalContent (squareTarget P piv) % 2 = 1 := by
            simpa [S, d] using hodd
          simp only [dite_eq_left hodd'] at hbranch'
          simp at hbranch'
        · have hodd' : diagonalContent (squareTarget P piv) % 2 ≠ 1 := by
            simpa [S, d] using hodd
          simp only [dite_eq_right hodd'] at hbranch'
          have hdle : d ≤ m := by
            dsimp [d, S, P, m]
            exact diagonalContent_le_width (squareTarget (activeFormAt Q e he.le) piv)
          have hdlt : d < m := by omega
          cases hmin : firstMinDiagonal? S d with
          | none => rw [hmin] at hbranch'; simp at hbranch'
          | some k =>
            have hmin' : firstMinDiagonal? (squareTarget P piv)
                (diagonalContent (squareTarget P piv)) = some k := by
              simpa [S, d] using hmin
            rw [hmin'] at hbranch'
            have hbranchEq : CandidateBranch.diagonalSquare piv k
                  (newtonInverse m (P s(piv, piv))) (d / 2)
                  (by omega)
                  (newtonOddSquareInverse (m - (d / 2 + d / 2))
                    ((fun p => exactDivPowTwo (by omega) (S p)) s(k, k))) =
                CandidateBranch.diagonalSquare i j aInv s h2s rInv :=
              Option.some.inj hbranch'
            have hpiv : piv = i := by
              have h := congrArg evalPivOf hbranchEq
              simpa [evalPivOf] using h
            have hkval : k.val = j.val := by
              have h := congrArg evalMOf hbranchEq
              simpa [evalMOf] using h
            have hk : k = j := Fin.ext hkval
            have hh : d / 2 = s := by
              have h := congrArg evalSquareHalfOf hbranchEq
              simpa [evalSquareHalfOf] using h
            have heven : d % 2 = 0 := by omega
            have hds : d = s + s := by omega
            have hscan : firstMinDiagonal? S d = some k := hmin
            have htest := triangleFindDiagonal?_some_spec
              (fun t : Fin n => decide (dyadicVal (S s(t, t)) = d))
              (by simpa [firstMinDiagonal?] using hscan)
            have hval : dyadicVal (S s(k, k)) = d := of_decide_eq_true htest
            have hdvd : 2 ^ d ∣ (S s(k, k)).val :=
              (powTwo_dvd_val_iff_le_dyadicVal hm hdle (S s(k, k))).mpr
                (by rw [hval])
            have hdiv : 2 ^ (s + s) ∣ (S s(k, k)).val := by
              rwa [← hds]
            refine ⟨?_, ?_⟩
            · rw [← hds]
              omega
            · simpa [S, P, m, hpiv, hk] using hdiv

/-- The square setup's residual-width comparison chooses exactly the tag
computed by `evalTagOf`. The parameter theorem also supplies the positive
residual and divisibility facts consumed by the generic-square evaluator. -/
theorem ramCheckSquareFromEntry_tagged {n w e : ℕ}
    (he : e < w) (Q : FormalQuadraticForm n w)
    (piv sqp : Fin n) (aInv : Rw (w - e)) (s0 : ℕ)
    (h2s : s0 + s0 ≤ w - e)
    (rInv : Rw (w - e - (s0 + s0)))
    {entry : RamState n w}
    (hrun : entry.st = RamStatus.running) (hpc : entry.pc = 760)
    (hDiff : entry.ctrl rDiff = 2) (hM : entry.ctrl rM = w - e)
    (hLo : entry.ctrl rLo = s0) (hOne : entry.ctrl rOne = 1)
    (hparams : computeParamsAt Q e (le_of_lt he) =
      some (.diagonalSquare piv sqp aInv s0 h2s rInv))
    (hbd : CtrlBounded entry) :
    ∃ y, RamSegmentContract entry y 16 [] ramCheckSquareUnequalDataClobbers
      ramCheckSquareEntryCtrlClobbers ∧ y.pc = 791 ∧
      y.ctrl rDiff = evalTagOf
        (.diagonalSquare piv sqp aInv s0 h2s rInv) ∧
      y.ctrl rLo = 0 ∧ y.data dZero = BitVec.ofNat w 1 ∧
      1 ≤ w - e - (s0 + s0) ∧
      2 ^ (s0 + s0) ∣
        ((squareTarget (activeFormAt Q e he.le) piv) s(sqp, sqp)).val ∧
      y.ctrl rW = entry.ctrl rI ∧ y.ctrl rM = entry.ctrl rRowEnd := by
  have hsquare := computeParamsAt_diagonalSquare_spec he Q piv sqp aInv s0
    h2s rInv hparams
  have hcmp_iff : 2 * s0 + 1 = w - e ↔ w - e - (s0 + s0) = 1 := by
    omega
  obtain hsetup | hsetup := ramCheckSquareFromEntry hrun hpc hDiff
    (by rw [hLo]; omega) hOne hbd
  · rcases hsetup with ⟨y, hcontract, hselect, hypc, htag, hlo, hzero,
      hWOut, hMOut⟩
    have hres : w - e - (s0 + s0) ≠ 1 := by
      intro hr
      have heq := hcmp_iff.mpr hr
      apply hselect
      rw [hLo, hM]
      exact heq
    refine ⟨y, hcontract, hypc, ?_, hlo, hzero, hsquare.1, hsquare.2,
      hWOut, hMOut⟩
    rw [evalTagOf_square, ite_eq_right hres]
    rw [hLo] at htag
    exact htag
  · rcases hsetup with ⟨y, hcontract, hselect, hypc, htag, hlo, hzero,
      hWOut, hMOut⟩
    have hres : w - e - (s0 + s0) = 1 := by
      apply hcmp_iff.mp
      rw [hLo, hM] at hselect
      exact hselect
    refine ⟨y, hcontract, hypc, ?_, hlo, hzero, hsquare.1, hsquare.2,
      hWOut, hMOut⟩
    rw [evalTagOf_square, ite_eq_left hres]
    rw [hLo] at htag
    exact htag

/-- Run the diagonal evaluator and its diagonal coefficient check as one
composable call, beginning at the PC 799 diagonal dispatch. -/
theorem ramCheckDiagonalEvalCell {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w)
    (params : CandidateBranch n (w - e)) (i : Fin n) (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 799)
    (hDiff : s.ctrl rDiff = evalTagOf params)
    (hW : s.ctrl rW = (evalPivOf params).val)
    (hM : s.ctrl rM = evalMOf params) (hN : s.ctrl rN = n)
    (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hLo : s.ctrl rLo = i.val) (hCursor : s.ctrl rCursor = i.val)
    (hdAcc : s.data dAcc = enc w (evalAccOf params))
    (hdOne : EvalOneSpec params (s.data dOne))
    (hsq : ∀ (piv sqp : Fin n) (aInv : Rw (w - e)) (s0 : ℕ)
        (h2s : s0 + s0 ≤ w - e) (rInv : Rw (w - e - (s0 + s0))),
      params = .diagonalSquare piv sqp aInv s0 h2s rInv →
      w - e - (s0 + s0) ≠ 1 →
      1 ≤ w - e - (s0 + s0) ∧
        2 ^ (s0 + s0) ∣
          ((squareTarget (activeFormAt Q e he.le) piv) s(sqp, sqp)).val)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ steps y, steps ≤ 319 ∧
      RamSegmentContract s y steps
        (evalLoadsOf params i ++ [triAddr n i.val i.val])
        ramCheckDiagonalCallDataClobbers ramCheckDiagonalCallCtrlClobbers ∧
      y.pc = 795 ∧ y.ctrl rCursor = i.val + 1 ∧
      (y.data dZero = if
        (evalLM (activeFormAt Q e he.le) params i).1 *
          (evalLM (activeFormAt Q e he.le) params i).2 =
            activeFormAt Q e he.le s(i, i)
        then s.data dZero else BitVec.ofNat w 0) ∧
      truncBV w (w - e) (y.data dSh1) =
        enc w ((evalLM (activeFormAt Q e he.le) params i).1) ∧
      truncBV w (w - e) (y.data dTmp) =
        enc w ((evalLM (activeFormAt Q e he.le) params i).2) := by
  have heq : s.ctrl rCursor = s.ctrl rLo := by rw [hCursor, hLo]
  obtain ⟨entry, hentry, hentryPc, hmarker⟩ :=
    ramCheckDiagonalEvalEntry hrun hpc heq hbd
  have hentryDiff : entry.ctrl rDiff = evalTagOf params := by
    rw [hentry.ctrlFrame rDiff (by decide)]
    exact hDiff
  have hentryW : entry.ctrl rW = (evalPivOf params).val := by
    rw [hentry.ctrlFrame rW (by decide)]
    exact hW
  have hentryM : entry.ctrl rM = evalMOf params := by
    rw [hentry.ctrlFrame rM (by decide)]
    exact hM
  have hentryN : entry.ctrl rN = n := by
    rw [hentry.ctrlFrame rN (by decide)]
    exact hN
  have hentryOne : entry.ctrl rOne = 1 := by
    rw [hentry.ctrlFrame rOne (by decide)]
    exact hOne
  have hentryE : entry.ctrl rE = e := by
    rw [hentry.ctrlFrame rE (by decide)]
    exact hE
  have hentryLo : entry.ctrl rLo = i.val := by
    rw [hentry.ctrlFrame rLo (by decide)]
    exact hLo
  have hentryCursor : entry.ctrl rCursor = i.val := by
    rw [hentry.ctrlFrame rCursor (by decide)]
    exact hCursor
  have hentryAcc : entry.data dAcc = enc w (evalAccOf params) := by
    rw [hentry.dataFrame dAcc (by decide)]
    exact hdAcc
  have hentryOneData : EvalOneSpec params (entry.data dOne) := by
    cases params with
    | oddCross a b x y =>
        change entry.data dOne = enc w y
        rw [hentry.dataFrame dOne (by decide)]
        change s.data dOne = enc w y at hdOne
        exact hdOne
    | diagonalZero a x => trivial
    | diagonalSquare a b x sh hs inv =>
        change entry.data dOne = enc w inv
        rw [hentry.dataFrame dOne (by decide)]
        change s.data dOne = enc w inv at hdOne
        exact hdOne
  have heval := ramCheckEvalSegment hn hw he Q params i entry
    hentry.endpointRunning hentryPc hentryDiff hentryW hentryM hentryN
    hentryOne hentryE hentryCursor hentryAcc hentryOneData hsq
    (hentry.inputPreserved.trans hinput) hentry.endpointBounded
  obtain ⟨evalSteps, evaluated, hevalSteps, hevalContract, hevalRet,
      hevalX, hevalCell, _hevalCellCanonical⟩ := heval
  rcases hevalRet with hoff | ⟨hdiag, hmark, hevalPc⟩ |
    ⟨hdiag, hnotmark, hfailPc⟩
  · have heqEntry : entry.ctrl rCursor = entry.ctrl rLo := by
      rw [hentryCursor, hentryLo]
    exact False.elim (hoff.1 heqEntry)
  · have hcursorLo : evaluated.ctrl rCursor = i.val := by
      rw [hevalContract.ctrlFrame rCursor (by decide)]
      exact hentryCursor
    have hrowLo : evaluated.ctrl rLo = i.val := by
      rw [hevalContract.ctrlFrame rLo (by decide)]
      exact hentryLo
    have hevalN : evaluated.ctrl rN = n := by
      rw [hevalContract.ctrlFrame rN (by decide)]
      exact hentryN
    have hevalOne : evaluated.ctrl rOne = 1 := by
      rw [hevalContract.ctrlFrame rOne (by decide)]
      exact hentryOne
    have hevalE : evaluated.ctrl rE = e := by
      rw [hevalContract.ctrlFrame rE (by decide)]
      exact hentryE
    have hleft : truncBV w (w - e) (evaluated.data dX) =
        enc w (evalLM (activeFormAt Q e he.le) params i).1 := hevalX
    have hright : truncBV w (w - e) (evaluated.data dCell) =
        enc w (evalLM (activeFormAt Q e he.le) params i).2 := hevalCell
    obtain ⟨cellSteps, out, hcellSteps, hcell, hcellPc, hcellCursor,
        hflag, hsaveL, ⟨hsaveR, hcellVisit⟩⟩ :=
      ramCheckDiagonalCell hn hw he Q params i evaluated
        hevalContract.endpointRunning hevalPc hevalN hevalOne hevalE
        hrowLo hcursorLo
        (hevalContract.inputPreserved.trans
          (hentry.inputPreserved.trans hinput))
        hevalContract.endpointBounded hleft hright
    let hfirst := ramSegmentContract_trans hentry hevalContract
    let htotal := ramSegmentContract_trans hfirst hcell
    have hevalZero : evaluated.data dZero = s.data dZero := by
      rw [hevalContract.dataFrame dZero (by decide)]
      exact hentry.dataFrame dZero (by decide)
    have hcontract : RamSegmentContract s out (4 + evalSteps + cellSteps)
        (evalLoadsOf params i ++ [triAddr n i.val i.val])
        ramCheckDiagonalCallDataClobbers ramCheckDiagonalCallCtrlClobbers := by
      simpa [ramCheckDiagonalCallDataClobbers,
        ramCheckDiagonalCallCtrlClobbers, ramCheckCellDataClobbers,
        ramCheckCellCtrlClobbers, ramCheckCompareDataClobbers,
        ramCheckCompareCtrlClobbers, ramCheckTargetCtrlClobbers] using htotal
    refine ⟨4 + evalSteps + cellSteps, out, ?_, hcontract,
      hcellPc, hcellCursor, ?_, ?_, ?_⟩
    · omega
    · simpa [hevalZero] using hflag
    · rw [hsaveL]
      exact hevalX
    · rw [hsaveR]
      exact hevalCell
  · have : entry.data dTmp = BitVec.ofNat w 1 := hmarker
    exact False.elim (hnotmark (by simpa using this))

/-- Run an off-diagonal evaluator call and cross-coefficient comparison. The
first factor pair remains in its two cache words across evaluation of `j`. -/
theorem ramCheckCrossEvalCell {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w)
    (params : CandidateBranch n (w - e)) (i j : Fin n) (s : RamState n w)
    (hij : i.val < j.val)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 799)
    (hDiff : s.ctrl rDiff = evalTagOf params)
    (hW : s.ctrl rW = (evalPivOf params).val)
    (hM : s.ctrl rM = evalMOf params) (hN : s.ctrl rN = n)
    (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hLo : s.ctrl rLo = i.val) (hCursor : s.ctrl rCursor = j.val)
    (hdAcc : s.data dAcc = enc w (evalAccOf params))
    (hdOne : EvalOneSpec params (s.data dOne))
    (hcacheL : truncBV w (w - e) (s.data dSh1) =
      enc w (evalLM (activeFormAt Q e he.le) params i).1)
    (hcacheR : truncBV w (w - e) (s.data dTmp) =
      enc w (evalLM (activeFormAt Q e he.le) params i).2)
    (hsq : ∀ (piv sqp : Fin n) (aInv : Rw (w - e)) (s0 : ℕ)
        (h2s : s0 + s0 ≤ w - e) (rInv : Rw (w - e - (s0 + s0))),
      params = .diagonalSquare piv sqp aInv s0 h2s rInv →
      w - e - (s0 + s0) ≠ 1 →
      1 ≤ w - e - (s0 + s0) ∧
        2 ^ (s0 + s0) ∣
          ((squareTarget (activeFormAt Q e he.le) piv) s(sqp, sqp)).val)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ steps y, steps ≤ 319 ∧
      RamSegmentContract s y steps
        (evalLoadsOf params j ++ [triAddr n i.val j.val])
        ramCheckCrossCallDataClobbers ramCheckCrossCallCtrlClobbers ∧
      y.pc = 795 ∧ y.ctrl rCursor = j.val + 1 ∧
      (y.data dZero = if
        (evalLM (activeFormAt Q e he.le) params i).1 *
            (evalLM (activeFormAt Q e he.le) params j).2 +
          (evalLM (activeFormAt Q e he.le) params j).1 *
            (evalLM (activeFormAt Q e he.le) params i).2 =
              activeFormAt Q e he.le s(i, j)
        then s.data dZero else BitVec.ofNat w 0) ∧
      y.data dSh1 = s.data dSh1 ∧ y.data dTmp = s.data dTmp := by
  have hneq : s.ctrl rCursor ≠ s.ctrl rLo := by rw [hCursor, hLo]; omega
  obtain ⟨entry, hentry, hentryPc, hentryCond, hentryCursor, hentryLo⟩ :=
    ramCheckOffDiagonalEvalEntry hrun hpc hneq hbd
  have hentryDiff : entry.ctrl rDiff = evalTagOf params := by
    rw [hentry.ctrlFrame rDiff (by decide)]
    exact hDiff
  have hentryW : entry.ctrl rW = (evalPivOf params).val := by
    rw [hentry.ctrlFrame rW (by decide)]
    exact hW
  have hentryM : entry.ctrl rM = evalMOf params := by
    rw [hentry.ctrlFrame rM (by decide)]
    exact hM
  have hentryN : entry.ctrl rN = n := by
    rw [hentry.ctrlFrame rN (by decide)]
    exact hN
  have hentryOne : entry.ctrl rOne = 1 := by
    rw [hentry.ctrlFrame rOne (by decide)]
    exact hOne
  have hentryE : entry.ctrl rE = e := by
    rw [hentry.ctrlFrame rE (by decide)]
    exact hE
  have hentryAcc : entry.data dAcc = enc w (evalAccOf params) := by
    rw [hentry.dataFrame dAcc (by decide)]
    exact hdAcc
  have hentryOneData : EvalOneSpec params (entry.data dOne) := by
    cases params with
    | oddCross a b x y =>
        change entry.data dOne = enc w y
        rw [hentry.dataFrame dOne (by decide)]
        change s.data dOne = enc w y at hdOne
        exact hdOne
    | diagonalZero a x => trivial
    | diagonalSquare a b x sh hs inv =>
        change entry.data dOne = enc w inv
        rw [hentry.dataFrame dOne (by decide)]
        change s.data dOne = enc w inv at hdOne
        exact hdOne
  have hentryRow : entry.ctrl rLo = i.val := by rw [hentryLo, hLo]
  have hentryCol : entry.ctrl rCursor = j.val := by rw [hentryCursor, hCursor]
  have heval := ramCheckEvalSegment hn hw he Q params j entry
    hentry.endpointRunning hentryPc hentryDiff hentryW hentryM hentryN
    hentryOne hentryE hentryCol hentryAcc hentryOneData hsq
    (hentry.inputPreserved.trans hinput) hentry.endpointBounded
  obtain ⟨evalSteps, evaluated, hevalSteps, hevalContract, hevalRet,
      hevalX, hevalCell, _hevalCellCanonical⟩ := heval
  rcases hevalRet with hoff | hdiag | hfail
  · have hrow : entry.ctrl rLo = i.val := by rw [hentryLo, hLo]
    have hcol : entry.ctrl rCursor = j.val := by rw [hentryCursor, hCursor]
    have hEvalLo : evaluated.ctrl rLo = i.val := by
      rw [hevalContract.ctrlFrame rLo (by decide), hrow]
    have hEvalCursor : evaluated.ctrl rCursor = j.val := by
      rw [hevalContract.ctrlFrame rCursor (by decide), hcol]
    have hEvalN : evaluated.ctrl rN = n := by
      rw [hevalContract.ctrlFrame rN (by decide)]
      exact hentryN
    have hEvalOne : evaluated.ctrl rOne = 1 := by
      rw [hevalContract.ctrlFrame rOne (by decide)]
      exact hentryOne
    have hEvalE : evaluated.ctrl rE = e := by
      rw [hevalContract.ctrlFrame rE (by decide)]
      exact hentryE
    have hEvalCacheL : truncBV w (w - e) (evaluated.data dSh1) =
        enc w (evalLM (activeFormAt Q e he.le) params i).1 := by
      rw [hevalContract.dataFrame dSh1 (by decide), hentry.dataFrame dSh1 (by decide)]
      exact hcacheL
    have hEvalCacheR : truncBV w (w - e) (evaluated.data dTmp) =
        enc w (evalLM (activeFormAt Q e he.le) params i).2 := by
      rw [hevalContract.dataFrame dTmp (by decide), hentry.dataFrame dTmp (by decide)]
      exact hcacheR
    obtain ⟨cellSteps, out, hcellSteps, hcell, hcellPc, hcellCursor,
        hflag, hcellVisit⟩ :=
      ramCheckCrossCell hn hw he Q params i j evaluated
        hevalContract.endpointRunning hoff.2 hEvalN hEvalOne hEvalE
        hEvalLo hEvalCursor (hevalContract.inputPreserved.trans
          (hentry.inputPreserved.trans hinput)) hevalContract.endpointBounded
        hEvalCacheL hEvalCacheR hevalX hevalCell
    let hfirst := ramSegmentContract_trans hentry hevalContract
    let htotal := ramSegmentContract_trans hfirst hcell
    have hEvalZero : evaluated.data dZero = s.data dZero := by
      rw [hevalContract.dataFrame dZero (by decide)]
      exact hentry.dataFrame dZero (by decide)
    have hcontract : RamSegmentContract s out (3 + evalSteps + cellSteps)
        (evalLoadsOf params j ++ [triAddr n i.val j.val])
        ramCheckCrossCallDataClobbers ramCheckCrossCallCtrlClobbers := by
      simpa [ramCheckCrossCallDataClobbers, ramCheckCrossCallCtrlClobbers,
        ramCheckCrossCellDataClobbers, ramCheckCrossCellCtrlClobbers,
        ramCheckCompareDataClobbers, ramCheckCompareCtrlClobbers,
        ramCheckCrossTargetCtrlClobbers] using htotal
    have hcacheOutL : out.data dSh1 = s.data dSh1 :=
      htotal.dataFrame dSh1 (by decide)
    have hcacheOutR : out.data dTmp = s.data dTmp :=
      htotal.dataFrame dTmp (by decide)
    refine ⟨3 + evalSteps + cellSteps, out, ?_, hcontract, hcellPc,
      hcellCursor, ?_, hcacheOutL, hcacheOutR⟩
    · omega
    · simpa [hEvalZero] using hflag
  · have hEq : entry.ctrl rCursor = entry.ctrl rLo := by
      rcases hdiag with ⟨hEq, _, _⟩
      exact hEq
    have hrow := hentryRow
    have hcol := hentryCol
    omega
  · have hEq : entry.ctrl rCursor = entry.ctrl rLo := by
      rcases hfail with ⟨hEq, _, _⟩
      exact hEq
    have hrow := hentryRow
    have hcol := hentryCol
    omega

end Dyadic.RankOne
