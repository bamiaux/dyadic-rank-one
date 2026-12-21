module

public import Dyadic.RankOne.ParameterExecution

@[expose] public section

namespace Dyadic.RankOne

/-- One scalar Newton call used by parameter selection. Its output, step count,
peak and Newton-call count all come from the same coupled execution; the call
count is incremented exactly where a `CoupledNewton.execute` call is made. -/
structure NewtonScalarRun (m : ℕ) where
  value : Rw m
  chargedSteps : ℕ
  peakAuxWords : ℕ
  newtonCalls : ℕ

/-- Inverse of a unit by one coupled Newton call. Schedule: the Newton
execution itself (which charges input setup, rounds, output and return)
plus `1` for this wrapper's call/return handoff. -/
def inverseScalarExecute (m : ℕ) (a : Rw m) : NewtonScalarRun m :=
  let newton := CoupledNewton.execute m 0 a (-1)
  ⟨newton.output.1, newton.steps + 1, newton.peakLiveScalars, 1⟩

theorem inverseScalarExecute_contract (m : ℕ) (a : Rw m) :
    let run := inverseScalarExecute m a
    run.value = newtonInverse m a ∧
      run.chargedSteps = 29 + 56 * Nat.clog 2 m ∧
      run.peakAuxWords ≤ 13 ∧ run.newtonCalls = 1 := by
  dsimp only [inverseScalarExecute, newtonInverse]
  refine ⟨rfl, ?_, CoupledNewton.execute_peak_le m 0 a (-1), rfl⟩
  rw [CoupledNewton.execute_steps]
  omega

/-- One coupled Newton call for the odd-cross quadratic, returning both
outputs. Schedule: the Newton execution plus `2` for negating `b` and the
call/return handoff. -/
def oddCrossNewtonExecute (m : ℕ) (a b c : Rw m) :
    NewtonScalarRun m × Rw m :=
  let newton := CoupledNewton.execute m a (-b) c
  (⟨newton.output.1, newton.steps + 2, newton.peakLiveScalars, 1⟩,
    newton.output.2)

theorem oddCrossNewtonExecute_contract (m : ℕ) (a b c : Rw m) :
    let run := oddCrossNewtonExecute m a b c
    run.1.value = (CoupledNewton.execute m a (-b) c).output.1 ∧
      run.2 = (CoupledNewton.execute m a (-b) c).output.2 ∧
      run.1.chargedSteps = 30 + 56 * Nat.clog 2 m ∧
      run.1.peakAuxWords ≤ 13 ∧ run.1.newtonCalls = 1 := by
  dsimp only [oddCrossNewtonExecute]
  refine ⟨rfl, rfl, ?_, CoupledNewton.execute_peak_le m a (-b) c, rfl⟩
  rw [CoupledNewton.execute_steps]
  omega

/-- Compute the normalized odd square data with its actual guarded schedule.
For residual widths at most two, return the canonical pair. Otherwise compute
`2 * (U.val / 8)` (including the valid zero quotient at width three), call the
coupled Newton executor once, and form both returned scalars. Schedules:
small case `3` (width comparison, canonical-pair construction, return; no
Newton call); large case `11` plus the Newton execution (width comparison,
representative projection, division by 8, doubling, cast, negation of `q`,
call handoff, `2 * t`, `1 + 2 * t`, pair assembly, return). -/
def oddSquareDataExecute (m : ℕ) (U : Rw m) : NewtonScalarRun m × Rw m := by
  if hsmall : m ≤ 2 then
    exact (⟨1, 3, 3, 0⟩, 1)
  else
    let quotient := U.val / 8
    let q : Rw m := ((2 * quotient : ℕ) : Rw m)
    let newton := CoupledNewton.execute m 1 1 (-q)
    exact (⟨1 + 2 * newton.output.1,
      11 + newton.steps, 5 + newton.peakLiveScalars, 1⟩, newton.output.2)

theorem oddSquareDataExecute_value (m : ℕ) (U : Rw m) :
    (oddSquareDataExecute m U).1.value = (newtonOddSquareData m U).1 ∧
    (oddSquareDataExecute m U).2 = (newtonOddSquareData m U).2 := by
  by_cases hm : m ≤ 2
  · simp [oddSquareDataExecute, newtonOddSquareData, hm]
  · simp [oddSquareDataExecute, newtonOddSquareData, hm]

theorem oddSquareDataExecute_inverse_heq {m s t : ℕ}
    (hst : s = t) (hs : s + s ≤ m) (ht : t + t ≤ m)
    (x y : Rw m) (hxy : x = y) :
    (oddSquareDataExecute (m - (s + s))
      (exactDivideSafeExecute hs x).value).2 ≍
    newtonOddSquareInverse (m - (t + t)) (exactDivPowTwo ht y) := by
  cases hst
  have hproof : hs = ht := Subsingleton.elim _ _
  cases hproof
  have hdiv : (exactDivideSafeExecute hs x).value = exactDivPowTwo hs y := by
    calc
      (exactDivideSafeExecute hs x).value = exactDivPowTwo hs x :=
        (exactDivideSafeExecute_contract hs x).1
      _ = exactDivPowTwo hs y := by rw [hxy]
  apply heq_of_eq
  calc
    (oddSquareDataExecute (m - (s + s))
        (exactDivideSafeExecute hs x).value).2 =
      (oddSquareDataExecute (m - (s + s))
        (exactDivPowTwo hs y)).2 := by rw [hdiv]
    _ = newtonOddSquareInverse (m - (s + s))
        (exactDivPowTwo hs y) := by
      simpa [newtonOddSquareInverse] using
        (oddSquareDataExecute_value (m - (s + s))
          (exactDivPowTwo hs y)).2

theorem oddSquareDataExecute_cost (m : ℕ) (U : Rw m) :
    (oddSquareDataExecute m U).1.chargedSteps ≤
      39 + 56 * Nat.clog 2 m ∧
    (oddSquareDataExecute m U).1.peakAuxWords ≤ 18 ∧
    (oddSquareDataExecute m U).1.newtonCalls ≤ 1 := by
  by_cases hm : m ≤ 2
  · simp [oddSquareDataExecute, hm]
    omega
  · simp only [oddSquareDataExecute, dite_eq_right hm]
    constructor
    · let q : Rw m := ((2 * (U.val / 8) : ℕ) : Rw m)
      change 11 + (CoupledNewton.execute m 1 1 (-q)).steps ≤
        39 + 56 * Nat.clog 2 m
      rw [CoupledNewton.execute_steps]
      omega
    · constructor
      · let q : Rw m := ((2 * (U.val / 8) : ℕ) : Rw m)
        have hp := CoupledNewton.execute_peak_le m 1 1 (-q)
        change 5 + (CoupledNewton.execute m 1 1 (-q)).peakLiveScalars ≤ 18
        omega
      · exact le_refl 1

structure ParameterBranchRun (n m : ℕ) where
  value : Option (CandidateBranch n m)
  chargedSteps : ℕ
  originalReads : ℕ
  peakAuxWords : ℕ
  /-- Ghost count of calls in this same execution. -/
  newtonCalls : ℕ

def parameterBranchControlWords : ℕ := 8
def parameterBranchReservedWords : ℕ := 39

/-- Charged branch selection. Every form coefficient is read through the
active or square-target execution that supplies its value. The cross scan is
always first. The odd diagonal scan, inverse Newton call, diagonal-content
scan, minimum scan, divided target access and optional odd-square Newton call
are evaluated only on the corresponding fall-through paths.

Operation-by-operation control schedule (child executions charge their own
internal operations; proof terms such as `h2s` are never charged):

- Odd-cross suffix `10`: match `cross.value` (1), project `pivot`/`other`
  (2), dispatch the three coefficient accesses (3), dispatch the Newton
  wrapper (1), pack the `oddCross` branch (2), return (1).
- Cross-none/odd-none suffix `4`: match cross (1), dispatch odd scan (1),
  match odd (1), return `none` (1).
- Fall-through setup `8` (added to `cross + odd + access + inverse +
  square`): match cross `none` (1), dispatch odd scan (1), match odd `some`
  and project `pivot` (2), dispatch pivot access (1), dispatch inverse (1),
  dispatch square-content scan (1), project/store `d` (1).
- `diagonalZero` suffix `5`: compare `d = m` (1), branch select (1), pack
  branch (2), return (1).
- Odd-`d` rejection suffix `6`: compare `d = m` (1), branch select (1),
  parity `d % 2` (1), compare with `1` (1), select `none` (1), return (1).
- Before-minimum setup `7`: `d = m` test and selection (2), parity `d % 2`
  (1), `= 1` test and selection (2), `s := d / 2` division (1), dispatch
  minimum scan (1).
- Minimum-`none` suffix `3`: match (1), pack `none` (1), return (1).
- `diagonalSquare` suffix `10`: match `some` + project `squarePivot` (2),
  dispatch target access (1), dispatch divided access (1), `s + s` (1),
  residual subtraction (1), dispatch odd-square data (1), pack branch (2),
  return (1).

Newton calls are composed from the executed helpers: the odd-cross wrapper,
`inverseScalarExecute`, and `oddSquareDataExecute` each record their own
calls, and every path sums exactly the helpers it executed. -/
def computeBranchExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) : ParameterBranchRun n (w - e) := by
  let m := w - e
  let P := activeFormAt Q e he
  let cross := firstOddCrossViewExecute Q he hstrict
  match cross.value with
  | some ij =>
      let pivot := ij.1
      let other := ij.2
      let a := activeViewCoefficientExecute Q he hstrict s(pivot, pivot)
      let b := activeViewCoefficientExecute Q he hstrict s(pivot, other)
      let c := activeViewCoefficientExecute Q he hstrict s(other, other)
      let newton := oddCrossNewtonExecute m a.value b.value c.value
      exact ⟨some (.oddCross pivot other newton.1.value newton.2),
        cross.steps + a.chargedSteps + b.chargedSteps + c.chargedSteps +
          10 + newton.1.chargedSteps,
        cross.reads + a.originalReads + b.originalReads + c.originalReads,
        max (parameterBranchControlWords + cross.peak)
          (max (parameterBranchControlWords + 2 + a.peakAuxWords)
          (max (parameterBranchControlWords + 3 + b.peakAuxWords)
            (max (parameterBranchControlWords + 4 + c.peakAuxWords)
              (parameterBranchControlWords + 5 + newton.1.peakAuxWords)))),
        newton.1.newtonCalls⟩
  | none =>
      let odd := firstOddDiagonalViewExecute Q he hstrict
      match odd.value with
      | none =>
          exact ⟨none, cross.steps + odd.steps + 4,
            cross.reads + odd.reads,
            max (parameterBranchControlWords + cross.peak)
              (parameterBranchControlWords + odd.peak), 0⟩
      | some pivot =>
          let access := activeViewCoefficientExecute Q he hstrict s(pivot, pivot)
          let inverse := inverseScalarExecute m access.value
          let square := executeSquareDiagonalContent Q he hstrict pivot
          let d := square.result
          let S := squareTarget P pivot
          let priorSteps := cross.steps + odd.steps + access.chargedSteps +
            inverse.chargedSteps + square.chargedSteps + 8
          let priorReads := cross.reads + odd.reads + access.originalReads +
            square.originalReads
          let priorPeak := max (parameterBranchControlWords + cross.peak)
            (max (parameterBranchControlWords + odd.peak)
            (max (parameterBranchControlWords + 3 + access.peakAuxWords)
              (max (parameterBranchControlWords + 2 + inverse.peakAuxWords)
                (parameterBranchControlWords + 2 + square.peakAuxWords))))
          if hd : d = m then
            exact ⟨some (.diagonalZero pivot inverse.value), priorSteps + 5,
              priorReads, priorPeak, inverse.newtonCalls⟩
          else if hoddD : d % 2 = 1 then
            exact ⟨none, priorSteps + 6, priorReads, priorPeak,
              inverse.newtonCalls⟩
          else
            let s := d / 2
            have h2s : s + s ≤ m := by
              have hwidth : d ≤ m := by
                simpa [d, square, m] using
                  (executeSquareDiagonalContent_contract Q he hstrict pivot).2.2.1
              have hmod : d % 2 = 0 := by omega
              have hdouble : s + s = d := by
                dsimp [s]
                omega
              omega
            let minimum := firstMinDiagonalViewExecute Q he hstrict pivot d
            let afterMinimumPeak := max priorPeak
              (parameterBranchControlWords + 3 + minimum.peak)
            let afterMinimumSteps := priorSteps + 7 + minimum.steps
            let afterMinimumReads := priorReads + minimum.reads
            match minimum.value with
            | none =>
                exact ⟨none, afterMinimumSteps + 3, afterMinimumReads,
                  afterMinimumPeak, inverse.newtonCalls⟩
            | some squarePivot =>
                let target := squareTargetViewCoefficientExecute Q he hstrict
                  pivot squarePivot squarePivot
                let divided := exactDivideSafeExecute h2s target.value
                let residual := m - (s + s)
                let oddData := oddSquareDataExecute residual divided.value
                exact ⟨some (.diagonalSquare pivot squarePivot inverse.value s h2s
                    oddData.2),
                  afterMinimumSteps + target.chargedSteps + divided.chargedSteps +
                    (oddData.1.chargedSteps) + 10,
                  afterMinimumReads + target.originalReads,
                  max afterMinimumPeak (max (parameterBranchControlWords + 6 +
                    target.peakAuxWords)
                    (max (parameterBranchControlWords + 7 + divided.peakAuxWords)
                      (parameterBranchControlWords + 7 + oddData.1.peakAuxWords))),
                  inverse.newtonCalls + oddData.1.newtonCalls⟩

theorem computeBranchExecute_value {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w) :
    (computeBranchExecute Q he hstrict).value =
      computeBranch (activeFormAt Q e he) := by
  let m := w - e
  let P := activeFormAt Q e he
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hcross : (firstOddCrossViewExecute Q he hstrict).value =
      firstOddCrossExec? P := by
    rw [firstOddCrossViewExecute_eq_reference Q he hstrict hm,
      firstOddCrossExec_eq]
  have hodd : (firstOddDiagonalViewExecute Q he hstrict).value =
      firstOddDiagonalExec? P := by
    calc
      (firstOddDiagonalViewExecute Q he hstrict).value =
          firstOddDiagonalFast? P :=
        firstOddDiagonalViewExecute_eq_fast Q he hstrict hm
      _ = firstOddDiagonal? P := firstOddDiagonalFast_eq hm P
      _ = firstOddDiagonalExec? P := (firstOddDiagonalExec_eq P).symm
  have hmin (pivot : Fin n) (d : ℕ) :
      (firstMinDiagonalViewExecute Q he hstrict pivot d).value =
        firstMinDiagonalExec? (squareTarget P pivot) d := by
    calc
      (firstMinDiagonalViewExecute Q he hstrict pivot d).value =
          firstMinDiagonalFast? (squareTarget P pivot) d :=
        firstMinDiagonalViewExecute_eq_fast Q he hstrict hm pivot d
      _ = firstMinDiagonal? (squareTarget P pivot) d :=
        firstMinDiagonalFast_eq hm (squareTarget P pivot) d
      _ = firstMinDiagonalExec? (squareTarget P pivot) d :=
        (firstMinDiagonalExec_eq (squareTarget P pivot) d).symm
  dsimp only [computeBranchExecute, computeBranch]
  cases hcrossResult : (firstOddCrossViewExecute Q he hstrict).value with
  | some ij =>
      rw [← hcross]
      rw [hcrossResult]
      dsimp
      have ha := activeViewCoefficientExecute_contract Q he hstrict s(ij.1, ij.1)
      have hb := activeViewCoefficientExecute_contract Q he hstrict s(ij.1, ij.2)
      have hc := activeViewCoefficientExecute_contract Q he hstrict s(ij.2, ij.2)
      rw [ha.1, hb.1, hc.1]
      simp only [oddCrossNewtonExecute]
  | none =>
      rw [← hcross]
      rw [hcrossResult]
      dsimp
      rw [← hodd]
      cases hdiag : (firstOddDiagonalViewExecute Q he hstrict).value with
      | none => dsimp
      | some pivot =>
          dsimp
          let access := activeViewCoefficientExecute Q he hstrict s(pivot, pivot)
          let inverse := inverseScalarExecute m access.value
          let square := executeSquareDiagonalContent Q he hstrict pivot
          let S := squareTarget P pivot
          have haccess : access.value = P s(pivot, pivot) := by
            exact (activeViewCoefficientExecute_contract Q he hstrict
              s(pivot, pivot)).1
          have hinverse : inverse.value = newtonInverse m (P s(pivot, pivot)) := by
            change (CoupledNewton.execute m 0 access.value (-1)).output.1 =
              (CoupledNewton.execute m 0 (P s(pivot, pivot)) (-1)).output.1
            rw [haccess]
          have hcontent : square.result = diagonalContent S := by
            exact (executeSquareDiagonalContent_contract Q he hstrict pivot).2.1
          have hcontentExec :
              (executeSquareDiagonalContent Q he hstrict pivot).result =
                diagonalContent S := by
            exact (executeSquareDiagonalContent_contract Q he hstrict pivot).2.1
          simp only [square, hcontent]
          by_cases hwidth : diagonalContent S = m
          · simp [hwidth, hinverse, access, inverse, S, P, m]
          · have hwidthActual : diagonalContent S ≠ w - e := by
              simpa [m] using hwidth
            by_cases hoddD : diagonalContent S % 2 = 1
            · simp [hwidthActual, hoddD, S, P]
            · let minimum := firstMinDiagonalViewExecute Q he hstrict pivot
                (diagonalContent S)
              have hminimum : minimum.value =
                  firstMinDiagonalExec? S (diagonalContent S) := by
                exact hmin pivot (diagonalContent S)
              simp only [S, P, hwidthActual, hoddD, dite_false, ite_false]
              have hminimum' :
                  (firstMinDiagonalViewExecute Q he hstrict pivot
                    (diagonalContent S)).value =
                    firstMinDiagonalExec? S (diagonalContent S) := by
                simpa [minimum] using hminimum
              rw [hminimum']
              cases hminResult : firstMinDiagonalExec? S (diagonalContent S) with
              | none => rfl
              | some squarePivot =>
                  let s := square.result / 2
                  have hwidthContent : square.result ≤ m := by
                    simpa [square, m] using
                      (executeSquareDiagonalContent_contract Q he hstrict pivot).2.2.1
                  have hmodContent : square.result % 2 = 0 := by
                    rw [hcontent]
                    omega
                  have hdoubleContent : s + s = square.result := by
                    dsimp [s]
                    omega
                  have h2s : s + s ≤ m := by omega
                  let target := squareTargetViewCoefficientExecute Q he hstrict
                    pivot squarePivot squarePivot
                  let divided := exactDivideSafeExecute h2s target.value
                  let residual := m - (s + s)
                  let oddData := oddSquareDataExecute residual divided.value
                  have htarget : target.value = S s(squarePivot, squarePivot) := by
                    exact (squareTargetViewCoefficientExecute_contract Q he hstrict
                      pivot squarePivot squarePivot).1
                  have hdivided : divided.value =
                      exactDivPowTwo h2s (S s(squarePivot, squarePivot)) := by
                    calc
                      divided.value = exactDivPowTwo h2s target.value :=
                        (exactDivideSafeExecute_contract h2s target.value).1
                      _ = exactDivPowTwo h2s (S s(squarePivot, squarePivot)) :=
                        congrArg (exactDivPowTwo h2s) htarget
                  have hdividedExec :
                      (exactDivideSafeExecute h2s
                        (squareTargetViewCoefficientExecute Q he hstrict pivot
                          squarePivot squarePivot).value).value =
                        exactDivPowTwo h2s (S s(squarePivot, squarePivot)) := by
                    simpa [divided, target] using hdivided
                  have hdata := oddSquareDataExecute_value residual divided.value
                  have hhalf : square.result / 2 = diagonalContent S / 2 := by
                    rw [hcontent]
                  apply congrArg some
                  simp only [CandidateBranch.diagonalSquare.injEq]
                  constructor
                  · trivial
                  constructor
                  · trivial
                  constructor
                  · simpa [inverse, access, inverseScalarExecute,
                      activeViewCoefficientExecute, P, m] using hinverse
                  constructor
                  · exact hhalf
                  · have h2sRef : diagonalContent S / 2 +
                        diagonalContent S / 2 ≤ m := by
                      have hwidthRef : diagonalContent S ≤ m := by
                        rw [← hcontent]
                        exact hwidthContent
                      have hmodRef : diagonalContent S % 2 = 0 := by
                        rw [← hcontent]
                        exact hmodContent
                      omega
                    have hhalf' : s = diagonalContent S / 2 := by
                      simpa [s] using hhalf
                    have hroot := oddSquareDataExecute_inverse_heq hhalf'
                      h2s h2sRef
                      (squareTargetViewCoefficientExecute Q he hstrict pivot
                        squarePivot squarePivot).value
                      (S s(squarePivot, squarePivot)) htarget
                    simpa [oddData, residual, newtonOddSquareInverse,
                      hcontentExec, S, P, m] using hroot

theorem computeBranchExecute_resource_bounds {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w) :
    let run := computeBranchExecute Q he hstrict
    run.chargedSteps ≤ 160 + 115 * n + 14 * triangular n +
        129 * Nat.clog 2 w ∧
      run.originalReads ≤ 5 + 9 * n + triangular n ∧
      run.peakAuxWords ≤ parameterBranchReservedWords ∧
      run.newtonCalls ≤ 2 := by
  classical
  let m := w - e
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmW : m ≤ w := by dsimp [m]; omega
  have hlogm : Nat.clog 2 m ≤ Nat.clog 2 w :=
    Nat.clog_mono_right 2 hmW
  have hlogWidth : Nat.clog 2 (w - e) ≤ Nat.clog 2 w := by
    apply Nat.clog_mono_right
    omega
  let cross := firstOddCrossViewExecute Q he hstrict
  let odd := firstOddDiagonalViewExecute Q he hstrict
  have hc := firstOddCrossViewExecute_contract Q he hstrict
  have ho := firstOddDiagonalViewExecute_contract Q he hstrict
  have hcSteps : (firstOddCrossViewExecute Q he hstrict).steps ≤
      6 + 11 * n + 14 * triangular n := hc.2.1
  have hcPeak : (firstOddCrossViewExecute Q he hstrict).peak ≤ 17 := hc.2.2.1
  have hcReads : (firstOddCrossViewExecute Q he hstrict).reads ≤ triangular n :=
    hc.2.2.2.1
  have hoSteps : (firstOddDiagonalViewExecute Q he hstrict).steps ≤ 5 + 14 * n :=
    ho.2.2.2.1
  have hoPeak : (firstOddDiagonalViewExecute Q he hstrict).peak ≤ 15 :=
    ho.2.2.2.2.1
  have hoReads : (firstOddDiagonalViewExecute Q he hstrict).reads = n :=
    ho.2.2.2.2.2.1
  have hoUpdates : (firstOddDiagonalViewExecute Q he hstrict).updates = n :=
    ho.2.2.2.2.2.2
  cases hcv : (firstOddCrossViewExecute Q he hstrict).value with
  | some ij =>
      have ha := activeViewCoefficientExecute_contract Q he hstrict s(ij.1, ij.1)
      have hb := activeViewCoefficientExecute_contract Q he hstrict s(ij.1, ij.2)
      have hc' := activeViewCoefficientExecute_contract Q he hstrict s(ij.2, ij.2)
      have haSteps : (activeViewCoefficientExecute Q he hstrict s(ij.1, ij.1)).chargedSteps = 4 := ha.2.1
      have hbSteps : (activeViewCoefficientExecute Q he hstrict s(ij.1, ij.2)).chargedSteps = 4 := hb.2.1
      have hc'Steps : (activeViewCoefficientExecute Q he hstrict s(ij.2, ij.2)).chargedSteps = 4 := hc'.2.1
      have haReads : (activeViewCoefficientExecute Q he hstrict s(ij.1, ij.1)).originalReads = 1 := ha.2.2.1
      have hbReads : (activeViewCoefficientExecute Q he hstrict s(ij.1, ij.2)).originalReads = 1 := hb.2.2.1
      have hc'Reads : (activeViewCoefficientExecute Q he hstrict s(ij.2, ij.2)).originalReads = 1 := hc'.2.2.1
      have haPeak : (activeViewCoefficientExecute Q he hstrict s(ij.1, ij.1)).peakAuxWords ≤ 2 := ha.2.2.2
      have hbPeak : (activeViewCoefficientExecute Q he hstrict s(ij.1, ij.2)).peakAuxWords ≤ 2 := hb.2.2.2
      have hc'Peak : (activeViewCoefficientExecute Q he hstrict s(ij.2, ij.2)).peakAuxWords ≤ 2 := hc'.2.2.2
      have hnw := oddCrossNewtonExecute_contract (w - e)
        (activeViewCoefficientExecute Q he hstrict s(ij.1, ij.1)).value
        (activeViewCoefficientExecute Q he hstrict s(ij.1, ij.2)).value
        (activeViewCoefficientExecute Q he hstrict s(ij.2, ij.2)).value
      have hnSteps' : (oddCrossNewtonExecute (w - e)
          (activeViewCoefficientExecute Q he hstrict s(ij.1, ij.1)).value
          (activeViewCoefficientExecute Q he hstrict s(ij.1, ij.2)).value
          (activeViewCoefficientExecute Q he hstrict s(ij.2, ij.2)).value).1.chargedSteps =
          30 + 56 * Nat.clog 2 (w - e) := hnw.2.2.1
      have hnPeak' : (oddCrossNewtonExecute (w - e)
          (activeViewCoefficientExecute Q he hstrict s(ij.1, ij.1)).value
          (activeViewCoefficientExecute Q he hstrict s(ij.1, ij.2)).value
          (activeViewCoefficientExecute Q he hstrict s(ij.2, ij.2)).value).1.peakAuxWords ≤ 13 :=
        hnw.2.2.2.1
      have hnCalls : (oddCrossNewtonExecute (w - e)
          (activeViewCoefficientExecute Q he hstrict s(ij.1, ij.1)).value
          (activeViewCoefficientExecute Q he hstrict s(ij.1, ij.2)).value
          (activeViewCoefficientExecute Q he hstrict s(ij.2, ij.2)).value).1.newtonCalls = 1 :=
        hnw.2.2.2.2
      simp only [computeBranchExecute, hcv]
      rw [hnSteps']
      constructor
      · omega
      constructor
      · omega
      constructor
      · simp only [max_le_iff, parameterBranchControlWords,
          parameterBranchReservedWords]
        omega
      · omega
  | none =>
      cases hdiag : (firstOddDiagonalViewExecute Q he hstrict).value with
      | none =>
          simp only [computeBranchExecute, hcv, hdiag]
          constructor
          · omega
          constructor
          · omega
          constructor
          · simp only [max_le_iff, parameterBranchControlWords,
              parameterBranchReservedWords]
            omega
          · omega
      | some pivot =>
          let access := activeViewCoefficientExecute Q he hstrict s(pivot, pivot)
          let inverse := inverseScalarExecute m access.value
          let square := executeSquareDiagonalContent Q he hstrict pivot
          have ha := activeViewCoefficientExecute_contract Q he hstrict s(pivot, pivot)
          have haSteps : access.chargedSteps = 4 := by simpa [access] using ha.2.1
          have haReads : access.originalReads = 1 := by simpa [access] using ha.2.2.1
          have haPeak : access.peakAuxWords ≤ 2 := by simpa [access] using ha.2.2.2
          have hi := inverseScalarExecute_contract m access.value
          have hiSteps : (inverseScalarExecute (w - e)
              (activeViewCoefficientExecute Q he hstrict s(pivot, pivot)).value).chargedSteps =
              29 + 56 * Nat.clog 2 (w - e) := by
            simpa [m] using (inverseScalarExecute_contract (w - e)
              (activeViewCoefficientExecute Q he hstrict s(pivot, pivot)).value).2.1
          have hiCalls : (inverseScalarExecute (w - e)
              (activeViewCoefficientExecute Q he hstrict s(pivot, pivot)).value).newtonCalls =
              1 := by
            simpa [m] using (inverseScalarExecute_contract (w - e)
              (activeViewCoefficientExecute Q he hstrict s(pivot, pivot)).value).2.2.2
          have hiPeak : (inverseScalarExecute (w - e)
              (activeViewCoefficientExecute Q he hstrict s(pivot, pivot)).value).peakAuxWords ≤ 13 := by
            simpa [m] using (inverseScalarExecute_contract (w - e)
              (activeViewCoefficientExecute Q he hstrict s(pivot, pivot)).value).2.2.1
          have hs := executeSquareDiagonalContent_contract Q he hstrict pivot
          have hsWidth : (executeSquareDiagonalContent Q he hstrict pivot).result ≤ w - e := by
            simpa [m] using hs.2.2.1
          have hsSteps : (executeSquareDiagonalContent Q he hstrict pivot).chargedSteps ≤
              13 + 37 * n + 17 * Nat.clog 2 (w - e) := by
            simpa [m] using hs.2.2.2.1
          have hsPeak : (executeSquareDiagonalContent Q he hstrict pivot).peakAuxWords ≤ 20 := by
            simpa using hs.2.2.2.2.1
          have hsReads : (executeSquareDiagonalContent Q he hstrict pivot).originalReads = 4 * n := by
            simpa using hs.2.2.2.2.2
          by_cases hd : (executeSquareDiagonalContent Q he hstrict pivot).result =
              w - e
          · simp only [computeBranchExecute, hcv, hdiag, hd, dite_true]
            constructor
            · omega
            constructor
            · omega
            constructor
            · simp only [max_le_iff, parameterBranchControlWords,
                parameterBranchReservedWords]
              omega
            · omega
          · by_cases hoddD :
                (executeSquareDiagonalContent Q he hstrict pivot).result % 2 = 1
            · simp only [computeBranchExecute, hcv, hdiag, hd, dite_false,
                hoddD, dite_true]
              constructor
              · omega
              constructor
              · omega
              constructor
              · simp only [max_le_iff, parameterBranchControlWords,
                  parameterBranchReservedWords]
                omega
              · omega
            · have hmin := firstMinDiagonalViewExecute_contract Q he hstrict pivot
                (executeSquareDiagonalContent Q he hstrict pivot).result
              have hmSteps : (firstMinDiagonalViewExecute Q he hstrict pivot
                  (executeSquareDiagonalContent Q he hstrict pivot).result).steps ≤
                  5 + 53 * n := hmin.2.2.2.1
              have hmPeak : (firstMinDiagonalViewExecute Q he hstrict pivot
                  (executeSquareDiagonalContent Q he hstrict pivot).result).peak ≤ 28 :=
                hmin.2.2.2.2.1
              have hmReads : (firstMinDiagonalViewExecute Q he hstrict pivot
                  (executeSquareDiagonalContent Q he hstrict pivot).result).reads =
                  4 * n := hmin.2.2.2.2.2.1
              have hmUpdates : (firstMinDiagonalViewExecute Q he hstrict pivot
                  (executeSquareDiagonalContent Q he hstrict pivot).result).updates =
                  n := hmin.2.2.2.2.2.2
              have hres : w - e -
                  ((executeSquareDiagonalContent Q he hstrict pivot).result / 2 +
                    (executeSquareDiagonalContent Q he hstrict pivot).result / 2) ≤ w := by
                have hwidth := hsWidth
                omega
              have hlogRes : Nat.clog 2
                  (w - e - ((executeSquareDiagonalContent Q he hstrict pivot).result / 2 +
                    (executeSquareDiagonalContent Q he hstrict pivot).result / 2)) ≤
                  Nat.clog 2 w := Nat.clog_mono_right 2 hres
              cases hminValue :
                  (firstMinDiagonalViewExecute Q he hstrict pivot
                    (executeSquareDiagonalContent Q he hstrict pivot).result).value with
              | none =>
                  simp only [computeBranchExecute, hcv, hdiag, hd, dite_false,
                    hoddD, dite_false, hminValue]
                  constructor
                  · omega
                  constructor
                  · omega
                  constructor
                  · simp only [max_le_iff, parameterBranchControlWords,
                      parameterBranchReservedWords]
                    omega
                  · omega
              | some squarePivot =>
                  let target := squareTargetViewCoefficientExecute Q he hstrict
                    pivot squarePivot squarePivot
                  let s := (executeSquareDiagonalContent Q he hstrict pivot).result / 2
                  have hmodBound :
                      (executeSquareDiagonalContent Q he hstrict pivot).result % 2 < 2 :=
                    Nat.mod_lt _ (by omega)
                  have hmod :
                      (executeSquareDiagonalContent Q he hstrict pivot).result % 2 = 0 := by
                    omega
                  have hdouble : s + s =
                      (executeSquareDiagonalContent Q he hstrict pivot).result := by
                    dsimp [s]
                    omega
                  have h2s : s + s ≤ w - e := by omega
                  let residual := (w - e) -
                    ((executeSquareDiagonalContent Q he hstrict pivot).result / 2 +
                      (executeSquareDiagonalContent Q he hstrict pivot).result / 2)
                  have ht := squareTargetViewCoefficientExecute_contract Q he hstrict
                    pivot squarePivot squarePivot
                  have htSteps : (squareTargetViewCoefficientExecute Q he hstrict
                      pivot squarePivot squarePivot).chargedSteps ≤ 30 := ht.2.1
                  have htReads : (squareTargetViewCoefficientExecute Q he hstrict
                      pivot squarePivot squarePivot).originalReads = 4 := ht.2.2.1
                  have htPeak : (squareTargetViewCoefficientExecute Q he hstrict
                      pivot squarePivot squarePivot).peakAuxWords ≤ 10 := ht.2.2.2
                  have hdiv := exactDivideSafeExecute_contract h2s
                    (squareTargetViewCoefficientExecute Q he hstrict
                      pivot squarePivot squarePivot).value
                  have hdivSteps : (exactDivideSafeExecute h2s
                      (squareTargetViewCoefficientExecute Q he hstrict
                        pivot squarePivot squarePivot).value).chargedSteps ≤ 4 := hdiv.2.1
                  have hdivPeak : (exactDivideSafeExecute h2s
                      (squareTargetViewCoefficientExecute Q he hstrict
                        pivot squarePivot squarePivot).value).peakAuxWords ≤ 2 := hdiv.2.2.2
                  have hod := oddSquareDataExecute_cost
                    ((w - e) -
                      ((executeSquareDiagonalContent Q he hstrict pivot).result / 2 +
                        (executeSquareDiagonalContent Q he hstrict pivot).result / 2))
                    (exactDivideSafeExecute h2s
                      (squareTargetViewCoefficientExecute Q he hstrict
                        pivot squarePivot squarePivot).value).value
                  have hodSteps : (oddSquareDataExecute
                      ((w - e) -
                        ((executeSquareDiagonalContent Q he hstrict pivot).result / 2 +
                          (executeSquareDiagonalContent Q he hstrict pivot).result / 2))
                      (exactDivideSafeExecute h2s
                        (squareTargetViewCoefficientExecute Q he hstrict
                          pivot squarePivot squarePivot).value).value).1.chargedSteps ≤
                      39 + 56 * Nat.clog 2
                        ((w - e) -
                          ((executeSquareDiagonalContent Q he hstrict pivot).result / 2 +
                            (executeSquareDiagonalContent Q he hstrict pivot).result / 2)) := hod.1
                  have hodCalls : (oddSquareDataExecute
                      ((w - e) -
                        ((executeSquareDiagonalContent Q he hstrict pivot).result / 2 +
                          (executeSquareDiagonalContent Q he hstrict pivot).result / 2))
                      (exactDivideSafeExecute h2s
                        (squareTargetViewCoefficientExecute Q he hstrict
                          pivot squarePivot squarePivot).value).value).1.newtonCalls ≤ 1 :=
                    hod.2.2
                  have hodPeak : (oddSquareDataExecute
                      ((w - e) -
                        ((executeSquareDiagonalContent Q he hstrict pivot).result / 2 +
                          (executeSquareDiagonalContent Q he hstrict pivot).result / 2))
                      (exactDivideSafeExecute h2s
                        (squareTargetViewCoefficientExecute Q he hstrict
                          pivot squarePivot squarePivot).value).value).1.peakAuxWords ≤ 18 := hod.2.1
                  simp only [computeBranchExecute, hcv, hdiag, hd, dite_false,
                    hoddD, dite_false, hminValue]
                  constructor
                  · omega
                  constructor
                  · omega
                  constructor
                  · simp only [max_le_iff, parameterBranchControlWords,
                      parameterBranchReservedWords]
                    omega
                  · omega

structure ParamsAtExecution (n w content : ℕ) where
  value : Option (CandidateBranch n (w - content))
  chargedSteps : ℕ
  originalReads : ℕ
  peakAuxWords : ℕ
  newtonCalls : ℕ

def paramsAtControlWords : ℕ := 4
def paramsAtReservedWords : ℕ := 43

/-- Charged `computeParamsAt` execution. Equality with the input width takes
the zero-parameter return path (`2`: width comparison and return). Otherwise
the checked branch execution runs once while its result and the four-word
dispatch context remain live; the `+2` is the width comparison and the
call/return handoff. -/
def computeParamsAtExecute {n w : ℕ} (Q : FormalQuadraticForm n w)
    (content : ℕ) (hcontent : content ≤ w) : ParamsAtExecution n w content := by
  if hzero : content = w then
    exact ⟨none, 2, 0, paramsAtControlWords, 0⟩
  else
    have hstrict : content < w := by omega
    let branch := computeBranchExecute Q hcontent hstrict
    exact ⟨branch.value, branch.chargedSteps + 2, branch.originalReads,
      max paramsAtControlWords (paramsAtControlWords + branch.peakAuxWords),
      branch.newtonCalls⟩

theorem computeParamsAtExecute_contract {n w : ℕ}
    (Q : FormalQuadraticForm n w) (content : ℕ) (hcontent : content ≤ w) :
    let run := computeParamsAtExecute Q content hcontent
    run.value = computeParamsAt Q content hcontent ∧
      run.chargedSteps ≤ 162 + 115 * n + 14 * triangular n +
        129 * Nat.clog 2 w ∧
      run.originalReads ≤ 5 + 9 * n + triangular n ∧
      run.peakAuxWords ≤ paramsAtReservedWords ∧ run.newtonCalls ≤ 2 := by
  by_cases hzero : content = w
  · simp [computeParamsAtExecute, computeParamsAt, hzero,
      paramsAtControlWords, paramsAtReservedWords]
    omega
  · have hstrict : content < w := by omega
    have hb := computeBranchExecute_resource_bounds Q hcontent hstrict
    have hv := computeBranchExecute_value Q hcontent hstrict
    simp only [computeParamsAtExecute, hzero, dite_false]
    simp only [computeParamsAt, hzero, dite_false]
    refine ⟨hv, ?_, ?_, ?_, ?_⟩
    · have hsteps := hb.1
      omega
    · exact hb.2.1
    · have hpeak := hb.2.2.1
      have hpeak' : (computeBranchExecute Q hcontent hstrict).peakAuxWords ≤ 39 := by
        simpa [parameterBranchReservedWords] using hpeak
      simp [paramsAtControlWords, paramsAtReservedWords]
      omega
    · exact hb.2.2.2

end Dyadic.RankOne
