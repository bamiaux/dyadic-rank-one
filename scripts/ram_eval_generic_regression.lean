module

import Dyadic.RankOne.RamEvalGenCorrect

open Dyadic.RankOne

namespace RamEvalGenericRegression

private def i0 : Fin 2 := ⟨0, by decide⟩
private def i1 : Fin 2 := ⟨1, by decide⟩

/-- Nonzero diagonal input: the generic square candidate has a nonzero pivot
diagonal, while its square-target diagonal remains divisible by four. -/
private def diagonalForm (w : ℕ) : FormalQuadraticForm 2 w := fun p =>
  if p = s(i0, i0) then 1 else 0

private theorem squareTarget_diagonal_zero (w : ℕ) (sqp : Fin 2) :
    (squareTarget (diagonalForm w) i0) s(sqp, sqp) = 0 := by
  fin_cases sqp <;>
    simp [squareTarget, diagonalForm, centerVector, centerCoordinate,
      formalProduct_apply, half, i0]

private theorem squareTarget_diagonal_div (w : ℕ) (hw : 1 ≤ w) (sqp : Fin 2) :
    2 ^ 2 ∣ ((squareTarget
      (activeFormAt (diagonalForm w) 0 (by omega)) i0) s(sqp, sqp)).val := by
  have hactive : activeFormAt (diagonalForm w) 0 (by omega) = diagonalForm w := by
    funext p
    simp [activeFormAt, exactDivPowTwo]
  simp [hactive, squareTarget_diagonal_zero]

private def squareStart {w : ℕ} (sqp k : Fin 2)
    (root : Rw (w - 2)) : RamState 2 w :=
  let base := ramInitState 2 w (packedInput (diagonalForm w))
  { base with
    pc := 918
    data := fun d =>
      if d = dAcc then enc w (1 : Rw w)
      else if d = dOne then enc w root else base.data d
    ctrl := fun c =>
      if c = rDiff then 4 else
      if c = rW then i0.val else
      if c = rM then sqp.val else
      if c = rN then 2 else
      if c = rOne then 1 else
      if c = rE then 0 else
      if c = rCursor then k.val else base.ctrl c }

private theorem squareStart_bounded {w : ℕ}
    (sqp k : Fin 2) : CtrlBounded (squareStart sqp k (1 : Rw (w - 2))) := by
  have hbase := ramInitState_ctrlBounded 2 w (packedInput (diagonalForm w))
  have hsmall (x : ℕ) (hx : x ≤ 4) : x < ctrlBound 2 w := by
    have h8192 : 8192 ≤ ctrlBound 2 w := le_max_left _ _
    omega
  intro c
  by_cases hDiff : c = rDiff
  · subst c
    simpa [squareStart, rDiff, rW, rM, rN, rOne, rE, rCursor] using
      hsmall 4 (by decide)
  · by_cases hW : c = rW
    · subst c
      simpa [squareStart, rDiff, rW, rM, rN, rOne, rE, rCursor, hDiff] using
        hsmall i0.val (by decide)
    · by_cases hM : c = rM
      · subst c
        simpa [squareStart, rDiff, rW, rM, rN, rOne, rE, rCursor,
          hDiff, hW] using hsmall sqp.val (by omega)
      · by_cases hN : c = rN
        · subst c
          simpa [squareStart, rDiff, rW, rM, rN, rOne, rE, rCursor,
            hDiff, hW, hM] using hsmall 2 (by decide)
        · by_cases hOne : c = rOne
          · subst c
            simpa [squareStart, rDiff, rW, rM, rN, rOne, rE, rCursor,
              hDiff, hW, hM, hN] using hsmall 1 (by decide)
          · by_cases hE : c = rE
            · subst c
              simpa [squareStart, rDiff, rW, rM, rN, rOne, rE, rCursor,
                hDiff, hW, hM, hN, hOne] using hsmall 0 (by decide)
            · by_cases hCursor : c = rCursor
              · subst c
                simpa [squareStart, rDiff, rW, rM, rN, rOne, rE, rCursor,
                  hDiff, hW, hM, hN, hOne, hE] using hsmall k.val (by omega)
              · dsimp [squareStart]
                rw [ite_eq_right hDiff]
                rw [ite_eq_right hW]
                rw [ite_eq_right hM]
                rw [ite_eq_right hN]
                rw [ite_eq_right hOne]
                rw [ite_eq_right hE]
                rw [ite_eq_right hCursor]
                simpa [ramInitState, rN, rW] using hbase c

private theorem genericSquareRegression {w : ℕ} (hw : 4 ≤ w)
    (sqp k : Fin 2) :
    ∃ (steps : ℕ) (y : RamState 2 w), steps ≤ 280 ∧
      runStepsAt solverInstrAt steps (squareStart sqp k (1 : Rw (w - 2))) = y ∧
      y.pc = 1198 ∧
      loadAddrsAt solverInstrAt steps (squareStart sqp k (1 : Rw (w - 2))) =
        [triAddr 2 0 0, triAddr 2 sqp.val k.val, triAddr 2 0 sqp.val,
          triAddr 2 0 k.val, triAddr 2 0 k.val] := by
  have hdiv := squareTarget_diagonal_div w (by omega) sqp
  let start := squareStart sqp k (1 : Rw (w - 2))
  have hspec := ramEvalSquareGen_correct
      (n := 2) (w := w) (e := 0)
      (hn := by decide) (hw := by omega) (he := by omega)
      (Q := diagonalForm w) (piv := i0) (sqp := sqp) (k := k) (s0 := 1)
      (h2s := by omega) (hgen := by omega) (hr1 := by omega) (hdiv := hdiv)
      (aInv := (1 : Rw w)) (rInv := (1 : Rw (w - 2))) (s := start)
      (hrun := by simp [start, squareStart, ramInitState])
      (hpc := by simp [start, squareStart, ramInitState])
      (hDiff := by simp [start, squareStart, rDiff, rW, rM, rN, rOne, rE, rCursor])
      (hW := by simp [start, squareStart, i0, rDiff, rW, rM, rN, rOne, rE, rCursor])
      (hM := by simp [start, squareStart, rDiff, rW, rM, rN, rOne, rE, rCursor])
      (hN := by simp [start, squareStart, rDiff, rW, rM, rN, rOne, rE, rCursor])
      (hOne := by simp [start, squareStart, rDiff, rW, rM, rN, rOne, rE, rCursor])
      (hE := by simp [start, squareStart, rDiff, rW, rM, rN, rOne, rE, rCursor])
      (hCur := by simp [start, squareStart, rDiff, rW, rM, rN, rOne, rE, rCursor])
      (hdAcc := by simp [start, squareStart, dAcc, dOne])
      (hdOne := by simp [start, squareStart, dAcc, dOne])
      (hinput := by simp [start, squareStart, ramInitState])
      (hbd := by simpa [start] using squareStart_bounded sqp k)
  obtain ⟨steps, y, hsteps, hrun, hpc, _, _, _, hloads, _, _, _, _, _, _, _, _, _⟩ :=
    hspec
  exact ⟨steps, y, hsteps, hrun, hpc, hloads⟩

-- Nonzero diagonal-square regressions for both values of the B4 selector.
example : ∃ steps y, steps ≤ 280 ∧
    runStepsAt solverInstrAt steps
      (squareStart i0 i0 (1 : Rw (5 - 2))) = y ∧ y.pc = 1198 := by
  obtain ⟨steps, y, hsteps, hrun, hpc, _⟩ :=
    genericSquareRegression (w := 5) (by decide) i0 i0
  exact ⟨steps, y, hsteps, hrun, hpc⟩

example : ∃ steps y, steps ≤ 280 ∧
    runStepsAt solverInstrAt steps
      (squareStart i1 i0 (1 : Rw (5 - 2))) = y ∧ y.pc = 1198 := by
  obtain ⟨steps, y, hsteps, hrun, hpc, _⟩ :=
    genericSquareRegression (w := 5) (by decide) i1 i0
  exact ⟨steps, y, hsteps, hrun, hpc⟩

-- Residual-width boundaries: two and four bits, both with nonzero input.
example : ∃ (steps : ℕ) (y : RamState 2 4), steps ≤ 280 ∧ y.pc = 1198 := by
  obtain ⟨steps, y, hsteps, _, hpc, _⟩ :=
    genericSquareRegression (w := 4) (by decide) i0 i0
  exact ⟨steps, y, hsteps, hpc⟩

example : ∃ (steps : ℕ) (y : RamState 2 6), steps ≤ 280 ∧ y.pc = 1198 := by
  obtain ⟨steps, y, hsteps, _, hpc, _⟩ :=
    genericSquareRegression (w := 6) (by decide) i1 i0
  exact ⟨steps, y, hsteps, hpc⟩

end RamEvalGenericRegression
