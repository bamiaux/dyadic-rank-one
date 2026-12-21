module

import Dyadic.RankOne.RamSolver
public meta import Dyadic.RankOne.RamSolver

open Dyadic.RankOne
open Dyadic.RamFinish

namespace RamSolverRejectRegression

private def i0 : Fin 2 := ⟨0, by decide⟩
private def i1 : Fin 2 := ⟨1, by decide⟩

private def oddSquareRejectForm : FormalQuadraticForm 2 2 := fun p =>
  if p = s(i0, i0) then 1 else if p = s(i0, i1) then 0 else 2

private def monitor : ℕ → RamState 2 2 → ℕ → List ℕ →
    RamState 2 2 × ℕ × List ℕ
  | 0, s, steps, stores => (s, steps, stores)
  | fuel + 1, s, steps, stores =>
      if s.st = RamStatus.running then
        monitor fuel (stepAt solverInstrAt s) (steps + 1)
          (stores ++ storeAddrsAt solverInstrAt 1 s)
      else (s, steps, stores)

private def observed := monitor 10000
  (ramInitState 2 2 (packedInput oddSquareRejectForm)) 0 []

#guard observed.1.pc = 498
#guard observed.1.st = RamStatus.exitZero
#guard observed.1.output = []
#guard observed.2.1 > 0
#guard observed.2.2 = []

example (hcontent : formContent oddSquareRejectForm ≠ 2)
    (hparams : computeParamsAt oddSquareRejectForm (formContent oddSquareRejectForm)
      (formContent_le_width oddSquareRejectForm) = none) :
    ∃ (steps : ℕ) (final : RamState 2 2),
      runStepsAt solverInstrAt steps
        (ramInitState 2 2 (packedInput oddSquareRejectForm)) = final ∧
      final.pc = 498 ∧ final.st = RamStatus.exitZero ∧ final.output = [] := by
  obtain ⟨steps, final, _, _, hrun, hpc, hst, hout, _, _, _, _, _, _, _⟩ :=
    ramSolver_parameter_reject_none (by decide) (by decide)
      oddSquareRejectForm hcontent hparams
  exact ⟨steps, final, hrun, hpc, hst, hout⟩

end RamSolverRejectRegression
