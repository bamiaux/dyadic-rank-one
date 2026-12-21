module

public import Dyadic.RankOne.RamTrace
public import Dyadic.RankOne.RamProgramEF
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-- The final solver's program-counter/status pair fits the fixed minimum
13-bit control word: `pc < 1261` and the status code is at most three. -/
theorem solverRamControlWord_lt_ctrlBound {n w : ℕ} {s : RamState n w}
    (hpc : s.pc < progLenSolver) :
    ramControlWord s < ctrlBound n w := by
  have hstatus := statusCode_le s.st
  have hminimum := le_8192_ctrlBound n w
  have hpcNat : s.pc ≤ 1260 := by norm_num [progLenSolver] at hpc; omega
  unfold ramControlWord
  omega

/-- The control-flow potential used to count visits to the evaluator,
comparison and first emission-store instruction. -/
def solverFlowPotential (pc : ℕ) : ℕ :=
  if (847 ≤ pc ∧ pc ≤ 869) ∨ (872 ≤ pc ∧ pc ≤ 896) ∨
      (911 ≤ pc ∧ pc ≤ 913) ∨ (919 ≤ pc ∧ pc ≤ 1260) then 1 else 0

def solverFlowHit (pc target : ℕ) : ℕ :=
  if pc = target then 1 else 0

/-- The normal destinations of one statically fetched instruction. Halt and
fault instructions have only their current PC; the latter self edge is
harmless because its potential and all event indicators are zero. -/
def solverFlowNormalNexts (pc : ℕ) : Instr → List ℕ
  | .jump target => [target]
  | .jumpIfC _ target => [pc + 1, target]
  | .haltZ | .haltA | .faultI => [pc]
  | _ => [pc + 1]

private def solverFlowEdgeOK : Bool :=
  (List.range progLenSolver).all fun pc =>
    (solverFlowNormalNexts pc (solverInstrAt pc)).all fun next =>
      solverFlowPotential next + solverFlowHit pc 896 + solverFlowHit pc 913 =
        solverFlowPotential pc + solverFlowHit pc 918

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem solverFlowEdgeOK_eq_true : solverFlowEdgeOK = true := by
  decide

/-- The potential law holds for each normal fetch edge in the finite solver
instruction table. -/
theorem solverFlowPotential_normal_edge {pc next : ℕ}
    (hpc : pc < progLenSolver)
    (hnext : next ∈ solverFlowNormalNexts pc (solverInstrAt pc)) :
    solverFlowPotential next + solverFlowHit pc 896 + solverFlowHit pc 913 =
      solverFlowPotential pc + solverFlowHit pc 918 := by
  have hpcMem : pc ∈ List.range progLenSolver := List.mem_range.mpr hpc
  have hrow := List.all_eq_true.mp solverFlowEdgeOK_eq_true pc hpcMem
  exact of_decide_eq_true (List.all_eq_true.mp hrow next hnext)

/-- A conservative PC successor is either the unchanged PC (the generic
fault/self possibility) or a normal instruction-table destination. -/
private theorem solverFlow_ramPcSuccessor {pc next : ℕ}
    (hnext : next ∈ ramPcSuccessors pc (solverInstrAt pc)) :
    next = pc ∨ next ∈ solverFlowNormalNexts pc (solverInstrAt pc) := by
  cases hinstr : solverInstrAt pc <;>
    simp [ramPcSuccessors, solverFlowNormalNexts, hinstr] at hnext ⊢ <;>
    aesop

private theorem solverFlow_special_not_self {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running)
    (hnextSafe : (stepAt solverInstrAt s).st ≠ RamStatus.faulted)
    (hspecial : s.pc = 896 ∨ s.pc = 913 ∨ s.pc = 918) :
    (stepAt solverInstrAt s).pc ≠ s.pc := by
  rcases hspecial with h896 | h913 | h918
  · have hi : solverInstrAt s.pc = .eqD rCond dX dCell := by
      rw [h896]
      rfl
    rw [stepAt_eqD hrun hi]
    rw [h896]
    simp
  · have hi : solverInstrAt s.pc = .storeD rAddr dX := by
      rw [h913]
      rfl
    by_cases haddr : s.ctrl rAddr < s.output.length
    · rw [stepAt_storeD_set hrun hi haddr]
      rw [h913]
      simp
    · by_cases heq : s.ctrl rAddr = s.output.length
      · have hstore : stepAt solverInstrAt s =
            {s with pc := s.pc + 1, output := s.output ++ [s.data dX]} := by
          unfold stepAt
          rw [ite_eq_left hrun]
          simp [hi, heq]
        rw [hstore, h913]
        simp
      · have hgt : s.output.length < s.ctrl rAddr := by omega
        have hfault : (stepAt solverInstrAt s).st = RamStatus.faulted := by
          unfold stepAt
          rw [ite_eq_left hrun]
          simp [hi, haddr, heq, ramFaultedState]
        exact (hnextSafe hfault).elim
  · have hi : solverInstrAt s.pc = .constC rTmp2 2 := by
      rw [h918]
      rfl
    have hbound : 2 < ctrlBound n w := by
      have hcap := le_512_ctrlBound n w
      omega
    rw [stepAt_constC hrun hi hbound]
    rw [h918]
    simp

/-- Potential conservation for a real nonfaulting transition. The generic
successor relation's self edge is discarded at the three event boundaries;
at all other PCs it satisfies the identity trivially. -/
theorem solverFlowPotential_step {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running)
    (hpc : s.pc < progLenSolver)
    (hnextSafe : (stepAt solverInstrAt s).st ≠ RamStatus.faulted) :
    solverFlowPotential (stepAt solverInstrAt s).pc +
        solverFlowHit s.pc 896 + solverFlowHit s.pc 913 =
      solverFlowPotential s.pc + solverFlowHit s.pc 918 := by
  have hmem := stepAt_pc_mem solverInstrAt s
  by_cases hspecial : s.pc = 896 ∨ s.pc = 913 ∨ s.pc = 918
  · have hnotself := solverFlow_special_not_self hrun hnextSafe hspecial
    have hnormal := solverFlow_ramPcSuccessor hmem
    rcases hnormal with hself | hnormal
    · exact (hnotself hself).elim
    · exact solverFlowPotential_normal_edge hpc hnormal
  · have hnormal := solverFlow_ramPcSuccessor hmem
    rcases hnormal with hself | hnormal
    · have hnextPc : (stepAt solverInstrAt s).pc = s.pc := hself
      rw [hnextPc]
      have h896 : s.pc ≠ 896 := by
        intro h
        exact hspecial (Or.inl h)
      have h913 : s.pc ≠ 913 := by
        intro h
        exact hspecial (Or.inr (Or.inl h))
      have h918 : s.pc ≠ 918 := by
        intro h
        exact hspecial (Or.inr (Or.inr h))
      simp [solverFlowHit, h896, h913, h918]
    · exact solverFlowPotential_normal_edge hpc hnormal

/-- The endpoint potential and actual strict-prefix visits telescope over a
safe execution. Every prefix state is running, and every visited successor
is nonfaulting. -/
theorem solverFlowPotential_telescope {n w : ℕ} (steps : ℕ)
    (s : RamState n w)
    (hprefix : ∀ q, q < steps →
      (runStepsAt solverInstrAt q s).st = RamStatus.running)
    (hsafe : ∀ q, q ≤ steps →
      (runStepsAt solverInstrAt q s).st ≠ RamStatus.faulted ∧
      (runStepsAt solverInstrAt q s).pc < progLenSolver) :
    solverFlowPotential (runStepsAt solverInstrAt steps s).pc +
        runningPcVisitsAt solverInstrAt 896 steps s +
        runningPcVisitsAt solverInstrAt 913 steps s =
      solverFlowPotential s.pc +
        runningPcVisitsAt solverInstrAt 918 steps s := by
  induction steps generalizing s with
  | zero => simp [runStepsAt_zero, runningPcVisitsAt]
  | succ steps ih =>
      have hrun : s.st = RamStatus.running := hprefix 0 (by omega)
      have hnextSafe : (stepAt solverInstrAt s).st ≠ RamStatus.faulted := by
        have h := (hsafe 1 (by omega)).1
        simpa [runStepsAt] using h
      have hstep := solverFlowPotential_step hrun (hsafe 0 (by omega)).2
        hnextSafe
      have htailPrefix : ∀ q, q < steps →
          (runStepsAt solverInstrAt q (stepAt solverInstrAt s)).st =
            RamStatus.running := by
        intro q hq
        have h := hprefix (q + 1) (by omega)
        simpa [runStepsAt_succ] using h
      have htailSafe : ∀ q, q ≤ steps →
          (runStepsAt solverInstrAt q (stepAt solverInstrAt s)).st ≠
              RamStatus.faulted ∧
            (runStepsAt solverInstrAt q (stepAt solverInstrAt s)).pc <
              progLenSolver := by
        intro q hq
        have h := hsafe (q + 1) (by omega)
        simpa [runStepsAt_succ] using h
      have htail := ih (stepAt solverInstrAt s) htailPrefix htailSafe
      rw [runStepsAt_succ,
        runningPcVisitsAt_succ, runningPcVisitsAt_succ,
        runningPcVisitsAt_succ]
      simp only [hrun, true_and] at htail ⊢
      simp only [solverFlowHit] at hstep ⊢
      omega

end Dyadic.RankOne
