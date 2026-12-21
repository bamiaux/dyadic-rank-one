module

public import Dyadic.RankOne.RamEvalBlocks
public import Dyadic.RankOne.RamEvalCall
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-! ## RAM candidate checker

This module starts the checker proof from the real parameter-exit state.
Checker setup blocks use `RamSegmentContract`, so their execution, frames,
memory events, prefix safety and Newton accounting all refer to one trace.
-/

def ramCheckDispatchCtrlClobbers : Finset (Fin 16) :=
  {rW, rM, rTmp2, rCond}
def ramCheckNonsquareDataClobbers : Finset (Fin 8) := {dZero} ∪ {dAcc}
def ramCheckNonsquareCtrlClobbers : Finset (Fin 16) := {rLo, rW, rCond}
def ramCheckEvalDataClobbers : Finset (Fin 8) := {dX, dCell, dOut}
def ramCheckEvalCtrlClobbers : Finset (Fin 16) :=
  {rCond, rHi, rTmp, rTmp2, rMid, rAddr, rI, rRowEnd}

@[simp] theorem solverInstrAt_760 : solverInstrAt 760 = .movC rW rM := rfl
@[simp] theorem solverInstrAt_761 : solverInstrAt 761 = .movC rM rRowEnd := rfl
@[simp] theorem solverInstrAt_762 : solverInstrAt 762 = .constC rTmp2 2 := rfl
@[simp] theorem solverInstrAt_763 : solverInstrAt 763 = .cmpEQC rCond rDiff rTmp2 := rfl
@[simp] theorem solverInstrAt_764 : solverInstrAt 764 = .jumpIfC rCond 773 := rfl
@[simp] theorem solverInstrAt_765 : solverInstrAt 765 = .constC rLo 0 := rfl
@[simp] theorem solverInstrAt_766 : solverInstrAt 766 = .constD dZero 1 := rfl
@[simp] theorem solverInstrAt_767 : solverInstrAt 767 = .movC rW rI := rfl
@[simp] theorem solverInstrAt_768 : solverInstrAt 768 = .cmpLTC rCond rDiff rOne := rfl
@[simp] theorem solverInstrAt_769 : solverInstrAt 769 = .jumpIfC rCond 771 := rfl
@[simp] theorem solverInstrAt_770 : solverInstrAt 770 = .jump 791 := rfl
@[simp] theorem solverInstrAt_771 : solverInstrAt 771 = .movD dAcc dSh1 := rfl
@[simp] theorem solverInstrAt_772 : solverInstrAt 772 = .jump 791 := rfl
@[simp] theorem solverInstrAt_773 : solverInstrAt 773 = .addC rTmp2 rLo rLo := rfl
@[simp] theorem solverInstrAt_774 : solverInstrAt 774 = .addC rTmp2 rTmp2 rOne := rfl
@[simp] theorem solverInstrAt_775 : solverInstrAt 775 = .cmpEQC rCond rTmp2 rW := rfl
@[simp] theorem solverInstrAt_776 : solverInstrAt 776 = .jumpIfC rCond 784 := rfl
@[simp] theorem solverInstrAt_777 : solverInstrAt 777 = .movC rW rI := rfl
@[simp] theorem solverInstrAt_778 : solverInstrAt 778 = .movC rM rRowEnd := rfl
@[simp] theorem solverInstrAt_779 : solverInstrAt 779 = .movC rDiff rTmp2 := rfl
@[simp] theorem solverInstrAt_780 : solverInstrAt 780 = .addC rDiff rDiff rOne := rfl
@[simp] theorem solverInstrAt_781 : solverInstrAt 781 = .constC rLo 0 := rfl
@[simp] theorem solverInstrAt_782 : solverInstrAt 782 = .constD dZero 1 := rfl
@[simp] theorem solverInstrAt_783 : solverInstrAt 783 = .jump 791 := rfl
@[simp] theorem solverInstrAt_784 : solverInstrAt 784 = .movC rW rI := rfl
@[simp] theorem solverInstrAt_785 : solverInstrAt 785 = .movC rM rRowEnd := rfl
@[simp] theorem solverInstrAt_786 : solverInstrAt 786 = .addC rDiff rTmp2 rOne := rfl
@[simp] theorem solverInstrAt_787 : solverInstrAt 787 = .addC rDiff rDiff rOne := rfl
@[simp] theorem solverInstrAt_788 : solverInstrAt 788 = .constD dZero 1 := rfl
@[simp] theorem solverInstrAt_789 : solverInstrAt 789 = .constC rLo 0 := rfl
@[simp] theorem solverInstrAt_790 : solverInstrAt 790 = .jump 791 := rfl
@[simp] theorem solverInstrAt_791 : solverInstrAt 791 = .cmpLTC rCond rLo rN := rfl
@[simp] theorem solverInstrAt_792 : solverInstrAt 792 = .jumpIfC rCond 794 := rfl
@[simp] theorem solverInstrAt_793 : solverInstrAt 793 = .jump 901 := rfl
@[simp] theorem solverInstrAt_794 : solverInstrAt 794 = .movC rCursor rLo := rfl
@[simp] theorem solverInstrAt_795 : solverInstrAt 795 = .cmpLTC rCond rCursor rN := rfl
@[simp] theorem solverInstrAt_796 : solverInstrAt 796 = .jumpIfC rCond 799 := rfl
@[simp] theorem solverInstrAt_797 : solverInstrAt 797 = .addC rLo rLo rOne := rfl
@[simp] theorem solverInstrAt_798 : solverInstrAt 798 = .jump 791 := rfl
@[simp] theorem solverInstrAt_799 : solverInstrAt 799 = .cmpEQC rCond rCursor rLo := rfl
@[simp] theorem solverInstrAt_800 : solverInstrAt 800 = .jumpIfC rCond 870 := rfl
@[simp] theorem solverInstrAt_801 : solverInstrAt 801 = .jump 918 := rfl
@[simp] theorem solverInstrAt_870 : solverInstrAt 870 = .constD dTmp 1 := rfl
@[simp] theorem solverInstrAt_871 : solverInstrAt 871 = .jump 918 := rfl
@[simp] theorem solverInstrAt_872 : solverInstrAt 872 = .movD dSh1 dX := rfl
@[simp] theorem solverInstrAt_873 : solverInstrAt 873 = .movD dTmp dCell := rfl
@[simp] theorem solverInstrAt_874 : solverInstrAt 874 = .mulD dX dSh1 dTmp := rfl
@[simp] theorem solverInstrAt_875 : solverInstrAt 875 = .movC rI rLo := rfl
@[simp] theorem solverInstrAt_876 : solverInstrAt 876 = .movC rRowEnd rCursor := rfl
@[simp] theorem solverInstrAt_894 : solverInstrAt 894 = .shlD dX dX rE := rfl
@[simp] theorem solverInstrAt_895 : solverInstrAt 895 = .shrD dX dX rE := rfl
@[simp] theorem solverInstrAt_896 : solverInstrAt 896 = .eqD rCond dX dCell := rfl
@[simp] theorem solverInstrAt_897 : solverInstrAt 897 = .jumpIfC rCond 899 := rfl
@[simp] theorem solverInstrAt_898 : solverInstrAt 898 = .constD dZero 0 := rfl
@[simp] theorem solverInstrAt_899 : solverInstrAt 899 = .addC rCursor rCursor rOne := rfl
@[simp] theorem solverInstrAt_900 : solverInstrAt 900 = .jump 795 := rfl

/-- The first five instructions of the candidate checker transfer the active
width and pivot fields, set the square-tag comparison, and branch to the
constructor-specific setup. The endpoint stays existential in the public
contract; callers need only the exposed boundary values. -/
theorem ramCheckDispatch {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = pcCheckerEntry)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 5 [] ∅ ramCheckDispatchCtrlClobbers ∧
      y.pc = (if s.ctrl rDiff = 2 then 773 else 765) ∧
      y.ctrl rW = s.ctrl rM ∧ y.ctrl rM = s.ctrl rRowEnd ∧
      y.ctrl rTmp2 = 2 ∧
      y.ctrl rCond = (if s.ctrl rDiff = 2 then 1 else 0) := by
  by_cases ht : s.ctrl rDiff = 2 <;>
    refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
      simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_760, solverInstrAt_761, solverInstrAt_762, solverInstrAt_763,
      solverInstrAt_764, pcCheckerEntry, two_lt_ctrlBound n w, ht]
  all_goals
    intro i hi
    simp [ramCheckDispatchCtrlClobbers] at hi
    simp_all

def ramCheckNonsquarePrefixCtrlClobbers : Finset (Fin 16) := {rLo, rW, rCond}
def ramCheckNonsquarePrefixDataClobbers : Finset (Fin 8) := {dZero}

/-- Common non-square setup, from PC 765 through the predicate at PC 768.
It initializes the cursor, zero marker, candidate pivot and comparison flag. -/
theorem ramCheckNonsquarePrefix {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 765)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 4 [] ramCheckNonsquarePrefixDataClobbers
        ramCheckNonsquarePrefixCtrlClobbers ∧
      y.pc = 769 ∧ y.ctrl rLo = 0 ∧ y.ctrl rW = s.ctrl rI ∧
      y.ctrl rCond = (if s.ctrl rDiff < s.ctrl rOne then 1 else 0) ∧
      y.data dZero = BitVec.ofNat w 1 := by
  refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_765, solverInstrAt_766, solverInstrAt_767, solverInstrAt_768,
      ctrlBound_pos n w]
  all_goals
    intro i hi
    simp [ramCheckNonsquarePrefixDataClobbers, ramCheckNonsquarePrefixCtrlClobbers] at hi
    simp_all

def ramCheckNonsquareZeroCtrlClobbers : Finset (Fin 16) := ∅

/-- When the candidate pivot is not odd, the zero comparison skips the
diagonal copy and jumps to the first row check. -/
theorem ramCheckNonsquareZeroSuffix {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 769)
    (hcond : s.ctrl rCond = 0) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 2 [] ∅ ramCheckNonsquareZeroCtrlClobbers ∧
      y.pc = 791 := by
  refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_769, solverInstrAt_770, hcond]

def ramCheckNonsquareOddDataClobbers : Finset (Fin 8) := {dAcc}

/-- When the pivot comparison is nonzero, copy the candidate square term to
the accumulator before joining the row-check loop. -/
theorem ramCheckNonsquareOddSuffix {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 769)
    (hcond : s.ctrl rCond ≠ 0) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 3 [] ramCheckNonsquareOddDataClobbers ∅ ∧
      y.pc = 791 ∧ y.data dAcc = s.data dSh1 := by
  refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_769, solverInstrAt_771, solverInstrAt_772, ite_eq_left hcond]
  intro i hi
  simp [ramCheckNonsquareOddDataClobbers] at hi
  simp_all

/-- Finish the nonsquare setup from PC 765. The branch condition is taken
from the real comparison at 768, and the composed segment joins at PC 791. -/
theorem ramCheckNonsquareReady {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 765)
    (hbd : CtrlBounded s) :
    (∃ y : RamState n w,
      RamSegmentContract s y 6 [] ramCheckNonsquareDataClobbers
        ramCheckNonsquareCtrlClobbers ∧
      y.pc = 791 ∧ y.data dAcc = s.data dAcc) ∨
    (∃ y : RamState n w,
      RamSegmentContract s y 7 [] ramCheckNonsquareDataClobbers
        ramCheckNonsquareCtrlClobbers ∧
      y.pc = 791 ∧ y.data dAcc = s.data dSh1) := by
  obtain ⟨mid, hpre, hmidpc, hmidLo, hmidW, hmidCond, hmidData⟩ :=
    ramCheckNonsquarePrefix hrun hpc hbd
  by_cases hlt : s.ctrl rDiff < s.ctrl rOne
  · have hcond : mid.ctrl rCond ≠ 0 := by
      rw [hmidCond]
      simp [hlt]
    obtain ⟨y, hsuf, hypc, hyacc⟩ :=
      ramCheckNonsquareOddSuffix hpre.endpointRunning hmidpc hcond
        hpre.endpointBounded
    have htrans := ramSegmentContract_trans hpre hsuf
    have hcontract : RamSegmentContract s y 7 []
        ramCheckNonsquareDataClobbers ramCheckNonsquareCtrlClobbers := by
      simpa [ramCheckNonsquareDataClobbers,
        ramCheckNonsquareCtrlClobbers,
        ramCheckNonsquarePrefixDataClobbers,
        ramCheckNonsquarePrefixCtrlClobbers,
        ramCheckNonsquareOddDataClobbers] using htrans
    have hsh1 : mid.data dSh1 = s.data dSh1 :=
      hpre.dataFrame dSh1 (by decide)
    exact Or.inr ⟨y, hcontract, hypc, hyacc.trans hsh1⟩
  · have hcond : mid.ctrl rCond = 0 := by
      rw [hmidCond]
      simp [hlt]
    obtain ⟨y, hsuf, hypc⟩ :=
      ramCheckNonsquareZeroSuffix hpre.endpointRunning hmidpc hcond
        hpre.endpointBounded
    have htrans := ramSegmentContract_trans hpre hsuf
    have hcontract : RamSegmentContract s y 6 []
        ramCheckNonsquareDataClobbers ramCheckNonsquareCtrlClobbers := by
      apply ramSegmentContract_weaken htrans
      · simp [ramCheckNonsquareDataClobbers,
          ramCheckNonsquarePrefixDataClobbers]
      · simp [ramCheckNonsquareCtrlClobbers,
          ramCheckNonsquarePrefixCtrlClobbers,
          ramCheckNonsquareZeroCtrlClobbers]
    have hacc : y.data dAcc = s.data dAcc := by
      have hmidAcc : mid.data dAcc = s.data dAcc :=
        hpre.dataFrame dAcc (by decide)
      have hyMid : y.data dAcc = mid.data dAcc :=
        hsuf.dataFrame dAcc (by simp)
      exact hyMid.trans hmidAcc
    exact Or.inl ⟨y, hcontract, hypc, hacc⟩

def ramCheckSetupCtrlClobbers : Finset (Fin 16) :=
  ramCheckDispatchCtrlClobbers ∪ ramCheckNonsquareCtrlClobbers

/-- Compose the real PC 760 dispatch with the nonsquare setup. This preserves
the original accumulator on the zero branch and copies the square marker on
the nonzero branch. -/
theorem ramCheckNonsquareFromEntry {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 760)
    (hdiff : s.ctrl rDiff ≠ 2) (hbd : CtrlBounded s) :
    (∃ y : RamState n w,
      RamSegmentContract s y 11 [] ramCheckNonsquareDataClobbers
        ramCheckSetupCtrlClobbers ∧
      y.pc = 791 ∧ y.data dAcc = s.data dAcc) ∨
    (∃ y : RamState n w,
      RamSegmentContract s y 12 [] ramCheckNonsquareDataClobbers
        ramCheckSetupCtrlClobbers ∧
      y.pc = 791 ∧ y.data dAcc = s.data dSh1) := by
  obtain ⟨mid, hdispatch, hmidpc, _, _, _, _⟩ :=
    ramCheckDispatch hrun hpc hbd
  have hmidDiff : mid.ctrl rDiff = s.ctrl rDiff := by
    exact hdispatch.ctrlFrame rDiff (by decide)
  have hmidpc' : mid.pc = 765 := by
    rw [hmidpc]
    simp [hdiff]
  rcases ramCheckNonsquareReady hdispatch.endpointRunning hmidpc'
      hdispatch.endpointBounded with hzero | hodd
  · obtain ⟨y, hready, hypc, hacc⟩ := hzero
    have htrans := ramSegmentContract_trans hdispatch hready
    have hcontract : RamSegmentContract s y 11 []
        ramCheckNonsquareDataClobbers ramCheckSetupCtrlClobbers := by
      simpa [ramCheckSetupCtrlClobbers, ramCheckNonsquareCtrlClobbers,
        ramCheckDispatchCtrlClobbers, ramCheckNonsquareDataClobbers] using htrans
    have hdata : mid.data dAcc = s.data dAcc :=
      hdispatch.dataFrame dAcc (by simp)
    exact Or.inl ⟨y, hcontract, hypc, hacc.trans hdata⟩
  · obtain ⟨y, hready, hypc, hacc⟩ := hodd
    have htrans := ramSegmentContract_trans hdispatch hready
    have hcontract : RamSegmentContract s y 12 []
        ramCheckNonsquareDataClobbers ramCheckSetupCtrlClobbers := by
      simpa [ramCheckSetupCtrlClobbers, ramCheckNonsquareCtrlClobbers,
        ramCheckDispatchCtrlClobbers, ramCheckNonsquareDataClobbers] using htrans
    have hdata : mid.data dSh1 = s.data dSh1 :=
      hdispatch.dataFrame dSh1 (by simp)
    exact Or.inr ⟨y, hcontract, hypc, hacc.trans hdata⟩

def ramCheckSquarePrefixCtrlClobbers : Finset (Fin 16) := {rTmp2, rCond}

/-- Compute the residual-width discriminator and take the corresponding
square setup branch. The input bound on `rLo` ensures both additions fit the
control-word range. -/
theorem ramCheckSquarePrefix {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 773)
    (hlo : s.ctrl rLo ≤ w) (hOne : s.ctrl rOne = 1)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 4 [] ∅ ramCheckSquarePrefixCtrlClobbers ∧
      y.pc = (if 2 * s.ctrl rLo + 1 = s.ctrl rW then 784 else 777) ∧
      y.ctrl rTmp2 = 2 * s.ctrl rLo + 1 ∧
      y.ctrl rCond = (if 2 * s.ctrl rLo + 1 = s.ctrl rW then 1 else 0) := by
  have twice : s.ctrl rLo + s.ctrl rLo = 2 * s.ctrl rLo := by omega
  have b : 2 * s.ctrl rLo < ctrlBound n w := by apply lt_ctrlBound_of_le_two_mul; omega
  have bc : 2 * s.ctrl rLo + 1 < ctrlBound n w := by apply lt_ctrlBound_of_le_two_mul; omega
  have bw := hbd rW
  by_cases ht : 2 * s.ctrl rLo + 1 = s.ctrl rW <;>
    refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_773, solverInstrAt_774, solverInstrAt_775, solverInstrAt_776, hOne,
      twice, b, bc, bw, ht]
  all_goals
    intro i hi
    simp [ramCheckSquarePrefixCtrlClobbers] at hi
    simp_all

def ramCheckSquareUnequalDataClobbers : Finset (Fin 8) := {dZero}
def ramCheckSquareUnequalCtrlClobbers : Finset (Fin 16) :=
  {rW, rM, rDiff, rLo}

/-- The unequal discriminator branch records a residual width of `2*s0+2`
and joins the triangular scan at PC 791. -/
theorem ramCheckSquareUnequalSuffix {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 777)
    (s0 : ℕ) (hs0 : s0 ≤ w)
    (htmp2 : s.ctrl rTmp2 = 2 * s0 + 1)
    (hOne : s.ctrl rOne = 1) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 7 [] ramCheckSquareUnequalDataClobbers
        ramCheckSquareUnequalCtrlClobbers ∧
      y.pc = 791 ∧ y.ctrl rDiff = 2 * s0 + 2 ∧
      y.ctrl rLo = 0 ∧ y.data dZero = BitVec.ofNat w 1 ∧
      y.ctrl rW = s.ctrl rI ∧ y.ctrl rM = s.ctrl rRowEnd := by
  have b : 2 * s0 + 1 + 1 < ctrlBound n w := by apply lt_ctrlBound_of_le_two_mul; omega
  refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_777, solverInstrAt_778, solverInstrAt_779, solverInstrAt_780,
      solverInstrAt_781, solverInstrAt_782, solverInstrAt_783, ctrlBound_pos n w, htmp2, hOne, b]
  all_goals
    intro i hi
    simp [ramCheckSquareUnequalDataClobbers, ramCheckSquareUnequalCtrlClobbers] at hi
    simp_all

def ramCheckSquareEqualCtrlClobbers : Finset (Fin 16) :=
  {rW, rM, rDiff, rLo}

/-- The residual-one branch records the distinct evaluator tag `2*s0+3` and
joins the same triangular scan. -/
theorem ramCheckSquareEqualSuffix {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 784)
    (s0 : ℕ) (hs0 : s0 ≤ w)
    (htmp2 : s.ctrl rTmp2 = 2 * s0 + 1)
    (hOne : s.ctrl rOne = 1) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 7 [] ramCheckSquareUnequalDataClobbers
        ramCheckSquareEqualCtrlClobbers ∧
      y.pc = 791 ∧ y.ctrl rDiff = 2 * s0 + 3 ∧
      y.ctrl rLo = 0 ∧ y.data dZero = BitVec.ofNat w 1 ∧
      y.ctrl rW = s.ctrl rI ∧ y.ctrl rM = s.ctrl rRowEnd := by
  have b : 2 * s0 + 1 + 1 < ctrlBound n w := by apply lt_ctrlBound_of_le_two_mul; omega
  have bc : 2 * s0 + 1 + 1 + 1 < ctrlBound n w := by apply lt_ctrlBound_of_le_two_mul; omega
  refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_784, solverInstrAt_785, solverInstrAt_786, solverInstrAt_787,
      solverInstrAt_788, solverInstrAt_789, solverInstrAt_790, ctrlBound_pos n w, htmp2, hOne, b, bc]
  all_goals
    intro i hi
    simp [ramCheckSquareUnequalDataClobbers, ramCheckSquareEqualCtrlClobbers] at hi
    simp_all

def ramCheckSquareSetupCtrlClobbers : Finset (Fin 16) :=
  ramCheckSquarePrefixCtrlClobbers ∪ ramCheckSquareEqualCtrlClobbers

/-- Compose the common discriminator with the two residual-width suffixes.
The resulting square setup has an exact trace to PC 791 on both branches. -/
theorem ramCheckSquareReady {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 773)
    (hlo : s.ctrl rLo ≤ w) (hOne : s.ctrl rOne = 1)
    (hbd : CtrlBounded s) :
    (∃ y : RamState n w,
      RamSegmentContract s y 11 [] ramCheckSquareUnequalDataClobbers
        ramCheckSquareSetupCtrlClobbers ∧
      2 * s.ctrl rLo + 1 ≠ s.ctrl rW ∧
      y.pc = 791 ∧ y.ctrl rDiff = 2 * s.ctrl rLo + 2 ∧
      y.ctrl rLo = 0 ∧ y.data dZero = BitVec.ofNat w 1 ∧
      y.ctrl rW = s.ctrl rI ∧ y.ctrl rM = s.ctrl rRowEnd) ∨
    (∃ y : RamState n w,
      RamSegmentContract s y 11 [] ramCheckSquareUnequalDataClobbers
        ramCheckSquareSetupCtrlClobbers ∧
      2 * s.ctrl rLo + 1 = s.ctrl rW ∧
      y.pc = 791 ∧ y.ctrl rDiff = 2 * s.ctrl rLo + 3 ∧
      y.ctrl rLo = 0 ∧ y.data dZero = BitVec.ofNat w 1 ∧
      y.ctrl rW = s.ctrl rI ∧ y.ctrl rM = s.ctrl rRowEnd) := by
  obtain ⟨mid, hpre, hmidpc, hmidtmp2, hmidcond⟩ :=
    ramCheckSquarePrefix hrun hpc hlo hOne hbd
  have hmidOne : mid.ctrl rOne = s.ctrl rOne :=
    hpre.ctrlFrame rOne (by decide)
  by_cases heq : 2 * s.ctrl rLo + 1 = s.ctrl rW
  · have hmidpc' : mid.pc = 784 := by rw [hmidpc]; simp [heq]
    obtain ⟨y, hsuf, hypc, hdiff, hlo', hzero, hW, hM⟩ :=
      ramCheckSquareEqualSuffix hpre.endpointRunning hmidpc'
        (s.ctrl rLo) hlo hmidtmp2 (by rw [hmidOne]; exact hOne)
        hpre.endpointBounded
    have htrans := ramSegmentContract_trans hpre hsuf
    have hcontract : RamSegmentContract s y 11 []
        ramCheckSquareUnequalDataClobbers ramCheckSquareSetupCtrlClobbers := by
      apply ramSegmentContract_weaken htrans
      · simp [ramCheckSquareUnequalDataClobbers]
      · rfl
    have hW' : y.ctrl rW = s.ctrl rI := by
      rw [hW, hpre.ctrlFrame rI (by decide)]
    have hM' : y.ctrl rM = s.ctrl rRowEnd := by
      rw [hM, hpre.ctrlFrame rRowEnd (by decide)]
    exact Or.inr ⟨y, hcontract, heq, hypc, hdiff, hlo', hzero, hW', hM'⟩
  · have hmidpc' : mid.pc = 777 := by rw [hmidpc]; simp [heq]
    obtain ⟨y, hsuf, hypc, hdiff, hlo', hzero, hW, hM⟩ :=
      ramCheckSquareUnequalSuffix hpre.endpointRunning hmidpc'
        (s.ctrl rLo) hlo hmidtmp2 (by rw [hmidOne]; exact hOne)
        hpre.endpointBounded
    have htrans := ramSegmentContract_trans hpre hsuf
    have hcontract : RamSegmentContract s y 11 []
        ramCheckSquareUnequalDataClobbers ramCheckSquareSetupCtrlClobbers := by
      apply ramSegmentContract_weaken htrans
      · simp [ramCheckSquareUnequalDataClobbers]
      · rfl
    have hW' : y.ctrl rW = s.ctrl rI := by
      rw [hW, hpre.ctrlFrame rI (by decide)]
    have hM' : y.ctrl rM = s.ctrl rRowEnd := by
      rw [hM, hpre.ctrlFrame rRowEnd (by decide)]
    exact Or.inl ⟨y, hcontract, heq, hypc, hdiff, hlo', hzero, hW', hM'⟩

def ramCheckSquareEntryCtrlClobbers : Finset (Fin 16) :=
  ramCheckDispatchCtrlClobbers ∪ ramCheckSquareSetupCtrlClobbers

/-- Full square-constructor setup from the checker entry, including the
dispatch, residual comparison and both residual-width suffixes. -/
theorem ramCheckSquareFromEntry {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 760)
    (hDiff : s.ctrl rDiff = 2) (hlo : s.ctrl rLo ≤ w)
    (hOne : s.ctrl rOne = 1) (hbd : CtrlBounded s) :
    (∃ y : RamState n w,
      RamSegmentContract s y 16 [] ramCheckSquareUnequalDataClobbers
        ramCheckSquareEntryCtrlClobbers ∧
      2 * s.ctrl rLo + 1 ≠ s.ctrl rM ∧
      y.pc = 791 ∧ y.ctrl rDiff = 2 * s.ctrl rLo + 2 ∧
      y.ctrl rLo = 0 ∧ y.data dZero = BitVec.ofNat w 1 ∧
      y.ctrl rW = s.ctrl rI ∧ y.ctrl rM = s.ctrl rRowEnd) ∨
    (∃ y : RamState n w,
      RamSegmentContract s y 16 [] ramCheckSquareUnequalDataClobbers
        ramCheckSquareEntryCtrlClobbers ∧
      2 * s.ctrl rLo + 1 = s.ctrl rM ∧
      y.pc = 791 ∧ y.ctrl rDiff = 2 * s.ctrl rLo + 3 ∧
      y.ctrl rLo = 0 ∧ y.data dZero = BitVec.ofNat w 1 ∧
      y.ctrl rW = s.ctrl rI ∧ y.ctrl rM = s.ctrl rRowEnd) := by
  obtain ⟨mid, hdispatch, hmidpc, hmidW, _, _, _⟩ :=
    ramCheckDispatch hrun hpc hbd
  have hmidpc' : mid.pc = 773 := by rw [hmidpc, hDiff]; simp
  have hmidLo : mid.ctrl rLo = s.ctrl rLo :=
    hdispatch.ctrlFrame rLo (by decide)
  have hmidOne : mid.ctrl rOne = s.ctrl rOne :=
    hdispatch.ctrlFrame rOne (by decide)
  rcases ramCheckSquareReady hdispatch.endpointRunning hmidpc'
      (by rw [hmidLo]; exact hlo) (by rw [hmidOne]; exact hOne)
      hdispatch.endpointBounded with hne | heq
  · obtain ⟨y, hsetup, hselect, hypc, hdiff, hlo', hzero, hW, hM⟩ := hne
    have htrans := ramSegmentContract_trans hdispatch hsetup
    have hcontract : RamSegmentContract s y 16 []
        ramCheckSquareUnequalDataClobbers ramCheckSquareEntryCtrlClobbers := by
      apply ramSegmentContract_weaken htrans
      · simp [ramCheckSquareUnequalDataClobbers]
      · rfl
    exact Or.inl ⟨y, hcontract, by simpa [hmidLo, hmidW] using hselect, hypc,
      by rw [hmidLo] at hdiff; exact hdiff,
      hlo', hzero,
      by simpa [hdispatch.ctrlFrame rI (by decide)] using hW,
      by simpa [hdispatch.ctrlFrame rRowEnd (by decide)] using hM⟩
  · obtain ⟨y, hsetup, hselect, hypc, hdiff, hlo', hzero, hW, hM⟩ := heq
    have htrans := ramSegmentContract_trans hdispatch hsetup
    have hcontract : RamSegmentContract s y 16 []
        ramCheckSquareUnequalDataClobbers ramCheckSquareEntryCtrlClobbers := by
      apply ramSegmentContract_weaken htrans
      · simp [ramCheckSquareUnequalDataClobbers]
      · rfl
    exact Or.inr ⟨y, hcontract, by simpa [hmidLo, hmidW] using hselect, hypc,
      by rw [hmidLo] at hdiff; exact hdiff,
      hlo', hzero,
      by simpa [hdispatch.ctrlFrame rI (by decide)] using hW,
      by simpa [hdispatch.ctrlFrame rRowEnd (by decide)] using hM⟩

/-- Odd-cross setup from the real checker entry. The tag and comparison
select the copy at 771, and the composed trace reaches the scan with its odd
coefficient retained in `dAcc`. -/
theorem ramCheckOddFromEntry {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 760)
    (hDiff : s.ctrl rDiff = 0) (hOne : s.ctrl rOne = 1)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 12 [] ramCheckNonsquareDataClobbers
        ramCheckSetupCtrlClobbers ∧
      y.pc = 791 ∧ y.ctrl rDiff = 0 ∧ y.ctrl rLo = 0 ∧
      y.data dZero = BitVec.ofNat w 1 ∧ y.data dAcc = s.data dSh1 ∧
      y.ctrl rW = s.ctrl rI ∧ y.ctrl rM = s.ctrl rRowEnd := by
  obtain ⟨mid, hdispatch, hmidpc, _, hmidM, _, _⟩ :=
    ramCheckDispatch hrun hpc hbd
  have hmidDiff : mid.ctrl rDiff = 0 := by
    rw [hdispatch.ctrlFrame rDiff (by decide), hDiff]
  have hmidOne : mid.ctrl rOne = 1 := by
    rw [hdispatch.ctrlFrame rOne (by decide), hOne]
  have hmidpc' : mid.pc = 765 := by rw [hmidpc, hDiff]; simp
  obtain ⟨pref, hpre, hprefpc, hprefLo, hprefW, hprefCond, hprefZero⟩ :=
    ramCheckNonsquarePrefix hdispatch.endpointRunning hmidpc'
      hdispatch.endpointBounded
  have hcond : pref.ctrl rCond ≠ 0 := by
    rw [hprefCond, hmidDiff, hmidOne]
    norm_num
  obtain ⟨y, hsuf, hyPc, hyAcc⟩ :=
    ramCheckNonsquareOddSuffix hpre.endpointRunning hprefpc hcond
      hpre.endpointBounded
  have hmidtrans := ramSegmentContract_trans hpre hsuf
  have hmidcontract : RamSegmentContract mid y 7 []
      ramCheckNonsquareDataClobbers ramCheckNonsquareCtrlClobbers := by
    simpa [ramCheckNonsquareDataClobbers,
      ramCheckNonsquareCtrlClobbers,
      ramCheckNonsquarePrefixDataClobbers,
      ramCheckNonsquarePrefixCtrlClobbers,
      ramCheckNonsquareOddDataClobbers] using hmidtrans
  have htrans := ramSegmentContract_trans hdispatch hmidcontract
  have hcontract : RamSegmentContract s y 12 []
      ramCheckNonsquareDataClobbers ramCheckSetupCtrlClobbers := by
    apply ramSegmentContract_weaken htrans
    · simp [ramCheckNonsquareDataClobbers]
    · rfl
  have hdiffY : y.ctrl rDiff = 0 := by
    rw [hcontract.ctrlFrame rDiff (by decide), hDiff]
  have hloY : y.ctrl rLo = 0 := by
    have hyLo : y.ctrl rLo = pref.ctrl rLo := hsuf.ctrlFrame rLo (by simp)
    exact hyLo.trans hprefLo
  have hzeroY : y.data dZero = BitVec.ofNat w 1 := by
    have hzeroSuf : y.data dZero = pref.data dZero :=
      hsuf.dataFrame dZero (by decide)
    exact hzeroSuf.trans hprefZero
  have hsh1 : pref.data dSh1 = mid.data dSh1 :=
    hpre.dataFrame dSh1 (by decide)
  have hsh1Mid : mid.data dSh1 = s.data dSh1 :=
    hdispatch.dataFrame dSh1 (by simp)
  have haccY : y.data dAcc = s.data dSh1 := by
    exact hyAcc.trans (hsh1.trans hsh1Mid)
  have hWY : y.ctrl rW = s.ctrl rI := by
    calc
      y.ctrl rW = pref.ctrl rW := hsuf.ctrlFrame rW (by simp)
      _ = mid.ctrl rI := hprefW
      _ = s.ctrl rI := hdispatch.ctrlFrame rI (by decide)
  have hMY : y.ctrl rM = s.ctrl rRowEnd := by
    calc
      y.ctrl rM = mid.ctrl rM :=
        hmidcontract.ctrlFrame rM (by decide)
      _ = s.ctrl rRowEnd := hmidM
  exact ⟨y, hcontract, hyPc, hdiffY, hloY, hzeroY, haccY, hWY, hMY⟩

/-- Diagonal-zero setup from the real checker entry. The comparison skips the
square copy, preserving the inverse in `dAcc` for the verifier scan. -/
theorem ramCheckZeroFromEntry {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 760)
    (hDiff : s.ctrl rDiff = 1) (hOne : s.ctrl rOne = 1)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 11 [] ramCheckNonsquareDataClobbers
        ramCheckSetupCtrlClobbers ∧
      y.pc = 791 ∧ y.ctrl rDiff = 1 ∧ y.ctrl rLo = 0 ∧
      y.data dZero = BitVec.ofNat w 1 ∧ y.data dAcc = s.data dAcc ∧
      y.ctrl rW = s.ctrl rI ∧ y.ctrl rM = s.ctrl rRowEnd := by
  obtain ⟨mid, hdispatch, hmidpc, _, hmidM, _, _⟩ :=
    ramCheckDispatch hrun hpc hbd
  have hmidDiff : mid.ctrl rDiff = 1 := by
    rw [hdispatch.ctrlFrame rDiff (by decide), hDiff]
  have hmidOne : mid.ctrl rOne = 1 := by
    rw [hdispatch.ctrlFrame rOne (by decide), hOne]
  have hmidpc' : mid.pc = 765 := by rw [hmidpc, hDiff]; simp
  obtain ⟨pref, hpre, hprefpc, hprefLo, hprefW, hprefCond, hprefZero⟩ :=
    ramCheckNonsquarePrefix hdispatch.endpointRunning hmidpc'
      hdispatch.endpointBounded
  have hcond : pref.ctrl rCond = 0 := by
    rw [hprefCond, hmidDiff, hmidOne]
    norm_num
  obtain ⟨y, hsuf, hyPc⟩ :=
    ramCheckNonsquareZeroSuffix hpre.endpointRunning hprefpc hcond
      hpre.endpointBounded
  have hmidtrans := ramSegmentContract_trans hpre hsuf
  have hmidcontract : RamSegmentContract mid y 6 []
      ramCheckNonsquareDataClobbers ramCheckNonsquareCtrlClobbers := by
    apply ramSegmentContract_weaken hmidtrans
    · simp [ramCheckNonsquareDataClobbers,
        ramCheckNonsquarePrefixDataClobbers]
    · rfl
  have htrans := ramSegmentContract_trans hdispatch hmidcontract
  have hcontract : RamSegmentContract s y 11 []
      ramCheckNonsquareDataClobbers ramCheckSetupCtrlClobbers := by
    apply ramSegmentContract_weaken htrans
    · simp [ramCheckNonsquareDataClobbers]
    · rfl
  have hdiffY : y.ctrl rDiff = 1 := by
    rw [hcontract.ctrlFrame rDiff (by decide), hDiff]
  have hloY : y.ctrl rLo = 0 := by
    have hyLo : y.ctrl rLo = pref.ctrl rLo :=
      hsuf.ctrlFrame rLo (by simp [ramCheckNonsquareZeroCtrlClobbers])
    exact hyLo.trans hprefLo
  have hzeroY : y.data dZero = BitVec.ofNat w 1 := by
    have hzeroSuf : y.data dZero = pref.data dZero :=
      hsuf.dataFrame dZero (by simp)
    exact hzeroSuf.trans hprefZero
  have haccY : y.data dAcc = s.data dAcc := by
    have haccSuf : y.data dAcc = pref.data dAcc := hsuf.dataFrame dAcc (by simp)
    have haccPref : pref.data dAcc = mid.data dAcc := hpre.dataFrame dAcc (by decide)
    have haccMid : mid.data dAcc = s.data dAcc := hdispatch.dataFrame dAcc (by simp)
    exact haccSuf.trans (haccPref.trans haccMid)
  have hWY : y.ctrl rW = s.ctrl rI := by
    calc
      y.ctrl rW = pref.ctrl rW :=
        hsuf.ctrlFrame rW (by simp [ramCheckNonsquareZeroCtrlClobbers])
      _ = mid.ctrl rI := hprefW
      _ = s.ctrl rI := hdispatch.ctrlFrame rI (by decide)
  have hMY : y.ctrl rM = s.ctrl rRowEnd := by
    calc
      y.ctrl rM = mid.ctrl rM :=
        hmidcontract.ctrlFrame rM (by decide)
      _ = s.ctrl rRowEnd := hmidM
  exact ⟨y, hcontract, hyPc, hdiffY, hloY, hzeroY, haccY, hWY, hMY⟩

def ramCheckRowStartCtrlClobbers : Finset (Fin 16) := {rCond, rCursor}

/-- At the start of a nonempty outer row, the machine checks both loop
guards, initializes the cursor to the row index, and reaches the first
coefficient decision at PC 799. This is the actual five-instruction prefix
of the triangular scan, with no input or output events. -/
theorem ramCheckRowStart {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 791)
    (hrow : s.ctrl rLo < s.ctrl rN) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 5 [] ∅ ramCheckRowStartCtrlClobbers ∧
      y.pc = 799 ∧ y.ctrl rCursor = s.ctrl rLo ∧
      y.ctrl rLo = s.ctrl rLo := by
  refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_791, solverInstrAt_792, solverInstrAt_794, solverInstrAt_795,
      solverInstrAt_796, hrow]
  intro i hi
  simp [ramCheckRowStartCtrlClobbers] at hi
  simp_all

/-- The diagonal arm of the checker marks the first factor pair, then enters
the real evaluator call at PC 918. The segment contract composes the four
machine instructions and carries the empty input/output traces. -/
theorem ramCheckDiagonalEvalEntry {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 799)
    (heq : s.ctrl rCursor = s.ctrl rLo) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 4 [] {dTmp} {rCond} ∧
      y.pc = 918 ∧ y.data dTmp = BitVec.ofNat w 1 := by
  refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_799, solverInstrAt_800, solverInstrAt_870, solverInstrAt_871, heq]
  all_goals
    intro i hi
    simp [Finset.mem_singleton] at hi
    simp_all

/-- Later coordinates in a row take the off-diagonal arm: the equality test
falls through to PC 801 and enters the same evaluator without resetting the
saved first factor pair. -/
theorem ramCheckOffDiagonalEvalEntry {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 799)
    (hne : s.ctrl rCursor ≠ s.ctrl rLo) (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 3 [] ∅ {rCond} ∧
      y.pc = 918 ∧ y.ctrl rCond = 0 ∧
      y.ctrl rCursor = s.ctrl rCursor ∧ y.ctrl rLo = s.ctrl rLo := by
  refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_799, solverInstrAt_800, solverInstrAt_801, hne]
  intro i hi
  simp [Finset.mem_singleton] at hi
  simp_all

/-- Repackage the already proved evaluator execution as a composable segment.
Its cost, exact loads, safety and returned values are inherited from the same
`ramEvalCall_correct` trace used by the checker. -/
theorem ramCheckEvalSegment {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w)
    (params : CandidateBranch n (w - e)) (k : Fin n) (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 918)
    (hDiff : s.ctrl rDiff = evalTagOf params)
    (hW : s.ctrl rW = (evalPivOf params).val)
    (hM : s.ctrl rM = evalMOf params) (hN : s.ctrl rN = n)
    (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hCur : s.ctrl rCursor = k.val)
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
    ∃ steps y, steps ≤ 288 ∧
      RamSegmentContract s y steps (evalLoadsOf params k)
        ramCheckEvalDataClobbers ramCheckEvalCtrlClobbers ∧
      (((s.ctrl rCursor ≠ s.ctrl rLo ∧ y.pc = 847) ∨
        (s.ctrl rCursor = s.ctrl rLo ∧ s.data dTmp = 1 ∧ y.pc = 872) ∨
        (s.ctrl rCursor = s.ctrl rLo ∧ s.data dTmp ≠ 1 ∧ y.pc = 911)) ∧
      truncBV w (w - e) (y.data dX) =
        enc w (evalLM (activeFormAt Q e he.le) params k).1 ∧
      truncBV w (w - e) (y.data dCell) =
        enc w (evalLM (activeFormAt Q e he.le) params k).2 ∧
      y.data dCell = enc w (evalLM (activeFormAt Q e he.le) params k).2) := by
  obtain ⟨steps, y, hsteps, hfin, hret, hyrun, hvX, hvCell, hcanon, hloads,
      hdata, hctrl, hstores, hinput', houtput', hbd', hpreRun, hpreNe,
      hpreLt, hnewton⟩ :=
    ramEvalCall_correct hn hw he Q params k s hrun hpc hDiff hW hM hN hOne
      hE hCur hdAcc hdOne hsq hinput hbd
  have hypc : y.pc < 2048 := by
    rcases hret with ⟨_, hpcY⟩ | ⟨_, _, hpcY⟩ | ⟨_, _, hpcY⟩ <;> omega
  have hcontract : RamSegmentContract s y steps (evalLoadsOf params k)
      ramCheckEvalDataClobbers ramCheckEvalCtrlClobbers := by
    refine ⟨hfin, hyrun, hbd', hypc, hinput', houtput', hloads, hstores,
      ?_, ?_, hpreRun, ?_, hnewton⟩
    · intro d hd
      have hd' : d ≠ dX ∧ d ≠ dCell ∧ d ≠ dOut := by
        simpa [ramCheckEvalDataClobbers, Finset.mem_insert,
          Finset.mem_singleton] using hd
      exact hdata d hd'.1 hd'.2.1 hd'.2.2
    · intro c hc
      have hc' : c ≠ rCond ∧ c ≠ rHi ∧ c ≠ rTmp ∧ c ≠ rTmp2 ∧
          c ≠ rMid ∧ c ≠ rAddr ∧ c ≠ rI ∧ c ≠ rRowEnd := by
        simpa [ramCheckEvalCtrlClobbers, Finset.mem_insert,
          Finset.mem_singleton] using hc
      exact hctrl c hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2.1
        hc'.2.2.2.2.1 hc'.2.2.2.2.2.1 hc'.2.2.2.2.2.2.1
        hc'.2.2.2.2.2.2.2
    · intro q hq
      exact ⟨hpreLt q hq, hpreNe q hq⟩
  exact ⟨steps, y, hsteps, hcontract, hret, hvX, hvCell, hcanon⟩

/-- The diagonal arm retains the evaluated pair, multiplies it in the
physical word, and prepares the row and column indices for the target load.
The returned product is exactly the result of the three data instructions. -/
theorem ramCheckDiagonalProductEntry {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 872)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 5 []
        (({dSh1} ∪ {dTmp}) ∪ {dX}) ({rI} ∪ {rRowEnd}) ∧
      y.pc = 877 ∧ y.data dX = s.data dX * s.data dCell ∧
      y.ctrl rI = s.ctrl rLo ∧ y.ctrl rRowEnd = s.ctrl rCursor ∧
      y.data dSh1 = s.data dX ∧ y.data dTmp = s.data dCell ∧
      runningPcVisitsAt solverInstrAt 896 5 s = 0 := by
  refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_872, solverInstrAt_873, solverInstrAt_874, solverInstrAt_875,
      solverInstrAt_876, runningPcVisitsAt, true_and]
  all_goals
    intro i hi
    simp at hi
    simp_all

def ramCheckTargetCtrlClobbers : Finset (Fin 16) :=
  {rCond, rHi, rTmp, rTmp2, rMid, rAddr}

/-- Package the existing diagonal packed-input access as a segment contract.
It performs one exact indexed coefficient load and leaves the target in its
canonical active-width representation at the shared comparison cutpoint. -/
theorem ramCheckDiagonalTargetSegment {n w e : ℕ} (hn : 1 ≤ n)
    (hw : 1 ≤ w) (he : e < w) (Q : FormalQuadraticForm n w)
    {a b : Fin n} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 877)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ steps y, steps ≤ 15 ∧
      RamSegmentContract s y steps [triAddr n a.val b.val] {dCell}
        ramCheckTargetCtrlClobbers ∧
      y.pc = 894 ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      runningPcVisitsAt solverInstrAt 896 steps s = 0 := by
  obtain ⟨steps, y, hsteps, hfin, hpcY, hyrun, hcell, haddr, hloads,
      hdata, hctrl, hstores, hinput', houtput', hbd', hpreRun,
      hpreNe, hpreLt, hpreLt896, hnewton⟩ :=
    ramLoadActTargDiag_correct hn hw he Q s hrun hpc ha hb hN hOne hE
      hinput hbd
  have hcontract : RamSegmentContract s y steps [triAddr n a.val b.val]
      {dCell} ramCheckTargetCtrlClobbers := by
    refine ⟨hfin, hyrun, hbd', by omega, hinput', houtput', hloads,
      hstores, ?_, ?_, hpreRun, ?_, hnewton⟩
    · intro d hd
      have hne : d ≠ dCell := by
        intro heq
        subst d
        exact hd (by simp)
      exact hdata d hne
    · intro c hc
      have hc' : c ≠ rCond ∧ c ≠ rHi ∧ c ≠ rTmp ∧ c ≠ rTmp2 ∧
          c ≠ rMid ∧ c ≠ rAddr := by
        simpa [ramCheckTargetCtrlClobbers, Finset.mem_insert,
          Finset.mem_singleton] using hc
      exact hctrl c hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2.1
        hc'.2.2.2.2.1 hc'.2.2.2.2.2
    · intro q hq
      exact ⟨hpreLt q hq, hpreNe q hq⟩
  have hnoCompare := runningPcVisitsAt_eq_zero_of_pc_ne solverInstrAt 896
    steps s (fun q hq => by
      have h := hpreLt896 q hq
      omega)
  exact ⟨steps, y, hsteps, hcontract, hpcY, hcell, haddr, hnoCompare⟩

def ramCheckCompareDataClobbers : Finset (Fin 8) := {dX, dZero}
def ramCheckCompareCtrlClobbers : Finset (Fin 16) := {rCond, rCursor}

/-- Compare one reconstructed coefficient with the active input word and
return to the inner loop. The Boolean branch is the equality of the
physical-width shift/truncate result with the already loaded active target.
The mismatch path clears the persistent checker flag before returning. -/
theorem ramCheckCompareSuffix {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 894)
    (hE : s.ctrl rE < w) (hOne : s.ctrl rOne = 1)
    (hinc : s.ctrl rCursor + 1 < ctrlBound n w) (hbd : CtrlBounded s) :
    let checkerEq : Prop :=
      (s.data dX <<< s.ctrl rE) >>> s.ctrl rE = s.data dCell
    (checkerEq ∧ ∃ y : RamState n w,
      RamSegmentContract s y 6 [] ramCheckCompareDataClobbers
        ramCheckCompareCtrlClobbers ∧
      y.pc = 795 ∧ y.ctrl rCursor = s.ctrl rCursor + 1 ∧
      y.data dZero = s.data dZero ∧
      runningPcVisitsAt solverInstrAt 896 6 s = 1) ∨
    (¬ checkerEq ∧ ∃ y : RamState n w,
      RamSegmentContract s y 7 [] ramCheckCompareDataClobbers
        ramCheckCompareCtrlClobbers ∧
      y.pc = 795 ∧ y.ctrl rCursor = s.ctrl rCursor + 1 ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      runningPcVisitsAt solverInstrAt 896 7 s = 1) := by
  dsimp only
  by_cases h : (s.data dX <<< s.ctrl rE) >>> s.ctrl rE = s.data dCell
  · refine Or.inl ⟨h, ?_⟩
    refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
      simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
        Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
        hrun, hpc, solverInstrAt_894, solverInstrAt_895, solverInstrAt_896, solverInstrAt_897,
        solverInstrAt_899, solverInstrAt_900, runningPcVisitsAt, true_and, hE, hOne, hinc, h]
    all_goals
      intro i hi
      simp [ramCheckCompareDataClobbers, ramCheckCompareCtrlClobbers] at hi
      simp_all
  · refine Or.inr ⟨h, ?_⟩
    refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
      simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
        Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
        hrun, hpc, solverInstrAt_894, solverInstrAt_895, solverInstrAt_896, solverInstrAt_897,
        solverInstrAt_898, solverInstrAt_899, solverInstrAt_900, runningPcVisitsAt, true_and, hE, hOne,
        hinc, h]
    all_goals
      intro i hi
      simp [ramCheckCompareDataClobbers, ramCheckCompareCtrlClobbers] at hi
      simp_all

def ramCheckCellDataClobbers : Finset (Fin 8) :=
  ((({dSh1} ∪ {dTmp}) ∪ {dX}) ∪ {dCell}) ∪ ramCheckCompareDataClobbers
def ramCheckCellCtrlClobbers : Finset (Fin 16) :=
  (({rI} ∪ {rRowEnd}) ∪ ramCheckTargetCtrlClobbers) ∪
    ramCheckCompareCtrlClobbers

/-- Execute one diagonal candidate check from its evaluated local factor pair.
The product, packed target read and equality suffix are composed as segments;
the returned flag is the old flag conjoined with the formal factor equality. -/
theorem ramCheckDiagonalCell {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w)
    (params : CandidateBranch n (w - e)) (i : Fin n) (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 872)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hLo : s.ctrl rLo = i.val) (hCursor : s.ctrl rCursor = i.val)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s)
    (hleft : truncBV w (w - e) (s.data dX) =
      enc w (evalLM (activeFormAt Q e he.le) params i).1)
    (hright : truncBV w (w - e) (s.data dCell) =
      enc w (evalLM (activeFormAt Q e he.le) params i).2) :
    ∃ steps y, steps ≤ 27 ∧
      RamSegmentContract s y steps [triAddr n i.val i.val]
        ramCheckCellDataClobbers ramCheckCellCtrlClobbers ∧
      y.pc = 795 ∧ y.ctrl rCursor = i.val + 1 ∧
      (y.data dZero = if
        (evalLM (activeFormAt Q e he.le) params i).1 *
          (evalLM (activeFormAt Q e he.le) params i).2 =
            activeFormAt Q e he.le s(i, i)
        then s.data dZero else BitVec.ofNat w 0) ∧
      y.data dSh1 = s.data dX ∧ y.data dTmp = s.data dCell ∧
      runningPcVisitsAt solverInstrAt 896 steps s = 1 := by
  obtain ⟨prod, hprod, hprodPc, hprodValue, hprodI, hprodRowEnd,
      hprodSavedLeft, hprodSavedRight, hprodVisit⟩ :=
    ramCheckDiagonalProductEntry hrun hpc hbd
  have hprodIdx : prod.ctrl rI = i.val := by rw [hprodI, hLo]
  have hprodCol : prod.ctrl rRowEnd = i.val := by rw [hprodRowEnd, hCursor]
  have hprodN : prod.ctrl rN = n := by
    rw [hprod.ctrlFrame rN (by decide)]
    exact hN
  have hprodOne : prod.ctrl rOne = 1 := by
    rw [hprod.ctrlFrame rOne (by decide)]
    exact hOne
  have hprodE : prod.ctrl rE = e := by
    rw [hprod.ctrlFrame rE (by decide)]
    exact hE
  obtain ⟨loadSteps, target, hloadSteps, hload, hloadPc, htarget, haddr,
      hloadVisit⟩ :=
    ramCheckDiagonalTargetSegment hn hw he Q hprod.endpointRunning hprodPc
      hprodIdx hprodCol hprodN hprodOne hprodE
      (hprod.inputPreserved.trans hinput) hprod.endpointBounded
  have htargetX : target.data dX = prod.data dX := by
    exact hload.dataFrame dX (by decide)
  have htargetSavedLeft : target.data dSh1 = prod.data dSh1 := by
    exact hload.dataFrame dSh1 (by decide)
  have htargetSavedRight : target.data dTmp = prod.data dTmp := by
    exact hload.dataFrame dTmp (by decide)
  have htargetE : target.ctrl rE = e := by
    rw [hload.ctrlFrame rE (by decide)]
    exact hprodE
  have htargetOne : target.ctrl rOne = 1 := by
    rw [hload.ctrlFrame rOne (by decide)]
    exact hprodOne
  have htargetCursor : target.ctrl rCursor = i.val := by
    rw [hload.ctrlFrame rCursor (by decide)]
    rw [hprod.ctrlFrame rCursor (by decide)]
    exact hCursor
  have hinc : target.ctrl rCursor + 1 < ctrlBound n w := by
    rw [htargetCursor]
    exact lt_of_le_of_lt (by omega : i.val + 1 ≤ n) (n_lt_ctrlBound n w)
  have hsem :
      ((target.data dX <<< target.ctrl rE) >>> target.ctrl rE =
        target.data dCell) ↔
      (evalLM (activeFormAt Q e he.le) params i).1 *
        (evalLM (activeFormAt Q e he.le) params i).2 =
          activeFormAt Q e he.le s(i, i) := by
    rw [htargetE, htargetX, hprodValue]
    exact shiftedProduct_eq_iff he (s.data dX) (s.data dCell)
      (target.data dCell) _ _ _ hleft hright htarget
  have hcompare := ramCheckCompareSuffix hload.endpointRunning hloadPc
    (by omega : target.ctrl rE < w) htargetOne hinc hload.endpointBounded
  dsimp only at hcompare
  by_cases hgood :
      (evalLM (activeFormAt Q e he.le) params i).1 *
        (evalLM (activeFormAt Q e he.le) params i).2 =
          activeFormAt Q e he.le s(i, i)
  · have heq :
        (target.data dX <<< target.ctrl rE) >>> target.ctrl rE =
          target.data dCell := hsem.mpr hgood
    rcases hcompare with ⟨_, out, hout, houtPc, houtCursor, houtFlag, hvisit⟩ |
      ⟨hncheck, _, _, _, _, _, _⟩
    · let hbase := ramSegmentContract_trans hprod hload
      have hfinal := ramSegmentContract_trans hbase hout
      have hflag : target.data dZero = s.data dZero := by
        rw [hload.dataFrame dZero (by decide)]
        exact hprod.dataFrame dZero (by decide)
      have hresult : out.data dZero = s.data dZero := by rw [houtFlag, hflag]
      have hcontract : RamSegmentContract s out (5 + loadSteps + 6)
          [triAddr n i.val i.val] ramCheckCellDataClobbers
          ramCheckCellCtrlClobbers := by
        simpa [ramCheckCellDataClobbers, ramCheckCellCtrlClobbers,
          ramCheckTargetCtrlClobbers, ramCheckCompareDataClobbers,
          ramCheckCompareCtrlClobbers] using hfinal
      have hsaveLeft : out.data dSh1 = s.data dX := by
        rw [hout.dataFrame dSh1 (by decide), htargetSavedLeft]
        exact hprodSavedLeft
      have hsaveRight : out.data dTmp = s.data dCell := by
        rw [hout.dataFrame dTmp (by decide), htargetSavedRight]
        exact hprodSavedRight
      have hvisits : runningPcVisitsAt solverInstrAt 896
          (5 + loadSteps + 6) s = 1 := by
        rw [show 5 + loadSteps + 6 = 5 + (loadSteps + 6) by omega,
          runningPcVisitsAt_add, hprod.execution, hprodVisit,
          runningPcVisitsAt_add, hload.execution, hloadVisit, hvisit]
      refine ⟨5 + loadSteps + 6, out, ?_, hcontract, houtPc, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [houtCursor, htargetCursor]
      · simpa [hgood] using hresult
      · exact hsaveLeft
      · exact ⟨hsaveRight, hvisits⟩
    · exact False.elim (hncheck heq)
  · have hneq :
        (target.data dX <<< target.ctrl rE) >>> target.ctrl rE ≠
          target.data dCell := fun heq => hgood (hsem.mp heq)
    rcases hcompare with ⟨hcheck, _, _, _, _, _, _⟩ |
      ⟨_, out, hout, houtPc, houtCursor, houtFlag, hvisit⟩
    · exact False.elim (hgood (hsem.mp hcheck))
    · let hbase := ramSegmentContract_trans hprod hload
      have hfinal := ramSegmentContract_trans hbase hout
      have hcontract : RamSegmentContract s out (5 + loadSteps + 7)
          [triAddr n i.val i.val] ramCheckCellDataClobbers
          ramCheckCellCtrlClobbers := by
        simpa [ramCheckCellDataClobbers, ramCheckCellCtrlClobbers,
          ramCheckTargetCtrlClobbers, ramCheckCompareDataClobbers,
          ramCheckCompareCtrlClobbers] using hfinal
      have hsaveLeft : out.data dSh1 = s.data dX := by
        rw [hout.dataFrame dSh1 (by decide), htargetSavedLeft]
        exact hprodSavedLeft
      have hsaveRight : out.data dTmp = s.data dCell := by
        rw [hout.dataFrame dTmp (by decide), htargetSavedRight]
        exact hprodSavedRight
      have hvisits : runningPcVisitsAt solverInstrAt 896
          (5 + loadSteps + 7) s = 1 := by
        rw [show 5 + loadSteps + 7 = 5 + (loadSteps + 7) by omega,
          runningPcVisitsAt_add, hprod.execution, hprodVisit,
          runningPcVisitsAt_add, hload.execution, hloadVisit, hvisit]
      refine ⟨5 + loadSteps + 7, out, ?_, hcontract, houtPc, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [houtCursor, htargetCursor]
      · simpa [hgood] using houtFlag
      · exact hsaveLeft
      · exact ⟨hsaveRight, hvisits⟩

end Dyadic.RankOne
