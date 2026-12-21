module

public import Dyadic.RankOne.RamCheckLoop
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

def ramCheckFlagEncoding (w : ℕ) (b : Bool) : BitVec w :=
  BitVec.ofNat w (if b then 1 else 0)

def ramCheckCellMatches {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e < w) (params : CandidateBranch n (w - e))
    (i j : Fin n) : Bool :=
  if i = j then
    decide ((evalLM (activeFormAt Q e he.le) params i).1 *
      (evalLM (activeFormAt Q e he.le) params i).2 =
      activeFormAt Q e he.le s(i, i))
  else
    decide ((evalLM (activeFormAt Q e he.le) params i).1 *
        (evalLM (activeFormAt Q e he.le) params j).2 +
        (evalLM (activeFormAt Q e he.le) params j).1 *
        (evalLM (activeFormAt Q e he.le) params i).2 =
        activeFormAt Q e he.le s(i, j))

/-- The row's remaining logical conjunction, expressed by the reference
ordered row loop. -/
def ramCheckRowSuffix {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e < w) (params : CandidateBranch n (w - e)) (i : Fin n)
    (remaining j : ℕ) (h : j + remaining = n) : Bool :=
  triangleRowLoop (fun b i' j' => b && ramCheckCellMatches Q he params i' j')
    i remaining j h true

/-- Exact load word for the evaluator calls and target comparisons in a row
suffix. The recursive argument is the remaining column count, so this is a
bounded-control specification and not an operational list in the machine. -/
def ramCheckRowSuffixLoads {n w e : ℕ} (params : CandidateBranch n (w - e))
    (i : Fin n) : (remaining j : ℕ) → j + remaining = n → List ℕ
  | 0, _, _ => []
  | remaining + 1, j, h =>
      evalLoadsOf params ⟨j, by omega⟩ ++ [triAddr n i.val j] ++
        ramCheckRowSuffixLoads params i remaining (j + 1) (by omega)
termination_by remaining j _ => remaining

def ramCheckRowLoads {n w e : ℕ} (params : CandidateBranch n (w - e))
    (i : Fin n) : List ℕ :=
  evalLoadsOf params i ++ [triAddr n i.val i.val] ++
    ramCheckRowSuffixLoads params i (n - (i.val + 1)) (i.val + 1) (by omega)

def ramCheckInnerDataClobbers : Finset (Fin 8) :=
  ramCheckCrossCallDataClobbers
def ramCheckInnerCtrlClobbers : Finset (Fin 16) :=
  {rCond} ∪ ramCheckCrossCallCtrlClobbers

def ramCheckRowDataClobbers : Finset (Fin 8) :=
  ramCheckDiagonalCallDataClobbers ∪ ramCheckInnerDataClobbers
def ramCheckRowCtrlClobbers : Finset (Fin 16) :=
  ramCheckRowStartCtrlClobbers ∪ ramCheckDiagonalCallCtrlClobbers ∪
    ramCheckInnerCtrlClobbers

private theorem triangleRowLoop_and {n : ℕ} (p : Fin n → Fin n → Bool)
    (i : Fin n) :
    ∀ (remaining j : ℕ) (h : j + remaining = n) (acc : Bool),
      triangleRowLoop (fun b i' j' => b && p i' j') i remaining j h acc =
        (acc && triangleRowLoop (fun b i' j' => b && p i' j')
          i remaining j h true) := by
  intro remaining
  induction remaining with
  | zero => intro j h acc; simp [triangleRowLoop]
  | succ remaining ih =>
      intro j h acc
      simp only [triangleRowLoop]
      have hleft := ih (j + 1) (by omega) (acc && p i ⟨j, by omega⟩)
      have hright := ih (j + 1) (by omega) (true && p i ⟨j, by omega⟩)
      rw [hleft, hright]
      simp [Bool.and_assoc]

theorem ramCheckRowSuffix_succ {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e < w)
    (params : CandidateBranch n (w - e)) (i : Fin n)
    (remaining j : ℕ) (h : j + (remaining + 1) = n) :
    ramCheckRowSuffix Q he params i (remaining + 1) j h =
      (ramCheckCellMatches Q he params i ⟨j, by omega⟩ &&
        ramCheckRowSuffix Q he params i remaining (j + 1) (by omega)) := by
  unfold ramCheckRowSuffix
  rw [triangleRowLoop]
  simpa [Bool.and_assoc] using
    (triangleRowLoop_and (fun i' j' => ramCheckCellMatches Q he params i' j')
      i remaining (j + 1) (by omega)
      (ramCheckCellMatches Q he params i ⟨j, by omega⟩))

theorem ramCheckFlagEncoding_update (w : ℕ) (flagBefore : Bool) (p : Prop)
    [Decidable p] :
    (if p then ramCheckFlagEncoding w flagBefore else BitVec.ofNat w 0) =
      ramCheckFlagEncoding w (flagBefore && decide p) := by
  cases flagBefore <;> by_cases hp : p <;>
    simp [ramCheckFlagEncoding, hp]

/-- Execute the remaining columns of one checker row in their strict order.
The diagonal is handled by the caller; this suffix consists only of cached
cross cells. Each cell's evaluator, target load and comparison is one opaque
contract, so the induction never expands the long evaluator execution. -/
theorem ramCheckInnerSuffix {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w)
    (params : CandidateBranch n (w - e)) (i : Fin n) :
    ∀ (remaining j : ℕ) (hjn : j + remaining = n), i.val < j →
      ∀ (s : RamState n w) (flagBefore : Bool),
        s.st = RamStatus.running → s.pc = 795 →
        s.ctrl rLo = i.val → s.ctrl rCursor = j →
        s.data dZero = ramCheckFlagEncoding w flagBefore →
        truncBV w (w - e) (s.data dSh1) =
          enc w (evalLM (activeFormAt Q e he.le) params i).1 →
        truncBV w (w - e) (s.data dTmp) =
          enc w (evalLM (activeFormAt Q e he.le) params i).2 →
        RamCheckPersistent he Q params s → CtrlBounded s →
        ∃ (steps : ℕ) (out : RamState n w),
          steps ≤ 321 * remaining ∧
          RamSegmentContract s out steps
            (ramCheckRowSuffixLoads params i remaining j hjn)
            ramCheckInnerDataClobbers ramCheckInnerCtrlClobbers ∧
          out.pc = 795 ∧ out.ctrl rLo = i.val ∧
          out.ctrl rCursor = n ∧
          out.data dZero = ramCheckFlagEncoding w
            (flagBefore && ramCheckRowSuffix Q he params i remaining j hjn) := by
  intro remaining
  induction remaining with
  | zero =>
      intro j hjn hjrow s flagBefore hrun hpc hlo hcursor hflag
        hcacheL hcacheR ctx hbd
      have hjn' : j = n := by omega
      have hcursorN : s.ctrl rCursor = n := by rw [hcursor, hjn']
      have hcontract := ramSegmentContract_refl s hrun hbd
        (by rw [hpc]; omega)
      have hweak : RamSegmentContract s s 0 []
          ramCheckInnerDataClobbers ramCheckInnerCtrlClobbers := by
        apply ramSegmentContract_weaken hcontract
        · exact Finset.empty_subset _
        · exact Finset.empty_subset _
      refine ⟨0, s, by simp, ?_, hpc, hlo, ?_, ?_⟩
      · simpa [ramCheckRowSuffixLoads] using hweak
      · exact hcursorN
      · simpa [ramCheckFlagEncoding, ramCheckRowSuffix, triangleRowLoop] using hflag
  | succ remaining ih =>
      intro j hjn hjrow s flagBefore hrun hpc hlo hcursor hflag
        hcacheL hcacheR ctx hbd
      have hjlt : j < n := by omega
      let col : Fin n := ⟨j, hjlt⟩
      obtain ⟨entered, henter, henterPc, henterCursor, henterLo⟩ :=
        ramCheckEnterColumn hrun hpc (by rw [hcursor, ctx.dimension]; exact hjlt) hbd
      have hctxEntered : RamCheckPersistent he Q params entered :=
        ctx.throughSegment henter (by simp) (by simp; decide)
      have hcacheLEntered : truncBV w (w - e) (entered.data dSh1) =
          enc w (evalLM (activeFormAt Q e he.le) params i).1 := by
        rw [henter.dataFrame dSh1 (by simp)]
        exact hcacheL
      have hcacheREntered : truncBV w (w - e) (entered.data dTmp) =
          enc w (evalLM (activeFormAt Q e he.le) params i).2 := by
        rw [henter.dataFrame dTmp (by simp)]
        exact hcacheR
      obtain ⟨cellSteps, cellOut, hcellSteps, hcell, hcellPc,
        hcellCursor, hcellFlag⟩ :=
        ramCheckCrossEvalCell hn hw he Q params i col entered
          (by omega) henter.endpointRunning henterPc
          hctxEntered.tag hctxEntered.pivot hctxEntered.branchIndex
          hctxEntered.dimension hctxEntered.one hctxEntered.content
          (by rw [henterLo, hlo]) (by rw [henterCursor, hcursor])
          hctxEntered.accumulator hctxEntered.scalar hcacheLEntered
          hcacheREntered hctxEntered.squareFacts hctxEntered.input
          henter.endpointBounded
      have hctxCell : RamCheckPersistent he Q params cellOut := by
        exact hctxEntered.throughSegment hcell
          (by decide)
          (by decide)
      rcases hcellFlag with ⟨hcellFlagEq, _, _⟩
      have hcolNe : i ≠ col := by
        intro heq
        have hval := congrArg Fin.val heq
        simp [col] at hval
        omega
      have hcellFlag' : cellOut.data dZero =
          ramCheckFlagEncoding w
            (flagBefore && ramCheckCellMatches Q he params i col) := by
        rw [hcellFlagEq, henter.dataFrame dZero (by simp), hflag]
        simpa [ramCheckCellMatches, col, hcolNe] using
          (ramCheckFlagEncoding_update w flagBefore
            ((evalLM (activeFormAt Q e he.le) params i).1 *
                (evalLM (activeFormAt Q e he.le) params col).2 +
              (evalLM (activeFormAt Q e he.le) params col).1 *
                (evalLM (activeFormAt Q e he.le) params i).2 =
                activeFormAt Q e he.le s(i, col)))
      have hcellLo := (hcell.ctrlFrame rLo (by decide)).trans (henterLo.trans hlo)
      have hrow' : i.val < j + 1 := by omega
      obtain ⟨tailSteps, out, htailSteps, htail, houtPc, houtLo,
        houtCursor, houtFlag⟩ :=
        ih (j + 1) (by omega) hrow' cellOut
          (flagBefore && ramCheckCellMatches Q he params i col)
          hcell.endpointRunning hcellPc hcellLo (by simpa [col] using hcellCursor)
          hcellFlag'
          (by rw [hcell.dataFrame dSh1 (by decide)]; exact hcacheLEntered)
          (by rw [hcell.dataFrame dTmp (by decide)]; exact hcacheREntered)
          hctxCell hcell.endpointBounded
      let prefixSeg := ramSegmentContract_trans henter hcell
      have hfull := ramSegmentContract_trans prefixSeg htail
      have hsteps : 2 + cellSteps + tailSteps ≤ 321 * (remaining + 1) := by
        omega
      have hloads : RamSegmentContract s out
          (2 + cellSteps + tailSteps)
          (ramCheckRowSuffixLoads params i (remaining + 1) j hjn)
          ramCheckInnerDataClobbers ramCheckInnerCtrlClobbers := by
        simpa [ramCheckRowSuffixLoads, hjn, col, List.append_assoc,
          ramCheckInnerDataClobbers, ramCheckInnerCtrlClobbers,
          Finset.union_assoc, Finset.empty_union, Finset.union_self] using hfull
      have houtFlag' : out.data dZero = ramCheckFlagEncoding w
          (flagBefore && ramCheckRowSuffix Q he params i (remaining + 1) j hjn) := by
        rw [houtFlag]
        rw [ramCheckRowSuffix_succ Q he params i remaining j hjn]
        simp [Bool.and_assoc, col]
      exact ⟨2 + cellSteps + tailSteps, out, hsteps, hloads,
        houtPc, houtLo, houtCursor, houtFlag'⟩

/-- Full single-row segment. It performs the cached diagonal once, then the
cross suffix. The reference flag is the ordered Boolean row fold, and the
trace includes the evaluator's own input loads followed by each target read. -/
theorem ramCheckRow {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w)
    (params : CandidateBranch n (w - e)) (i : Fin n)
    (s : RamState n w) (flagBefore : Bool)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 791)
    (hlo : s.ctrl rLo = i.val)
    (hflag : s.data dZero = ramCheckFlagEncoding w flagBefore)
    (ctx : RamCheckPersistent he Q params s) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (out : RamState n w),
      steps ≤ 324 + 321 * (n - (i.val + 1)) ∧
      RamSegmentContract s out steps (ramCheckRowLoads params i)
        ramCheckRowDataClobbers ramCheckRowCtrlClobbers ∧
      out.pc = 795 ∧ out.ctrl rLo = i.val ∧ out.ctrl rCursor = n ∧
      out.data dZero = ramCheckFlagEncoding w
        (flagBefore && ramCheckCellMatches Q he params i i &&
          ramCheckRowSuffix Q he params i (n - (i.val + 1)) (i.val + 1) (by omega)) := by
  obtain ⟨atDiagonal, hrowStart, hrowPc, hrowCursor, hrowLo⟩ :=
    ramCheckRowStart hrun hpc (by rw [hlo, ctx.dimension]; exact i.isLt) hbd
  have hctxStart : RamCheckPersistent he Q params atDiagonal := by
    exact ctx.throughSegment hrowStart (by simp)
      (by decide)
  obtain ⟨diagSteps, afterDiag, hdiagSteps, hdiag, hdiagPc,
    hdiagCursor, hdiagFlag, hcacheL, hcacheR⟩ :=
    ramCheckDiagonalEvalCell hn hw he Q params i atDiagonal
      hrowStart.endpointRunning hrowPc
      hctxStart.tag hctxStart.pivot hctxStart.branchIndex
      hctxStart.dimension hctxStart.one hctxStart.content
      (by rw [hrowLo, hlo]) (by rw [hrowCursor, hlo])
      hctxStart.accumulator hctxStart.scalar
      hctxStart.squareFacts hctxStart.input hrowStart.endpointBounded
  have hctxDiag : RamCheckPersistent he Q params afterDiag := by
    exact hctxStart.throughSegment hdiag
      (by decide)
      (by decide)
  have hprefixDiag : afterDiag.data dZero =
      ramCheckFlagEncoding w (flagBefore && ramCheckCellMatches Q he params i i) := by
    rw [hdiagFlag, hrowStart.dataFrame dZero (by simp), hflag]
    simpa [ramCheckCellMatches] using
      (ramCheckFlagEncoding_update w flagBefore
        ((evalLM (activeFormAt Q e he.le) params i).1 *
          (evalLM (activeFormAt Q e he.le) params i).2 =
            activeFormAt Q e he.le s(i, i)))
  have hrowDiag : afterDiag.ctrl rLo = i.val := by
    calc
      afterDiag.ctrl rLo = atDiagonal.ctrl rLo := hdiag.ctrlFrame rLo (by decide)
      _ = s.ctrl rLo := hrowLo
      _ = i.val := hlo
  obtain ⟨tailSteps, out, htailSteps, htail, houtPc, houtLo,
    houtCursor, houtFlag⟩ :=
    ramCheckInnerSuffix hn hw he Q params i (n - (i.val + 1))
      (i.val + 1) (by omega) (by omega) afterDiag
      (flagBefore && ramCheckCellMatches Q he params i i)
      hdiag.endpointRunning hdiagPc hrowDiag hdiagCursor hprefixDiag
      hcacheL hcacheR hctxDiag hdiag.endpointBounded
  let first := ramSegmentContract_trans hrowStart hdiag
  have hfull := ramSegmentContract_trans first htail
  have hsteps : 5 + diagSteps + tailSteps ≤
      324 + 321 * (n - (i.val + 1)) := by omega
  have hcontract : RamSegmentContract s out (5 + diagSteps + tailSteps)
      (ramCheckRowLoads params i) ramCheckRowDataClobbers
      ramCheckRowCtrlClobbers := by
    have hloadsEq :
        (evalLoadsOf params i ++ [triAddr n i.val i.val]) ++
          ramCheckRowSuffixLoads params i (n - (i.val + 1)) (i.val + 1) (by omega) =
        ramCheckRowLoads params i := by
      simp [ramCheckRowLoads, List.append_assoc]
    simpa [ramCheckDiagonalCallDataClobbers, ramCheckInnerDataClobbers,
      ramCheckRowDataClobbers, ramCheckRowCtrlClobbers,
      ramCheckDiagonalCallCtrlClobbers, ramCheckInnerCtrlClobbers,
      ramCheckRowStartCtrlClobbers, List.append_assoc, Finset.union_assoc,
      Finset.union_self, Finset.empty_union, hloadsEq] using hfull
  exact ⟨5 + diagSteps + tailSteps, out, hsteps, hcontract,
    houtPc, houtLo, houtCursor, houtFlag⟩

def ramCheckRowFold {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e < w) (params : CandidateBranch n (w - e))
    (i : Fin n) (initial : Bool) : Bool :=
  triangleRow (fun b i' j' => b && ramCheckCellMatches Q he params i' j')
    i initial

theorem ramCheckRowFold_split {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e < w)
    (params : CandidateBranch n (w - e)) (i : Fin n) (initial : Bool) :
    ramCheckRowFold Q he params i initial =
      ((initial && ramCheckCellMatches Q he params i i) &&
        ramCheckRowSuffix Q he params i (n - (i.val + 1))
          (i.val + 1) (by omega)) := by
  let tail := n - (i.val + 1)
  have hsum : i.val + (tail + 1) = n := by dsimp [tail]; omega
  have hlen : n - i.val = tail + 1 := by dsimp [tail]; omega
  have hfactor := triangleRowLoop_and
    (fun i' j' => ramCheckCellMatches Q he params i' j')
    i (tail + 1) i.val hsum initial
  have hrowLoop : ramCheckRowFold Q he params i initial =
      (initial && ramCheckRowSuffix Q he params i (tail + 1) i.val hsum) := by
    simpa [ramCheckRowFold, triangleRow, ramCheckRowSuffix, hlen] using hfactor
  rw [hrowLoop]
  rw [ramCheckRowSuffix_succ Q he params i tail i.val hsum]
  simp [tail, Bool.and_assoc]

/-- The row's machine flag is exactly the reference ordered row fold. -/
theorem ramCheckRow_fold {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w)
    (params : CandidateBranch n (w - e)) (i : Fin n)
    (s : RamState n w) (initial : Bool)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 791)
    (hlo : s.ctrl rLo = i.val)
    (hflag : s.data dZero = ramCheckFlagEncoding w initial)
    (ctx : RamCheckPersistent he Q params s) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (out : RamState n w),
      steps ≤ 324 + 321 * (n - (i.val + 1)) ∧
      RamSegmentContract s out steps (ramCheckRowLoads params i)
        ramCheckRowDataClobbers ramCheckRowCtrlClobbers ∧
      out.pc = 795 ∧ out.ctrl rLo = i.val ∧ out.ctrl rCursor = n ∧
      out.data dZero = ramCheckFlagEncoding w
        (ramCheckRowFold Q he params i initial) := by
  obtain ⟨steps, out, hsteps, hcontract, hpcOut, hloOut,
      hcursorOut, hflagOut⟩ :=
    ramCheckRow hn hw he Q params i s initial hrun hpc hlo hflag ctx hbd
  refine ⟨steps, out, hsteps, hcontract, hpcOut, hloOut, hcursorOut, ?_⟩
  rw [ramCheckRowFold_split]
  exact hflagOut

def ramCheckRowsLoads {n w e : ℕ} (params : CandidateBranch n (w - e)) :
    (remaining i : ℕ) → i + remaining = n → List ℕ
  | 0, _, _ => []
  | remaining + 1, i, h =>
      ramCheckRowLoads params ⟨i, by omega⟩ ++
        ramCheckRowsLoads params remaining (i + 1) (by omega)
termination_by remaining i _ => remaining

def ramCheckOuterStepsBound (rows : ℕ) : ℕ :=
  3 + 328 * rows + 321 * triangular rows

def ramCheckOuterDataClobbers : Finset (Fin 8) :=
  ramCheckRowDataClobbers
def ramCheckOuterCtrlClobbers : Finset (Fin 16) :=
  ramCheckRowCtrlClobbers ∪ {rCond, rLo}

/-- The terminal outer guard sends a completed checker from PC 791 to its
triangular verifier return point at PC 901. -/
theorem ramCheckExitRows {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 791)
    (hrow : s.ctrl rLo = s.ctrl rN) (hbd : CtrlBounded s) :
    ∃ out, RamSegmentContract s out 3 [] ∅ {rCond} ∧ out.pc = 901 := by
  refine ⟨_, EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_, ?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, solverInstrAt_791, solverInstrAt_792, solverInstrAt_793, hrow, lt_self_iff_false]
  intro i hi
  simp [Finset.mem_singleton] at hi
  simp_all

/-- Compose all rows of the strict triangular verifier. The outer induction
uses the one-row theorem and then the actual four-instruction row transition;
the terminal guard is part of the same trace. -/
theorem ramCheckOuterRows {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w)
    (params : CandidateBranch n (w - e)) :
    ∀ (remaining i : ℕ) (h : i + remaining = n)
      (s : RamState n w) (initial : Bool),
      s.st = RamStatus.running → s.pc = 791 → s.ctrl rLo = i →
      s.data dZero = ramCheckFlagEncoding w initial →
      RamCheckPersistent he Q params s → CtrlBounded s →
      ∃ (steps : ℕ) (out : RamState n w),
        steps ≤ ramCheckOuterStepsBound remaining ∧
        RamSegmentContract s out steps (ramCheckRowsLoads params remaining i h)
          ramCheckOuterDataClobbers ramCheckOuterCtrlClobbers ∧
        out.pc = 901 ∧ out.ctrl rLo = n ∧
        out.data dZero = ramCheckFlagEncoding w
          (triangleRowsLoop
            (fun b i' j' => b && ramCheckCellMatches Q he params i' j')
            remaining i h initial) := by
  intro remaining
  induction remaining with
  | zero =>
      intro i h s initial hrun hpc hlo hflag ctx hbd
      have hi : i = n := by omega
      have hrowN : s.ctrl rLo = n := by rw [hlo, hi]
      obtain ⟨out, hexit, houtPc⟩ :=
        ramCheckExitRows hrun hpc (by rw [hrowN, ctx.dimension]) hbd
      have hweak : RamSegmentContract s out 3 []
          ramCheckOuterDataClobbers ramCheckOuterCtrlClobbers := by
        apply ramSegmentContract_weaken hexit
        · simp [ramCheckOuterDataClobbers]
        · simp [ramCheckOuterCtrlClobbers, ramCheckRowCtrlClobbers,
            ramCheckRowStartCtrlClobbers, ramCheckDiagonalCallCtrlClobbers,
            ramCheckInnerCtrlClobbers, ramCheckEvalCtrlClobbers,
            ramCheckCellCtrlClobbers, ramCheckTargetCtrlClobbers,
            ramCheckCompareCtrlClobbers, ramCheckCrossCallCtrlClobbers,
            ramCheckCrossCellCtrlClobbers, ramCheckCrossTargetCtrlClobbers,
            rCond, rLo, rCursor, rI, rRowEnd, rHi, rTmp, rTmp2, rMid, rAddr]
      have hrowOut : out.ctrl rLo = n := by
        calc
          out.ctrl rLo = s.ctrl rLo := hexit.ctrlFrame rLo (by decide)
          _ = n := hrowN
      have hflagOut : out.data dZero = ramCheckFlagEncoding w
          (triangleRowsLoop
            (fun b i' j' => b && ramCheckCellMatches Q he params i' j')
            0 i h initial) := by
        have hdata : out.data dZero = s.data dZero := hexit.dataFrame dZero (by simp)
        rw [hdata, hflag]
        simp [triangleRowsLoop]
      refine ⟨3, out, ?_, ?_, houtPc, hrowOut, hflagOut⟩
      · simp [ramCheckOuterStepsBound]
      · simpa [ramCheckRowsLoads] using hweak
  | succ remaining ih =>
      intro i h s initial hrun hpc hlo hflag ctx hbd
      have hilt : i < n := by omega
      let row : Fin n := ⟨i, hilt⟩
      obtain ⟨rowSteps, afterRow, hrowSteps, hrow, hrowPc,
        hrowLo, hrowCursor, hrowFlag⟩ :=
        ramCheckRow_fold hn hw he Q params row s initial hrun hpc
          (by simpa [row] using hlo) hflag ctx hbd
      have hctxRow : RamCheckPersistent he Q params afterRow := by
        exact ctx.throughSegment hrow
          (by decide)
          (by decide)
      have hrowN := hctxRow.dimension
      have hadvanceBound : i + 1 < ctrlBound n w := by
        exact lt_of_le_of_lt (by omega) (n_lt_ctrlBound n w)
      have hadvanceBound' : afterRow.ctrl rLo + 1 < ctrlBound n w := by
        rw [hrowLo]
        simpa [row] using hadvanceBound
      obtain ⟨afterAdvance, hadvance, hadvancePc,
        hadvanceLo, _hadvanceCursor⟩ :=
        ramCheckAdvanceRow hrow.endpointRunning hrowPc
          (by rw [hrowCursor, hrowN]) hctxRow.one
          hadvanceBound' hrow.endpointBounded
      have hctxAdvance : RamCheckPersistent he Q params afterAdvance := by
        exact hctxRow.throughSegment hadvance (by simp)
          (by simp [rCond, rLo, rDiff, rW, rM, rN, rOne, rE])
      have hadvanceLo : afterAdvance.ctrl rLo = i + 1 := by
        calc
          afterAdvance.ctrl rLo = afterRow.ctrl rLo + 1 := hadvanceLo
          _ = i + 1 := by rw [hrowLo]
      have hadvanceFlag : afterAdvance.data dZero =
          ramCheckFlagEncoding w (ramCheckRowFold Q he params row initial) := by
        rw [hadvance.dataFrame dZero (by simp), hrowFlag]
      obtain ⟨tailSteps, out, htailSteps, htail, houtPc,
        houtLo, houtFlag⟩ :=
        ih (i + 1) (by omega) afterAdvance
          (ramCheckRowFold Q he params row initial)
          hadvance.endpointRunning hadvancePc hadvanceLo
          hadvanceFlag
          hctxAdvance hadvance.endpointBounded
      let first := ramSegmentContract_trans hrow hadvance
      have hfull := ramSegmentContract_trans first htail
      have hsteps : rowSteps + 4 + tailSteps ≤
          ramCheckOuterStepsBound (remaining + 1) := by
        have hrowBound : rowSteps ≤ 324 + 321 * remaining := by
          have hrem : n - (i + 1) = remaining := by omega
          rw [hrem] at hrowSteps
          exact hrowSteps
        unfold ramCheckOuterStepsBound at *
        rw [triangular]
        omega
      have hrowsLoadEq : ramCheckRowLoads params row ++
          ramCheckRowsLoads params remaining (i + 1) (by omega) =
          ramCheckRowsLoads params (remaining + 1) i h := by
        simp [ramCheckRowsLoads, row]
      have hcontract : RamSegmentContract s out
          (rowSteps + 4 + tailSteps)
          (ramCheckRowsLoads params (remaining + 1) i h)
          ramCheckOuterDataClobbers ramCheckOuterCtrlClobbers := by
        simpa [ramCheckRowsLoads, ramCheckOuterDataClobbers,
          ramCheckOuterCtrlClobbers, ramCheckRowDataClobbers,
          ramCheckRowCtrlClobbers, Finset.union_assoc, Finset.union_self,
          Finset.empty_union, hrowsLoadEq, List.append_assoc] using hfull
      have houtFlag' : out.data dZero = ramCheckFlagEncoding w
          (triangleRowsLoop
            (fun b i' j' => b && ramCheckCellMatches Q he params i' j')
            (remaining + 1) i h initial) := by
        rw [houtFlag]
        simp [triangleRowsLoop, ramCheckRowFold, row]
      exact ⟨rowSteps + 4 + tailSteps, out, hsteps, hcontract,
        houtPc, houtLo, houtFlag'⟩

theorem ramCheckCellMatches_candidateDenote {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e < w)
    (params : CandidateBranch n (w - e)) (i j : Fin n) :
    ramCheckCellMatches Q he params i j =
      decide (formalProduct (evalLMLeft Q he.le params)
        (evalLMRight Q he.le params) s(i, j) = activeFormAt Q e he.le s(i, j)) := by
  by_cases hij : i = j
  · subst j
    simp [ramCheckCellMatches, formalProduct_apply,
      evalLMLeft, evalLMRight]
  · simp [ramCheckCellMatches, hij, formalProduct_apply,
      evalLMLeft, evalLMRight]

theorem candidateCheckDenote_eq_ramCheckUpdate {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e < w)
    (params : CandidateBranch n (w - e)) (before : Bool)
    (i j : Fin n) :
    candidateCheckDenote Q he.le params before i j =
      (before && ramCheckCellMatches Q he params i j) := by
  simp [candidateCheckDenote, ramCheckCellMatches_candidateDenote]

private theorem triangleRowLoop_congr {n : ℕ} {α : Type}
    (f g : α → Fin n → Fin n → α)
    (hfg : ∀ a i j, f a i j = g a i j) (i : Fin n) :
    ∀ (remaining j : ℕ) (h : j + remaining = n) (a : α),
      triangleRowLoop f i remaining j h a =
        triangleRowLoop g i remaining j h a := by
  intro remaining
  induction remaining with
  | zero => intro j h a; simp [triangleRowLoop]
  | succ remaining ih =>
      intro j h a
      simp only [triangleRowLoop]
      rw [hfg a i ⟨j, by omega⟩]
      exact ih (j + 1) (by omega) (g a i ⟨j, by omega⟩)

private theorem triangleRowsLoop_congr {n : ℕ} {α : Type}
    (f g : α → Fin n → Fin n → α)
    (hfg : ∀ a i j, f a i j = g a i j) :
    ∀ (remaining i : ℕ) (h : i + remaining = n) (a : α),
      triangleRowsLoop f remaining i h a =
        triangleRowsLoop g remaining i h a := by
  intro remaining
  induction remaining with
  | zero => intro i h a; simp [triangleRowsLoop]
  | succ remaining ih =>
      intro i h a
      simp only [triangleRowsLoop]
      have hrow : triangleRow f ⟨i, by omega⟩ a =
          triangleRow g ⟨i, by omega⟩ a := by
        simp only [triangleRow]
        exact triangleRowLoop_congr f g hfg ⟨i, by omega⟩
          (n - i) i (by omega) a
      rw [hrow]
      exact ih (i + 1) (by omega) (triangleRow g ⟨i, by omega⟩ a)

theorem ramCheckFold_eq_candidateCheck {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e < w)
    (params : CandidateBranch n (w - e)) :
    triangleRowsLoop
        (fun before i j => before && ramCheckCellMatches Q he params i j)
        n 0 (by omega) true =
      candidateCheck (activeFormAt Q e he.le)
        (evalLMLeft Q he.le params) (evalLMRight Q he.le params) := by
  have hfg : ∀ before i j,
      (before && ramCheckCellMatches Q he params i j) =
        candidateCheckDenote Q he.le params before i j := by
    intro before i j
    symm
    exact candidateCheckDenote_eq_ramCheckUpdate Q he params before i j
  have hfold := triangleRowsLoop_congr
    (fun before i j => before && ramCheckCellMatches Q he params i j)
    (candidateCheckDenote Q he.le params) hfg n 0 (by omega) true
  change triangleRowsLoop
      (fun before i j => before && ramCheckCellMatches Q he params i j)
      n 0 (by omega) true =
    triangleRowsLoop (candidateCheckDenote Q he.le params)
      n 0 (by omega) true
  exact hfold

/-- The completed machine flag is the existing candidate checker result. -/
theorem ramCheckOuterRows_candidateCheck {n w e : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w)
    (params : CandidateBranch n (w - e))
    (s : RamState n w) (hrowZero : s.ctrl rLo = 0)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 791)
    (hflag : s.data dZero = ramCheckFlagEncoding w true)
    (ctx : RamCheckPersistent he Q params s) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (out : RamState n w),
      steps ≤ ramCheckOuterStepsBound n ∧
      RamSegmentContract s out steps (ramCheckRowsLoads params n 0 (by omega))
        ramCheckOuterDataClobbers ramCheckOuterCtrlClobbers ∧
      out.pc = 901 ∧ out.ctrl rLo = n ∧
      out.data dZero = ramCheckFlagEncoding w
        (candidateCheck (activeFormAt Q e he.le)
          (evalLMLeft Q he.le params) (evalLMRight Q he.le params)) := by
  obtain ⟨steps, out, hsteps, hcontract, houtPc, houtLo, houtFlag⟩ :=
    ramCheckOuterRows hn hw he Q params n 0 (by omega) s true
      hrun hpc hrowZero hflag ctx hbd
  have hfold := ramCheckFold_eq_candidateCheck Q he params
  refine ⟨steps, out, hsteps, hcontract, houtPc, houtLo, ?_⟩
  simpa [hfold] using houtFlag

end Dyadic.RankOne
