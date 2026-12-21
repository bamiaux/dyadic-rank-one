module

public import Dyadic.RankOne.RamEval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-! ## Opaque segment contracts for candidate evaluation

The generated generic-square proof exposed a long chain of concrete state
updates to its final frame argument.  This interface hides each block behind
an arbitrary-entry/arbitrary-exit proposition.  A caller only receives the
boundary state, exact event traces, frame and safety facts.
-/

/-- Contract for one finite straight-line segment of `solverInstrAt`.
`dataClobbers` and `ctrlClobbers` contain the registers a block may change;
all other registers are explicitly framed.  Safety and event claims refer to
the same execution equation stored in the contract. -/
structure RamSegmentContract {n w : ℕ} (entry exit : RamState n w)
    (steps : ℕ) (loads : List ℕ)
    (dataClobbers : Finset (Fin 8)) (ctrlClobbers : Finset (Fin 16)) : Prop where
  execution : runStepsAt solverInstrAt steps entry = exit
  endpointRunning : exit.st = RamStatus.running
  endpointBounded : CtrlBounded exit
  endpointPcBounded : exit.pc < 2048
  inputPreserved : exit.input = entry.input
  outputPreserved : exit.output = entry.output
  exactLoads : loadAddrsAt solverInstrAt steps entry = loads
  noStores : storeAddrsAt solverInstrAt steps entry = []
  dataFrame : ∀ d, d ∉ dataClobbers → exit.data d = entry.data d
  ctrlFrame : ∀ c, c ∉ ctrlClobbers → exit.ctrl c = entry.ctrl c
  prefixRunning : ∀ q, q < steps →
    (runStepsAt solverInstrAt q entry).st = RamStatus.running
  prefixPcSafe : ∀ q, q < steps →
    (runStepsAt solverInstrAt q entry).pc < 2048 ∧
      (runStepsAt solverInstrAt q entry).pc ≠ 71
  newtonEntriesZero : newtonEntriesAt solverInstrAt steps entry = 0

/-- Recover the framed contract from a read-only trace and its endpoint. -/
theorem EvalPath.segment {n w k : ℕ} {x y : RamState n w} {l : List ℕ}
    {d : Finset (Fin 8)} {c : Finset (Fin 16)} (p : EvalPath x y k l)
    (b : CtrlBounded x) (st : y.st = .running) (pc : y.pc < 2048)
    (df : ∀ i, i ∉ d → y.data i = x.data i)
    (cf : ∀ i, i ∉ c → y.ctrl i = x.ctrl i) :
    RamSegmentContract x y k l d c :=
  ⟨p.run,st,p.bd b,pc,p.input,p.output,p.loads,p.stores,df,cf,p.running st,
    fun q h => ⟨p.lt q h,p.ne q h⟩,p.count⟩

theorem RamSegmentContract.path {n w k : ℕ} {x y : RamState n w} {l d c}
    (h : RamSegmentContract x y k l d c) : EvalPath x y k l :=
  ⟨h.execution,h.exactLoads,h.noStores,fun q hq => (h.prefixPcSafe q hq).2,
    fun q hq => (h.prefixPcSafe q hq).1⟩

/-- Sequential composition of segment contracts.  Trace lengths, loads and
Newton entries compose additively; frame sets compose by union. -/
theorem ramSegmentContract_trans {n w : ℕ}
    {entry middle exit : RamState n w}
    {steps₁ steps₂ : ℕ} {loads₁ loads₂ : List ℕ}
    {data₁ data₂ : Finset (Fin 8)} {ctrl₁ ctrl₂ : Finset (Fin 16)}
    (h₁ : RamSegmentContract entry middle steps₁ loads₁ data₁ ctrl₁)
    (h₂ : RamSegmentContract middle exit steps₂ loads₂ data₂ ctrl₂) :
    RamSegmentContract entry exit (steps₁ + steps₂) (loads₁ ++ loads₂)
      (data₁ ∪ data₂) (ctrl₁ ∪ ctrl₂) := by
  have p := h₁.path.join h₂.path
  refine ⟨p.run,h₂.endpointRunning,h₂.endpointBounded,h₂.endpointPcBounded,p.input,p.output,
    p.loads,p.stores,?_,?_,p.running h₂.endpointRunning,fun q h => ⟨p.lt q h,p.ne q h⟩,p.count⟩
  · intro d hd
    simp only [Finset.mem_union,not_or] at hd
    exact (h₂.dataFrame d hd.2).trans (h₁.dataFrame d hd.1)
  · intro c hc
    simp only [Finset.mem_union,not_or] at hc
    exact (h₂.ctrlFrame c hc.2).trans (h₁.ctrlFrame c hc.1)

/-- A segment may be advertised with a larger clobber set than its proof
needs.  This is useful when Eq and Ne branches are given one common frame. -/
theorem ramSegmentContract_weaken {n w : ℕ}
    {entry exit : RamState n w} {steps : ℕ} {loads : List ℕ}
    {dataSmall dataLarge : Finset (Fin 8)}
    {ctrlSmall ctrlLarge : Finset (Fin 16)}
    (h : RamSegmentContract entry exit steps loads dataSmall ctrlSmall)
    (hd : dataSmall ⊆ dataLarge) (hc : ctrlSmall ⊆ ctrlLarge) :
    RamSegmentContract entry exit steps loads dataLarge ctrlLarge := by
  refine ⟨h.execution, h.endpointRunning, h.endpointBounded,
    h.endpointPcBounded, h.inputPreserved, h.outputPreserved, h.exactLoads,
    h.noStores, ?_, ?_, h.prefixRunning, h.prefixPcSafe,
    h.newtonEntriesZero⟩
  · intro d hnot
    apply h.dataFrame
    intro hmem
    exact hnot (hd hmem)
  · intro c hnot
    apply h.ctrlFrame
    intro hmem
    exact hnot (hc hmem)

/-- Empty segment contract, useful for identity edges between blocks. -/
theorem ramSegmentContract_refl {n w : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hbound : CtrlBounded s)
    (hpc : s.pc < 2048) :
    RamSegmentContract s s 0 [] ∅ ∅ := by
  refine ⟨rfl, hrun, hbound, hpc, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · intro d hd
    rfl
  · intro c hc
    rfl
  · intro q hq
    omega
  · intro q hq
    omega

/-- Package one charged non-memory transition as a reusable segment.  The
caller supplies the concrete instruction result and frame facts; prefix
safety, exact empty memory traces, immutable input/output, bounded controls
and zero Newton entries follow once from the start state. -/
theorem ramSegmentContract_single_noMem {n w : ℕ}
    {s y : RamState n w} {dataClobbers : Finset (Fin 8)}
    {ctrlClobbers : Finset (Fin 16)}
    (hrun : s.st = RamStatus.running) (hpc : s.pc < 2048)
    (hnot71 : s.pc ≠ 71) (hbd : CtrlBounded s)
    (hstep : stepAt solverInstrAt s = y)
    (hyrun : y.st = RamStatus.running) (hypc : y.pc < 2048)
    (hnoLoad : ∀ d ca, solverInstrAt s.pc ≠ .loadD d ca)
    (hnoStore : ∀ ca d, solverInstrAt s.pc ≠ .storeD ca d)
    (hdataFrame : ∀ d, d ∉ dataClobbers → y.data d = s.data d)
    (hctrlFrame : ∀ c, c ∉ ctrlClobbers → y.ctrl c = s.ctrl c) :
    RamSegmentContract s y 1 [] dataClobbers ctrlClobbers := by
  have _entryRunning := hrun
  have hloads : loadAddrsAt solverInstrAt 1 s = [] := by
    apply loadAddrsAt_eq_nil
    intro q hq d ca
    have hq0 : q = 0 := by omega
    subst q
    simpa [runStepsAt_zero] using hnoLoad d ca
  have hstores : storeAddrsAt solverInstrAt 1 s = [] := by
    apply storeAddrsAt_eq_nil
    intro q hq ca d
    have hq0 : q = 0 := by omega
    subst q
    simpa [runStepsAt_zero] using hnoStore ca d
  have p : EvalPath s y 1 [] :=
    ⟨by simpa [runStepsAt] using hstep,hloads,hstores,
      fun q h => by rw [show q = 0 by omega]; exact hnot71,
      fun q h => by rw [show q = 0 by omega]; exact hpc⟩
  exact p.segment hbd hyrun hypc hdataFrame hctrlFrame

def ramEvalSquareGenB0CtrlClobbers : Finset (Fin 16) :=
  {rTmp2, rCond, rMid, rOne, rI, rRowEnd}

/-- B0 of the generic square path: from 918, establish the residual-width
branch and prepare the first pivot-diagonal probe at 1111.  This block is
independent of divisibility and candidate semantics; it has no data writes or
input accesses. -/
theorem ramEvalSquareGenB0 {n w : ℕ} (s : RamState n w) (s0 : ℕ)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 918)
    (hDiff : s.ctrl rDiff = 2 * s0 + 2) (hOne : s.ctrl rOne = 1)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w,
      RamSegmentContract s y 10 [] ∅ ramEvalSquareGenB0CtrlClobbers ∧
      y.pc = 1111 ∧ y.ctrl rI = s.ctrl rW ∧
        y.ctrl rRowEnd = s.ctrl rW ∧ y.ctrl rOne = 1 := by
  have small : ¬ s.ctrl rDiff < 2 := by omega
  have half : s.ctrl rDiff >>> 1 = s0 + 1 := by
    rw [Nat.shiftRight_eq_div_pow,pow_one,hDiff]; omega
  have twice : s0 + 1 + (s0 + 1) = s.ctrl rDiff := by omega
  have f918 : solverInstrAt 918 = .constC rTmp2 2 := rfl
  have f919 : solverInstrAt 919 = .cmpLTC rCond rDiff rTmp2 := rfl
  have f920 : solverInstrAt 920 = .jumpIfC rCond 926 := rfl
  have f921 : solverInstrAt 921 = .shrC rMid rDiff rOne := rfl
  have f922 : solverInstrAt 922 = .addC rMid rMid rMid := rfl
  have f923 : solverInstrAt 923 = .cmpEQC rCond rDiff rMid := rfl
  have f924 : solverInstrAt 924 = .jumpIfC rCond 1108 := rfl
  have f1108 : solverInstrAt 1108 = .constC rOne 1 := rfl
  have f1109 : solverInstrAt 1109 = .movC rI rW := rfl
  have f1110 : solverInstrAt 1110 = .movC rRowEnd rW := rfl
  refine ⟨_,EvalPath.segment (EvalPath.localRun ?_ ?_ ?_) hbd ?_ ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, and_true,
      hrun, hpc, f918, f919, f920, f921, f922, f923, f924, f1108, f1109, f1110, small, hOne, half, twice, hbd rDiff,
      show 1 < ctrlBound n w by have := le_512_ctrlBound n w; omega,
      show 2 < ctrlBound n w by have := le_512_ctrlBound n w; omega]
  intro i hi
  simp only [ramEvalSquareGenB0CtrlClobbers, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  simp_all

end Dyadic.RankOne
