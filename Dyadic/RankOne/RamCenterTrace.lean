module

public import Dyadic.RankOne.RamCandidate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-! ## Small control/resource invariant for the shared center segment

The center segment is already certified to execute without stores and to
read exactly one coefficient.  Its existing symbolic proof is intentionally
kept opaque.  The finite invariant below uses only its fetch graph and the
number of loads already made to establish that it cannot re-enter either
the evaluator or the checker comparison. -/

private def centerPcSuccessors (pc : ℕ) : Instr → List ℕ
  | .jump target => [pc, target]
  | .jumpIfC _ target => [pc, pc + 1, target]
  | .haltZ | .haltA | .faultI => [pc]
  | _ => [pc, pc + 1]

private def centerIsLoad : Instr → Bool
  | .loadD _ _ => true
  | _ => false

private def centerIsStore : Instr → Bool
  | .storeD _ _ => true
  | _ => false

private def boundedControlNext (limit pc loads : ℕ) : List (ℕ × ℕ) :=
  let inst := solverInstrAt pc
  let loads' := loads + if centerIsLoad inst then 1 else 0
  if centerIsStore inst || loads' > limit then []
  else (centerPcSuccessors pc inst).map (fun q => (q, loads'))

private def centerControlNext (pc loads : ℕ) : List (ℕ × ℕ) :=
  boundedControlNext 1 pc loads

-- A finite inductive invariant suffices. The kernel checks the initial state,
-- closure under every successor, and safety below. No reachability search
-- needs to run during proof checking.
private abbrev Span := ℕ × ℕ × ℕ

private def states (spans : List Span) :=
  spans.flatMap fun (loads, lo, hi) =>
    (List.range' lo (hi + 1 - lo)).map fun pc => (pc, loads)

private def covered (spans : List Span) (s : ℕ × ℕ) :=
  spans.any fun (loads, lo, hi) => decide (s.2 = loads ∧ lo ≤ s.1 ∧ s.1 ≤ hi)

private theorem covered_mem {spans : List Span} {s : ℕ × ℕ}
    (h : covered spans s = true) : s ∈ states spans := by
  obtain ⟨⟨loads,lo,hi⟩,hm,hc⟩ := List.any_eq_true.mp h
  change decide (s.2 = loads ∧ lo ≤ s.1 ∧ s.1 ≤ hi) = true at hc
  obtain ⟨eq,l,u⟩ := of_decide_eq_true hc
  refine List.mem_flatMap.mpr ⟨(loads,lo,hi),hm,List.mem_map.mpr ⟨s.1,?_,?_⟩⟩
  · exact List.mem_range'.mpr ⟨s.1 - lo, by omega, by simp; omega⟩
  · exact Prod.ext rfl eq.symm

-- (loads, first PC, last PC), both endpoints included.
private def centerSpans : List Span :=
  [(0,1207,1221), (1,847,867), (1,872,891), (1,911,913), (1,932,933),
   (1,1087,1107), (1,1156,1260)]

private def afterSpans : List Span :=
  [(0,919,931), (0,934,950), (0,1039,1056), (0,1108,1125),
   (1,950,976), (1,1056,1076), (1,1125,1145)] ++ centerSpans

private def centerControlStates := states centerSpans
private def evalAfterControlStates := states afterSpans

private def evalAfterControlNext (pc loads : ℕ) : List (ℕ × ℕ) :=
  centerControlNext pc loads

private def centerControlClosed : Bool := centerControlStates.all fun state =>
  (centerControlNext state.1 state.2).all (covered centerSpans)

private def centerControlSafe : Bool := centerControlStates.all fun state =>
  decide (state.1 ≠ 896 ∧ state.1 ≠ 918)

set_option maxRecDepth 8192 in
private theorem centerControlClosed_eq_true : centerControlClosed = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem centerControlSafe_eq_true : centerControlSafe = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem centerControlInitial : (1207, 0) ∈ centerControlStates := by
  decide +kernel

private theorem centerControl_next_mem {state next : ℕ × ℕ}
    (hstate : state ∈ centerControlStates)
    (hnext : next ∈ centerControlNext state.1 state.2) :
    next ∈ centerControlStates := by
  have hclosed := List.all_eq_true.mp centerControlClosed_eq_true state hstate
  have hnext' := List.all_eq_true.mp hclosed next hnext
  exact covered_mem hnext'

private theorem centerControl_safe_mem {state : ℕ × ℕ}
    (hstate : state ∈ centerControlStates) :
    state.1 ≠ 896 ∧ state.1 ≠ 918 := by
  have hs := List.all_eq_true.mp centerControlSafe_eq_true state hstate
  exact of_decide_eq_true hs

private theorem centerStep_pc_mem {n w : ℕ} {s : RamState n w}
    (_hrun : s.st = RamStatus.running) :
    (stepAt solverInstrAt s).pc ∈
      centerPcSuccessors s.pc (solverInstrAt s.pc) := by
  have hmem := stepAt_pc_mem solverInstrAt s
  cases hinstr : solverInstrAt s.pc <;>
    simpa [ramPcSuccessors, centerPcSuccessors, hinstr] using hmem

/-- A trace with a bounded load list and no stores stays inside any closed
finite control/resource set whose transition allows the observed PC and load
count updates. -/
private theorem boundedTrace_control_mem {n w : ℕ} {steps : ℕ}
    {s : RamState n w} (limit start : ℕ)
    (states : List (ℕ × ℕ)) (initialMem : (start, 0) ∈ states)
    (hclosed : ∀ {state next : ℕ × ℕ}, state ∈ states →
      next ∈ boundedControlNext limit state.1 state.2 → next ∈ states)
    (hpc : s.pc = start)
    (hloadBound : (loadAddrsAt solverInstrAt steps s).length ≤ limit)
    (hstores : storeAddrsAt solverInstrAt steps s = [])
    (hprefix : ∀ q, q ≤ steps → (runStepsAt solverInstrAt q s).st = RamStatus.running) :
    ∀ q, q ≤ steps →
      ((runStepsAt solverInstrAt q s).pc,
        (loadAddrsAt solverInstrAt q s).length) ∈ states := by
  intro q
  induction q with
  | zero =>
      intro _
      simpa [runStepsAt, loadAddrsAt, hpc] using initialMem
  | succ q ih =>
      intro hq
      have hqPrev : q ≤ steps := by omega
      have hprevMem := ih hqPrev
      let x := runStepsAt solverInstrAt q s
      have hxrun : x.st = RamStatus.running := hprefix q hqPrev
      have hnextRun : (stepAt solverInstrAt x).st = RamStatus.running := by
        have hqstep : runStepsAt solverInstrAt (q + 1) s = stepAt solverInstrAt x := by
          simp [x, runStepsAt_succ']
        rw [← hqstep]
        exact hprefix (q + 1) hq
      have htotalPrefix : loadAddrsAt solverInstrAt (q + 1) s =
          loadAddrsAt solverInstrAt q s ++
            loadAddrsAt solverInstrAt 1 x := by
        simpa [x] using loadAddrsAt_add solverInstrAt q 1 s
      have htotalStores : storeAddrsAt solverInstrAt (q + 1) s =
          storeAddrsAt solverInstrAt q s ++
            storeAddrsAt solverInstrAt 1 x := by
        simpa [x] using storeAddrsAt_add solverInstrAt q 1 s
      have hstoresSplit :
          storeAddrsAt solverInstrAt (q + 1) s ++
            storeAddrsAt solverInstrAt (steps - (q + 1))
              (runStepsAt solverInstrAt (q + 1) s) = [] := by
        rw [← storeAddrsAt_add, Nat.add_sub_of_le hq, hstores]
      have hstoresPrefix : storeAddrsAt solverInstrAt (q + 1) s = [] :=
        (List.append_eq_nil_iff.mp hstoresSplit).1
      have hstoreStep : storeAddrsAt solverInstrAt 1 x = [] := by
        rw [htotalStores] at hstoresPrefix
        exact (List.append_eq_nil_iff.mp hstoresPrefix).2
      have hnotStore : ¬ ∃ ca ds, solverInstrAt x.pc = .storeD ca ds := by
        intro h
        rcases h with ⟨ca, ds, hinstr⟩
        have hbad : storeAddrsAt solverInstrAt 1 x ≠ [] := by
          simp [storeAddrsAt_succ, hxrun, hinstr]
        exact hbad hstoreStep
      have hloadPrefixBound : (loadAddrsAt solverInstrAt (q + 1) s).length ≤ limit := by
        have hsplit : loadAddrsAt solverInstrAt (q + 1) s ++
            loadAddrsAt solverInstrAt (steps - (q + 1))
              (runStepsAt solverInstrAt (q + 1) s) =
                loadAddrsAt solverInstrAt steps s := by
          rw [← loadAddrsAt_add, Nat.add_sub_of_le hq]
        have hlen := congrArg List.length hsplit
        simp only [List.length_append] at hlen
        omega
      have hloadStepLen : (loadAddrsAt solverInstrAt 1 x).length =
          if centerIsLoad (solverInstrAt x.pc) then 1 else 0 := by
        cases hinst : solverInstrAt x.pc <;>
          simp [loadAddrsAt, hxrun, centerIsLoad, hinst]
      have hloadAdd : (loadAddrsAt solverInstrAt (q + 1) s).length =
          (loadAddrsAt solverInstrAt q s).length +
            (if centerIsLoad (solverInstrAt x.pc) then 1 else 0) := by
        rw [htotalPrefix, List.length_append, hloadStepLen]
      have hloadsNext :
          (loadAddrsAt solverInstrAt q s).length +
            (if centerIsLoad (solverInstrAt x.pc) then 1 else 0) ≤ limit := by
        rw [← hloadAdd]
        exact hloadPrefixBound
      have hloadGuard : ¬
          (loadAddrsAt solverInstrAt q s).length +
              (if centerIsLoad (solverInstrAt x.pc) then 1 else 0) > limit := by
        omega
      have hloadGuardBool : decide (
          (loadAddrsAt solverInstrAt q s).length +
              (if centerIsLoad (solverInstrAt x.pc) then 1 else 0) > limit) = false := by
        by_cases hp : (loadAddrsAt solverInstrAt q s).length +
            (if centerIsLoad (solverInstrAt x.pc) then 1 else 0) > limit
        · exact False.elim (hloadGuard hp)
        · simp [hp]
      have hnotStoreBool : centerIsStore (solverInstrAt x.pc) = false := by
        cases hinst : solverInstrAt x.pc with
        | storeD ca ds => exact absurd ⟨ca, ds, hinst⟩ hnotStore
        | _ => rfl
      have hnextPc := centerStep_pc_mem hxrun
      have hnextMember :
          ((stepAt solverInstrAt x).pc,
            (loadAddrsAt solverInstrAt (q + 1) s).length) ∈
              boundedControlNext limit x.pc (loadAddrsAt solverInstrAt q s).length := by
        unfold boundedControlNext
        simp only [hnotStoreBool, hloadGuardBool, Bool.false_or,
          Bool.false_eq_true, ite_false]
        apply List.mem_map.mpr
        exact ⟨(stepAt solverInstrAt x).pc, hnextPc, by rw [hloadAdd]⟩
      have hnextMember' := hclosed hprevMem hnextMember
      have hstateNext : runStepsAt solverInstrAt (q + 1) s =
          stepAt solverInstrAt x := by
        simp [x, runStepsAt_succ']
      simpa [hstateNext] using hnextMember'

private theorem centerTrace_control_mem {n w : ℕ} {steps : ℕ}
    {s : RamState n w} (hpc : s.pc = 1207)
    (hloads : ∃ addr, loadAddrsAt solverInstrAt steps s = [addr])
    (hstores : storeAddrsAt solverInstrAt steps s = [])
    (hprefix : ∀ q, q ≤ steps → (runStepsAt solverInstrAt q s).st = RamStatus.running) :
    ∀ q, q ≤ steps →
      ((runStepsAt solverInstrAt q s).pc,
        (loadAddrsAt solverInstrAt q s).length) ∈ centerControlStates := by
  rcases hloads with ⟨addr, hloads⟩
  apply boundedTrace_control_mem 1 1207 centerControlStates centerControlInitial
  · intro state next hs hn
    exact centerControl_next_mem hs hn
  · exact hpc
  · simp [hloads]
  · exact hstores
  · exact hprefix

/-- The shared active-load/halving segment cannot visit checker PC 896 or
re-enter evaluator PC 918. This is proved over the exact trace returned by
the segment contract and does not reopen its arithmetic proof. -/
theorem ramCenterSeg_pcAvoids {n w : ℕ} {steps : ℕ}
    {s out : RamState n w} (hpc : s.pc = 1207)
    (hfin : runStepsAt solverInstrAt steps s = out)
    (hloads : ∃ addr, loadAddrsAt solverInstrAt steps s = [addr])
    (hstores : storeAddrsAt solverInstrAt steps s = [])
    (hprefix : ∀ q, q < steps → (runStepsAt solverInstrAt q s).st = RamStatus.running)
    (hout : out.st = RamStatus.running) :
    runningPcAvoids solverInstrAt 896 steps s ∧
      runningPcAvoids solverInstrAt 918 steps s := by
  have hprefix' : ∀ q, q ≤ steps →
      (runStepsAt solverInstrAt q s).st = RamStatus.running := by
    intro q hq
    by_cases hlt : q < steps
    · exact hprefix q hlt
    · have hqeq : q = steps := by omega
      subst q
      rw [hfin]
      exact hout
  have hmem := centerTrace_control_mem hpc hloads hstores hprefix'
  constructor <;> intro q hq
  · have hs := centerControl_safe_mem (hmem q (le_of_lt hq))
    exact hs.1
  · have hs := centerControl_safe_mem (hmem q (le_of_lt hq))
    exact hs.2

private def evalAfterControlClosed : Bool :=
  evalAfterControlStates.all fun state =>
    (evalAfterControlNext state.1 state.2).all (covered afterSpans)

private def evalAfterControlSafe : Bool :=
  evalAfterControlStates.all fun state => decide (state.1 ≠ 896 ∧ state.1 ≠ 918)

set_option maxRecDepth 8192 in
private theorem evalAfterControlClosed_eq_true : evalAfterControlClosed = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem evalAfterControlSafe_eq_true : evalAfterControlSafe = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem evalAfterControlInitial : (919, 0) ∈ evalAfterControlStates := by
  decide +kernel

private theorem evalAfterControl_next_mem {state next : ℕ × ℕ}
    (hstate : state ∈ evalAfterControlStates)
    (hnext : next ∈ centerControlNext state.1 state.2) :
    next ∈ evalAfterControlStates := by
  have hclosed := List.all_eq_true.mp evalAfterControlClosed_eq_true state hstate
  have hnext' := List.all_eq_true.mp hclosed next hnext
  exact covered_mem hnext'

private theorem evalAfterControl_safe_mem {state : ℕ × ℕ}
    (hstate : state ∈ evalAfterControlStates) :
    state.1 ≠ 896 ∧ state.1 ≠ 918 := by
  have hs := List.all_eq_true.mp evalAfterControlSafe_eq_true state hstate
  exact of_decide_eq_true hs

private theorem evalAfterTrace_control_mem {n w : ℕ} {steps : ℕ}
    {s : RamState n w} (hpc : s.pc = 919)
    (hloads : ∃ addr, loadAddrsAt solverInstrAt steps s = [addr])
    (hstores : storeAddrsAt solverInstrAt steps s = [])
    (hprefix : ∀ q, q ≤ steps → (runStepsAt solverInstrAt q s).st = RamStatus.running) :
    ∀ q, q ≤ steps →
      ((runStepsAt solverInstrAt q s).pc,
        (loadAddrsAt solverInstrAt q s).length) ∈ evalAfterControlStates := by
  rcases hloads with ⟨addr, hloads⟩
  apply boundedTrace_control_mem 1 919 evalAfterControlStates evalAfterControlInitial
  · intro state next hs hn
    exact evalAfterControl_next_mem hs hn
  · exact hpc
  · simp [hloads]
  · exact hstores
  · exact hprefix

/-- The zero evaluator's single-load body (918 to 1198) cannot visit the
checker comparison or re-enter the evaluator. The proof uses the actual
one-read/no-store trace and an independently checked finite control closure. -/
theorem ramEvalBody_pcAvoids_oneLoad {n w : ℕ} {steps : ℕ}
    {s out : RamState n w} (hpc : s.pc = 918)
    (hfin : runStepsAt solverInstrAt steps s = out) (houtPc : out.pc = 1198)
    (houtRun : out.st = RamStatus.running)
    (hloads : ∃ addr, loadAddrsAt solverInstrAt steps s = [addr])
    (hstores : storeAddrsAt solverInstrAt steps s = [])
    (hprefix : ∀ q, q < steps → (runStepsAt solverInstrAt q s).st = RamStatus.running) :
    runningPcAvoids solverInstrAt 896 steps s ∧
      (∀ q, 0 < q → q < steps → (runStepsAt solverInstrAt q s).pc ≠ 918) := by
  have hstepsPos : 0 < steps := by
    by_contra h
    have hz : steps = 0 := by omega
    subst steps
    have heq : s = out := by simpa [runStepsAt] using hfin
    have : s.pc = 1198 := by rw [heq, houtPc]
    omega
  have hstepsAfter : 1 < steps := by
    by_contra h
    have hone : steps = 1 := by omega
    subst steps
    have heq : runStepsAt solverInstrAt 1 s = out := hfin
    have hpc1 : (runStepsAt solverInstrAt 1 s).pc = 919 := by
      have hstartRun : s.st = RamStatus.running := hprefix 0 (by omega)
      have hfetch : solverInstrAt s.pc = .constC rTmp2 2 := by
        rw [hpc]
        rfl
      have hstep := stepAt_constC hstartRun hfetch (two_lt_ctrlBound n w)
      have hp := congrArg RamState.pc hstep
      rw [hpc] at hp
      simpa [runStepsAt] using hp
    rw [heq] at hpc1
    omega
  let first := stepAt solverInstrAt s
  have hfirst : runStepsAt solverInstrAt 1 s = first := rfl
  have hfirstRun : first.st = RamStatus.running := by
    rw [← hfirst]
    exact hprefix 1 (by omega)
  have hstartRun : s.st = RamStatus.running := hprefix 0 (by omega)
  have hfirstPc : first.pc = 919 := by
    have hfetch : solverInstrAt s.pc = .constC rTmp2 2 := by
      rw [hpc]
      rfl
    have hstep := stepAt_constC hstartRun hfetch (two_lt_ctrlBound n w)
    have hp := congrArg RamState.pc hstep
    change (stepAt solverInstrAt s).pc = 919
    rw [hp, hpc]
  have hfetch918 : solverInstrAt 918 = .constC rTmp2 2 := by rfl
  have hfirstLoads : loadAddrsAt solverInstrAt 1 s = [] := by
    simp [loadAddrsAt, hstartRun, hpc, hfetch918]
  have hfirstStores : storeAddrsAt solverInstrAt 1 s = [] := by
    simp [storeAddrsAt, hstartRun, hpc, hfetch918]
  have hsplitSteps : 1 + (steps - 1) = steps := by omega
  have hfinTail : runStepsAt solverInstrAt (steps - 1) first = out := by
    have hfin' : runStepsAt solverInstrAt (1 + (steps - 1)) s = out := by
      rw [hsplitSteps]
      exact hfin
    rw [runStepsAt_add, hfirst] at hfin'
    exact hfin'
  have hloadsTail : ∃ addr,
      loadAddrsAt solverInstrAt (steps - 1) first = [addr] := by
    rcases hloads with ⟨addr, hloads⟩
    have hsplit : loadAddrsAt solverInstrAt 1 s ++
        loadAddrsAt solverInstrAt (steps - 1) first = [addr] := by
      have hloads' : loadAddrsAt solverInstrAt (1 + (steps - 1)) s = [addr] := by
        rw [hsplitSteps]
        exact hloads
      rw [loadAddrsAt_add, hfirst] at hloads'
      simpa [hfirstLoads] using hloads'
    exact ⟨addr, by simpa [hfirstLoads] using hsplit⟩
  have hstoresTail : storeAddrsAt solverInstrAt (steps - 1) first = [] := by
    have hsplit : storeAddrsAt solverInstrAt 1 s ++
        storeAddrsAt solverInstrAt (steps - 1) first = [] := by
      have hstores' : storeAddrsAt solverInstrAt (1 + (steps - 1)) s = [] := by
        rw [hsplitSteps]
        exact hstores
      rw [storeAddrsAt_add, hfirst] at hstores'
      simpa [hfirstStores] using hstores'
    simpa [hfirstStores] using hsplit
  have hprefixTail : ∀ q, q ≤ steps - 1 →
      (runStepsAt solverInstrAt q first).st = RamStatus.running := by
    intro q hq
    have hstate : runStepsAt solverInstrAt q first =
        runStepsAt solverInstrAt (q + 1) s := by
      calc
        runStepsAt solverInstrAt q first =
            runStepsAt solverInstrAt q (runStepsAt solverInstrAt 1 s) := by rw [hfirst]
        _ = runStepsAt solverInstrAt (1 + q) s := (runStepsAt_add solverInstrAt 1 q s).symm
        _ = runStepsAt solverInstrAt (q + 1) s := by congr 1; omega
    rw [hstate]
    by_cases hlt : q + 1 < steps
    · exact hprefix (q + 1) hlt
    · have hqeq : q + 1 = steps := by omega
      rw [hqeq, hfin]
      exact houtRun
  have htailMem := evalAfterTrace_control_mem hfirstPc hloadsTail hstoresTail hprefixTail
  constructor
  · intro q hq
    by_cases hq0 : q = 0
    · subst q
      rw [runStepsAt_zero, hpc]
      decide
    · have htailIndex : q - 1 ≤ steps - 1 := by omega
      have hstate : runStepsAt solverInstrAt (q - 1) first =
          runStepsAt solverInstrAt q s := by
        have hqEq : q = (q - 1) + 1 := by omega
        have hqpos : 0 < q := by omega
        calc
          runStepsAt solverInstrAt (q - 1) first =
              runStepsAt solverInstrAt (q - 1) (runStepsAt solverInstrAt 1 s) := by rw [hfirst]
          _ = runStepsAt solverInstrAt (1 + (q - 1)) s :=
              (runStepsAt_add solverInstrAt 1 (q - 1) s).symm
          _ = runStepsAt solverInstrAt q s := by
            have hqsub : q - 1 + 1 = q := Nat.sub_add_cancel hqpos
            congr 1; omega
      have hsafe := evalAfterControl_safe_mem (htailMem (q - 1) htailIndex)
      have hpcq := congrArg RamState.pc hstate
      exact fun heq => hsafe.1 (hpcq.trans heq)
  · intro q hqpos hq
    have htailIndex : q - 1 ≤ steps - 1 := by omega
    have hstate : runStepsAt solverInstrAt (q - 1) first =
        runStepsAt solverInstrAt q s := by
      have hqEq : q = (q - 1) + 1 := by omega
      calc
        runStepsAt solverInstrAt (q - 1) first =
            runStepsAt solverInstrAt (q - 1) (runStepsAt solverInstrAt 1 s) := by rw [hfirst]
        _ = runStepsAt solverInstrAt (1 + (q - 1)) s :=
            (runStepsAt_add solverInstrAt 1 (q - 1) s).symm
        _ = runStepsAt solverInstrAt q s := by
          have hqsub : q - 1 + 1 = q := Nat.sub_add_cancel hqpos
          congr 1; omega
    have hsafe := evalAfterControl_safe_mem (htailMem (q - 1) htailIndex)
    have hpcq := congrArg RamState.pc hstate
    exact fun heq => hsafe.2 (hpcq.trans heq)

end Dyadic.RankOne
