module

public import Dyadic.RankOne.ParameterBranchExecution
public import Dyadic.RankOne.GlobalContentExecution
public import Dyadic.RankOne.CandidateExecution
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-- Ordered coordinate pairs for a pair of coefficient vectors. Indices are
listed in increasing order; this is the observable payload encoding used by
the source execution. -/
def orderedPairsPrefix {n w : ℕ} (u v : CoeffVector n w) :
    (k : ℕ) → k ≤ n → List (Rw w × Rw w)
  | 0, _ => []
  | k + 1, hk =>
      orderedPairsPrefix u v k (by omega) ++
        [(u ⟨k, by omega⟩, v ⟨k, by omega⟩)]

def orderedPairs {n w : ℕ} (u v : CoeffVector n w) :
    List (Rw w × Rw w) :=
  orderedPairsPrefix u v n (Nat.le_refl n)

theorem orderedPairsPrefix_length {n w : ℕ} (u v : CoeffVector n w) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (orderedPairsPrefix u v k hk).length = k := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
      intro hk
      simp [orderedPairsPrefix, ih (by omega)]

theorem orderedPairs_length {n w : ℕ} (u v : CoeffVector n w) :
    (orderedPairs u v).length = n :=
  orderedPairsPrefix_length u v n (Nat.le_refl n)

/-- Observable result of one solver execution: failure is `none`, success is
`some` followed by the eager emitted pairs. -/
def orderedResultMap {n w : ℕ} :
    Option (CoeffVector n w × CoeffVector n w) →
      Option (List (Rw w × Rw w))
  | none => none
  | some (u, v) => some (orderedPairs u v)

/-- Runtime state of the solver. Acceptance and the emitted payload are the
only operational outputs; proofs and scalar parameters used during execution
are not returned. -/
structure FactorRankOneRuntime (n w : ℕ) where
  accepted : Bool
  outputs : List (Rw w × Rw w)

/-- Ghost resource analysis for one solver execution. None of these counters
participates in a runtime branch or changes the emitted payload. -/
structure FactorRankOneResources where
  chargedSteps : ℕ
  originalReads : ℕ
  peakAuxWords : ℕ
  outputWrites : ℕ
  triangleChecks : ℕ
  outputIterations : ℕ

structure FactorRankOneExecution (n w : ℕ) where
  runtime : FactorRankOneRuntime n w
  resources : FactorRankOneResources

def FactorRankOneExecution.observable {n w : ℕ}
    (run : FactorRankOneExecution n w) : Option (List (Rw w × Rw w)) :=
  if run.runtime.accepted then some run.runtime.outputs else none

/-- The zero-form emitter returns the canonical first basis vector paired
with the zero vector. This ordered pair list is also the observable payload
for the zero form, including dimension one. -/
def zeroEmitPair {n w : ℕ} (k : Fin n) : Rw w × Rw w :=
  (canonicalFirstBasis n w k, 0)

/-- Expected ordered zero-form payload through coordinate `k-1`. -/
def zeroEmitExpected {n w : ℕ} :
    (k : ℕ) → k ≤ n → List (Rw w × Rw w)
  | 0, _ => []
  | k + 1, hk =>
      zeroEmitExpected (n := n) (w := w) k (by omega) ++
        [zeroEmitPair (n := n) (w := w) ⟨k, by omega⟩]

/-- Prefix form of the zero-form emitter invariant. -/
def zeroEmitPrefix {n w : ℕ} :
    (k : ℕ) → k ≤ n → List (Rw w × Rw w) → List (Rw w × Rw w)
  | 0, _, out => out
  | k + 1, hk, out =>
      zeroEmitPrefix (n := n) (w := w) k (by omega)
        (zeroEmitPair (n := n) (w := w) ⟨k, by omega⟩ :: out)

/-- Control words of the canonical zero-form emitter: descending counter,
index, program point, and loop guards. Two words hold the canonical pair
during prepend/return. -/
def zeroEmitControlWords : ℕ := 6
def zeroEmitPairWords : ℕ := 2
def zeroEmitFrameWords : ℕ := zeroEmitControlWords + zeroEmitPairWords

theorem zeroEmitFrame_split :
    zeroEmitControlWords + zeroEmitPairWords = zeroEmitFrameWords := by
  decide

/-- Ghost accounting for the canonical zero-form emitter. -/
structure ZeroEmitRun (n w : ℕ) where
  outputs : List (Rw w × Rw w)
  chargedSteps : ℕ
  peakAuxWords : ℕ
  writes : ℕ
  iterations : ℕ

/-- Descending emitter for the canonical zero witness. Each step reads no
original coefficient, forms the canonical pair, prepends it, and charges two
output writes; the terminal branch charges two steps. -/
def zeroEmitLoop {n w : ℕ} :
    (k : ℕ) → k ≤ n → ZeroEmitRun n w → ZeroEmitRun n w
  | 0, _, s =>
      { s with
        chargedSteps := s.chargedSteps + 2
        peakAuxWords := max s.peakAuxWords zeroEmitFrameWords }
  | k + 1, hk, s =>
      let idx : Fin n := ⟨k, by omega⟩
      let next : ZeroEmitRun n w :=
        { outputs := zeroEmitPair (n := n) (w := w) idx :: s.outputs
          chargedSteps := s.chargedSteps + 5
          peakAuxWords := max s.peakAuxWords zeroEmitFrameWords
          writes := s.writes + 2
          iterations := s.iterations + 1 }
      zeroEmitLoop k (by omega) next
termination_by k _ _ => k

def zeroEmitExecute (n w : ℕ) : ZeroEmitRun n w :=
  zeroEmitLoop n (Nat.le_refl n) ⟨[], 0, 0, 0, 0⟩

private theorem zeroEmitPrefix_eq_expected_append {n w : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n) (out : List (Rw w × Rw w)),
      zeroEmitPrefix (n := n) (w := w) k hk out =
        zeroEmitExpected (n := n) (w := w) k hk ++ out := by
  intro k
  induction k with
  | zero => intro hk out; rfl
  | succ k ih =>
      intro hk out
      simp only [zeroEmitPrefix, zeroEmitExpected]
      rw [ih (by omega) (zeroEmitPair (n := n) (w := w) ⟨k, by omega⟩ :: out)]
      simp [List.append_assoc]

private theorem zeroEmitLoop_contract {n w : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n) (s : ZeroEmitRun n w),
    let t := zeroEmitLoop (n := n) (w := w) k hk s
    t.outputs = zeroEmitPrefix (n := n) (w := w) k hk s.outputs ∧
      t.chargedSteps = s.chargedSteps + 2 + 5 * k ∧
      t.peakAuxWords ≤ max s.peakAuxWords zeroEmitFrameWords ∧
      t.writes = s.writes + 2 * k ∧ t.iterations = s.iterations + k := by
  intro k
  induction k with
  | zero =>
      intro hk s
      simp [zeroEmitLoop, zeroEmitPrefix]
  | succ k ih =>
      intro hk s
      let next : ZeroEmitRun n w :=
        { outputs := zeroEmitPair (n := n) (w := w) ⟨k, by omega⟩ :: s.outputs
          chargedSteps := s.chargedSteps + 5
          peakAuxWords := max s.peakAuxWords zeroEmitFrameWords
          writes := s.writes + 2
          iterations := s.iterations + 1 }
      have ht := ih (by omega) next
      rcases ht with ⟨h1, h2, h3, h4, h5⟩
      have hnextSteps : next.chargedSteps = s.chargedSteps + 5 := rfl
      have hnextPeak : next.peakAuxWords =
          max s.peakAuxWords zeroEmitFrameWords := rfl
      have hnextWrites : next.writes = s.writes + 2 := rfl
      have hnextIterations : next.iterations = s.iterations + 1 := rfl
      dsimp only
      simp only [zeroEmitLoop]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [next] at h1
        rw [h1]
        simp only [zeroEmitPrefix]
      · simp only [next] at h2
        omega
      · simp only [next] at h3
        have hmax : max (max s.peakAuxWords zeroEmitFrameWords)
            zeroEmitFrameWords =
            max s.peakAuxWords zeroEmitFrameWords := by
          apply le_antisymm
          · exact max_le le_rfl (le_max_right _ _)
          · exact le_max_left _ _
        rw [hmax] at h3
        exact h3
      · simp only [next] at h4
        omega
      · simp only [next] at h5
        omega

private theorem zeroEmitExpected_length {n w : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n),
      (zeroEmitExpected (n := n) (w := w) k hk).length = k := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
      intro hk
      simp only [zeroEmitExpected, List.length_append, List.length_singleton]
      rw [ih (by omega)]

theorem zeroEmitExecute_contract (n w : ℕ) :
    let run := zeroEmitExecute n w
    run.outputs = zeroEmitExpected (n := n) (w := w) n (Nat.le_refl n) ∧
      run.outputs.length = n ∧
      run.chargedSteps = 2 + 5 * n ∧
      run.peakAuxWords ≤ zeroEmitFrameWords ∧
      run.writes = 2 * n ∧ run.iterations = n := by
  have h := zeroEmitLoop_contract (n := n) (w := w) n (Nat.le_refl n)
    ⟨[], 0, 0, 0, 0⟩
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  have hout : (zeroEmitExecute n w).outputs =
      zeroEmitExpected (n := n) (w := w) n (Nat.le_refl n) := by
    simp only [zeroEmitExecute]
    rw [h1, zeroEmitPrefix_eq_expected_append]
    simp
  have hlen : (zeroEmitExecute n w).outputs.length = n := by
    rw [hout]
    exact zeroEmitExpected_length n (Nat.le_refl n)
  refine ⟨hout, hlen, ?_, ?_, ?_, ?_⟩
  · simp only [zeroEmitExecute] at h2 ⊢
    omega
  · simp only [zeroEmitExecute] at h3 ⊢
    omega
  · simp only [zeroEmitExecute] at h4 ⊢
    omega
  · simp only [zeroEmitExecute] at h5 ⊢
    omega

theorem zeroEmitExpected_eq_orderedPairs {n w : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n),
      zeroEmitExpected (n := n) (w := w) k hk =
        orderedPairsPrefix (canonicalFirstBasis n w)
          (0 : CoeffVector n w) k hk := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
      intro hk
      simp only [zeroEmitExpected, orderedPairsPrefix, zeroEmitPair,
        Pi.zero_apply]
      rw [ih (by omega)]

theorem zeroEmitExecute_eq_orderedPairs {n w : ℕ} :
    (zeroEmitExecute n w).outputs =
      orderedPairs (canonicalFirstBasis n w) (0 : CoeffVector n w) := by
  rw [(zeroEmitExecute_contract n w).1]
  exact zeroEmitExpected_eq_orderedPairs n (Nat.le_refl n)

theorem candidateEmitExpected_eq_orderedPairsPrefix {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w)
    (params : CandidateBranch n (w - e)) :
    ∀ (k : ℕ) (hk : k ≤ n),
      candidateEmitExpected Q he hstrict params k hk =
        orderedPairsPrefix
          (fun k => (candidateEmitValue Q he hstrict params k).1)
          (fun k => (candidateEmitValue Q he hstrict params k).2) k hk := by
  intro k
  induction k with
  | zero =>
      intro hk
      simp only [candidateEmitExpected, orderedPairsPrefix]
  | succ k ih =>
      intro hk
      simp only [candidateEmitExpected, orderedPairsPrefix]
      rw [ih (by omega)]

/-- Retained content scalar, dispatch control, and branch-storage counts for
the composed solver. These are source-model slots, distinct from ghost cost
metadata. -/
def contentRetainedScalarWords : ℕ := 1
def solverDispatchControlWords : ℕ := 4
def candidateBranchStoredWords : ℕ := 6

/-- Fixed dispatch and handoff charges in the composed solver, each `2`:
content dispatch (compare `e = w`, select tail); params call (dispatch,
inspect result); reject handoff (pack rejection, return); phase handoff
(pass branch, return). -/
def solverContentDispatchSteps : ℕ := 2
def solverParamsCallSteps : ℕ := 2
def solverRejectHandoffSteps : ℕ := 2
def solverPhaseHandoffSteps : ℕ := 2

def solverZeroPathReservedWords : ℕ :=
  contentRetainedScalarWords + solverDispatchControlWords + zeroEmitFrameWords

def solverParamsPathReservedWords : ℕ :=
  contentRetainedScalarWords + solverDispatchControlWords + paramsAtReservedWords

def solverPhasePathReservedWords : ℕ :=
  contentRetainedScalarWords + candidateBranchStoredWords +
    solverDispatchControlWords + 47

def solverReservedAuxWords : ℕ :=
  max solverZeroPathReservedWords
    (max solverParamsPathReservedWords solverPhasePathReservedWords)

theorem solverReservedAuxWords_eq : solverReservedAuxWords = 58 := by
  decide

theorem solverZeroPath_frame_fit :
    contentRetainedScalarWords + solverDispatchControlWords +
      zeroEmitFrameWords ≤ solverZeroPathReservedWords := by
  dsimp [solverZeroPathReservedWords]
  omega

theorem solverParamsPath_frame_fit :
    contentRetainedScalarWords + solverDispatchControlWords +
      paramsAtReservedWords ≤ solverParamsPathReservedWords := by
  dsimp [solverParamsPathReservedWords]
  omega

theorem solverPhasePath_frame_fit :
    contentRetainedScalarWords + candidateBranchStoredWords +
      solverDispatchControlWords + 47 ≤ solverPhasePathReservedWords := by
  dsimp [solverPhasePathReservedWords]
  omega

theorem solverZeroTail_frame_fit {n w : ℕ} :
    contentRetainedScalarWords + solverDispatchControlWords +
      (zeroEmitExecute n w).peakAuxWords ≤ solverZeroPathReservedWords := by
  have hpeak := (zeroEmitExecute_contract n w).2.2.2.1
  exact (Nat.add_le_add_left hpeak
    (contentRetainedScalarWords + solverDispatchControlWords)).trans
    solverZeroPath_frame_fit

/-- Solve a zero-content form after its content scalar has been retained. -/
def zeroSolverTail (n w : ℕ) : FactorRankOneExecution n w :=
  let emit := zeroEmitExecute n w
  { runtime := { accepted := true, outputs := emit.outputs }
    resources :=
      { chargedSteps := emit.chargedSteps
        originalReads := 0
        peakAuxWords := contentRetainedScalarWords +
          solverDispatchControlWords + emit.peakAuxWords
        outputWrites := emit.writes
        triangleChecks := 0
        outputIterations := emit.iterations } }

/-- Run parameter selection once and, when it succeeds, verify and emit the
candidate. The retained content scalar is counted in every frame. -/
def activeSolverExecute {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w) : FactorRankOneExecution n w :=
  let params := computeParamsAtExecute Q e he
  let paramsPeak := contentRetainedScalarWords +
    solverDispatchControlWords + params.peakAuxWords
  match _hparams : params.value with
  | none =>
      { runtime := { accepted := false, outputs := [] }
        resources :=
          { chargedSteps := params.chargedSteps + solverParamsCallSteps +
              solverRejectHandoffSteps
            originalReads := params.originalReads
            peakAuxWords := paramsPeak
            outputWrites := 0
            triangleChecks := 0
            outputIterations := 0 } }
  | some branch =>
      let phase := candidatePhaseExecute Q he hstrict branch
      { runtime := { accepted := phase.accepted, outputs := phase.outputs }
        resources :=
          { chargedSteps := params.chargedSteps + solverParamsCallSteps +
              phase.chargedSteps + solverPhaseHandoffSteps
            originalReads := params.originalReads + phase.originalReads
            peakAuxWords := max paramsPeak
              (contentRetainedScalarWords + candidateBranchStoredWords +
                solverDispatchControlWords + phase.peakAuxWords)
            outputWrites := phase.outputWrites
            triangleChecks := phase.triangleChecks
            outputIterations := phase.outputIterations } }

/-- End-to-end charged source execution of `factorRankOne?`. Form content is
computed exactly once; its result selects the canonical zero-form emitter or
one active-width branch-selection/verification/emission pass. -/
def factorRankOneExecute {n w : ℕ} (Q : FormalQuadraticForm n w)
    (_hn : 1 ≤ n) (_hw : 1 ≤ w) : FactorRankOneExecution n w :=
  let contentRun := executeFormContent Q
  let e := contentRun.result
  have he : e ≤ w := (executeFormContent_contract Q).2.1
  let tail : FactorRankOneExecution n w :=
    if hzero : e = w then zeroSolverTail n w
    else activeSolverExecute Q he (by omega)
  { runtime := tail.runtime
    resources :=
      { chargedSteps := contentRun.chargedSteps +
          solverContentDispatchSteps + tail.resources.chargedSteps
        originalReads := contentRun.logicalReads +
          tail.resources.originalReads
        peakAuxWords := max contentRun.peakAuxWords tail.resources.peakAuxWords
        outputWrites := tail.resources.outputWrites
        triangleChecks := tail.resources.triangleChecks
        outputIterations := tail.resources.outputIterations } }

theorem zeroSolverTail_observable (n w : ℕ) :
    (zeroSolverTail n w).observable =
      some (orderedPairs (canonicalFirstBasis n w) (0 : CoeffVector n w)) := by
  simp [zeroSolverTail, FactorRankOneExecution.observable,
    zeroEmitExecute_eq_orderedPairs]

theorem zeroSolverTail_contract (n w : ℕ) :
    let run := zeroSolverTail n w
    run.runtime.accepted = true ∧
      run.runtime.outputs =
        orderedPairs (canonicalFirstBasis n w) (0 : CoeffVector n w) ∧
      run.runtime.outputs.length = n ∧
      run.resources.chargedSteps = 2 + 5 * n ∧
      run.resources.originalReads = 0 ∧
      run.resources.peakAuxWords ≤ solverZeroPathReservedWords ∧
      run.resources.outputWrites = 2 * n ∧
      run.resources.triangleChecks = 0 ∧
      run.resources.outputIterations = n := by
  let z := zeroEmitExecute n w
  rcases zeroEmitExecute_contract n w with
    ⟨hzOut, hzLen, hzSteps, hzPeak, hzWrites, hzIter⟩
  have hout : z.outputs = orderedPairs (canonicalFirstBasis n w)
      (0 : CoeffVector n w) := zeroEmitExecute_eq_orderedPairs
  refine ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_, rfl, ?_⟩
  · simpa [zeroSolverTail, z] using hout
  · simpa [zeroSolverTail, z, hout] using hzLen
  · simp [zeroSolverTail, hzSteps]
  · simpa [zeroSolverTail, z] using
      (Nat.add_le_add_left hzPeak
        (contentRetainedScalarWords + solverDispatchControlWords)).trans
        solverZeroPath_frame_fit
  · simp [zeroSolverTail, hzWrites]
  · simp [zeroSolverTail, hzIter]

def activeSolverRuntime {n w e : ℕ} (Q : FormalQuadraticForm n w)
    (he : e ≤ w) (hstrict : e < w)
    (result : Option (CandidateBranch n (w - e))) : FactorRankOneRuntime n w :=
  match result with
  | none => { accepted := false, outputs := [] }
  | some branch =>
      let phase := candidatePhaseExecute Q he hstrict branch
      { accepted := phase.accepted, outputs := phase.outputs }

theorem activeSolverExecute_runtime {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w) :
    (activeSolverExecute Q he hstrict).runtime =
      activeSolverRuntime Q he hstrict (computeParamsAt Q e he) := by
  dsimp only [activeSolverExecute, activeSolverRuntime]
  have hp := (computeParamsAtExecute_contract Q e he).1
  have hp' : (computeParamsAtExecute Q e he).value = computeParamsAt Q e he := hp
  rw [hp']
  cases computeParamsAt Q e he with
  | none => rfl
  | some branch => rfl

theorem activeSolverExecute_resource_bounds {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w) :
    let run := activeSolverExecute Q he hstrict
    run.resources.chargedSteps ≤
        179 + 191 * n + 145 * triangular n + 129 * Nat.clog 2 w ∧
      run.resources.originalReads ≤ 5 + 14 * n + 12 * triangular n ∧
      run.resources.peakAuxWords ≤ solverReservedAuxWords := by
  classical
  have hp := computeParamsAtExecute_contract Q e he
  have hpSteps : (computeParamsAtExecute Q e he).chargedSteps ≤
      162 + 115 * n + 14 * triangular n + 129 * Nat.clog 2 w := hp.2.1
  have hpReads : (computeParamsAtExecute Q e he).originalReads ≤
      5 + 9 * n + triangular n := hp.2.2.1
  have hpPeak : (computeParamsAtExecute Q e he).peakAuxWords ≤
      paramsAtReservedWords := hp.2.2.2.1
  dsimp only [activeSolverExecute]
  split
  · rename_i hnone
    let callPeak := contentRetainedScalarWords +
      solverDispatchControlWords +
        (computeParamsAtExecute Q e he).peakAuxWords
    have hpeak : contentRetainedScalarWords + solverDispatchControlWords +
        (computeParamsAtExecute Q e he).peakAuxWords ≤
          solverParamsPathReservedWords := by
      have := Nat.add_le_add_left hpPeak
        (contentRetainedScalarWords + solverDispatchControlWords)
      exact this.trans solverParamsPath_frame_fit
    have hreserved : solverParamsPathReservedWords ≤
        solverReservedAuxWords := by
      dsimp [solverReservedAuxWords]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    refine ⟨?_, ?_, ?_⟩
    · show (computeParamsAtExecute Q e he).chargedSteps +
          solverParamsCallSteps + solverRejectHandoffSteps ≤ _
      dsimp [solverParamsCallSteps, solverRejectHandoffSteps]
      omega
    · show (computeParamsAtExecute Q e he).originalReads ≤ _
      omega
    · show callPeak ≤ solverReservedAuxWords
      exact hpeak.trans hreserved
  · rename_i branch hsome
    let phase := candidatePhaseExecute Q he hstrict branch
    have hph := candidatePhaseExecute_contract Q he hstrict branch
    have hphSteps : phase.chargedSteps ≤
        13 + 76 * n + 131 * triangular n := by
      simpa [phase] using hph.2.2.1
    have hphPeak : phase.peakAuxWords ≤ 47 := by
      simpa [phase] using hph.2.2.2.1
    have hphReads : phase.originalReads ≤ 5 * n + 11 * triangular n := by
      simpa [phase] using hph.2.2.2.2.1
    let callPeak := contentRetainedScalarWords +
      solverDispatchControlWords +
        (computeParamsAtExecute Q e he).peakAuxWords
    let phasePeak := contentRetainedScalarWords + candidateBranchStoredWords +
      solverDispatchControlWords + phase.peakAuxWords
    have hcall : callPeak ≤ solverParamsPathReservedWords := by
      have := Nat.add_le_add_left hpPeak
        (contentRetainedScalarWords + solverDispatchControlWords)
      exact this.trans solverParamsPath_frame_fit
    have hphase : phasePeak ≤ solverPhasePathReservedWords := by
      have := Nat.add_le_add_left hphPeak
        (contentRetainedScalarWords + candidateBranchStoredWords +
          solverDispatchControlWords)
      exact this.trans solverPhasePath_frame_fit
    have hreservedP : solverParamsPathReservedWords ≤
        solverReservedAuxWords := by
      dsimp [solverReservedAuxWords]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hreservedPh : solverPhasePathReservedWords ≤
        solverReservedAuxWords := by
      dsimp [solverReservedAuxWords]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨?_, ?_, ?_⟩
    · show (computeParamsAtExecute Q e he).chargedSteps +
          solverParamsCallSteps + phase.chargedSteps +
          solverPhaseHandoffSteps ≤ _
      dsimp [solverParamsCallSteps, solverPhaseHandoffSteps]
      omega
    · show (computeParamsAtExecute Q e he).originalReads +
          phase.originalReads ≤ _
      omega
    · show max callPeak phasePeak ≤ solverReservedAuxWords
      exact max_le (hcall.trans hreservedP) (hphase.trans hreservedPh)

theorem activeSolverExecute_observable_eq_factorRankOne {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    (e : ℕ) (he : e ≤ w) (hstrict : e < w) (heq : e = formContent Q) :
    (activeSolverExecute Q he hstrict).observable =
      orderedResultMap (factorRankOne? hn hw Q) := by
  subst e
  have hcontentNe : formContent Q ≠ w := by omega
  unfold FactorRankOneExecution.observable
  rw [activeSolverExecute_runtime]
  have hparamsProof :
      computeParamsAt Q (formContent Q) he =
        computeParamsAt Q (formContent Q) (formContent_le_width Q) := by
    rfl
  cases hc : computeParamsAt Q (formContent Q) he with
  | none =>
      have hparams : computeParamsAt Q (formContent Q)
          (formContent_le_width Q) = none := by
        rw [← hparamsProof, hc]
      have hfactor : factorRankOne? hn hw Q = none := by
        unfold factorRankOne?
        dsimp only
        simp [hcontentNe, hparams]
      simp [activeSolverRuntime, hfactor, orderedResultMap]
  | some branch =>
      let phase := candidatePhaseExecute Q he hstrict branch
      have hparams : computeParamsAt Q (formContent Q)
          (formContent_le_width Q) = some branch := by
        rw [← hparamsProof, hc]
      by_cases hacc : phase.accepted = true
      · have hphase := candidatePhaseExecute_contract Q he hstrict branch
        have hcheckTrue : (candidateCheckExecute Q he hstrict branch).value = true := by
          have hacceptedEq := hphase.1
          rw [hacc] at hacceptedEq
          exact hacceptedEq.symm
        have houtputs : phase.outputs =
            candidateEmitExpected Q he hstrict branch n (Nat.le_refl n) := by
          have hout := hphase.2.1
          simp [hcheckTrue] at hout
          exact hout
        have hbridge := factorRankOne_candidatePhase_bridge hn hw Q hcontentNe
          branch hparams hacc
        rcases hbridge with ⟨hfactor, hbridgeOut⟩
        have hfactor' : factorRankOne? hn hw Q = some
            ((fun k => (candidateEmitValue Q he hstrict branch k).1),
             (fun k => (candidateEmitValue Q he hstrict branch k).2)) := by
          simpa using hfactor
        have hordered : phase.outputs =
            orderedPairs
              (fun k => (candidateEmitValue Q he hstrict branch k).1)
              (fun k => (candidateEmitValue Q he hstrict branch k).2) := by
          rw [houtputs]
          have hpref := candidateEmitExpected_eq_orderedPairsPrefix
            Q he hstrict branch n (Nat.le_refl n)
          simpa [orderedPairs] using hpref
        simp only [activeSolverRuntime]
        change (if phase.accepted = true then some phase.outputs else none) = _
        rw [hacc, hordered, hfactor']
        simp [orderedResultMap, orderedPairs]
      · have hreject : phase.accepted = false := by
          cases h : phase.accepted <;> simp_all
        have hphase := candidatePhaseExecute_contract Q he hstrict branch
        have hcheckFalse : (candidateCheckExecute Q he hstrict branch).value = false := by
          have hacceptedEq := hphase.1
          rw [hreject] at hacceptedEq
          exact hacceptedEq.symm
        have houtputs : phase.outputs = [] := by
          have hout := hphase.2.1
          simp [hcheckFalse] at hout
          exact hout
        have hfactor := factorRankOne_candidateReject hn hw Q hcontentNe
          branch hparams hreject
        simp only [activeSolverRuntime]
        change (if phase.accepted = true then some phase.outputs else none) = _
        have haccNot : phase.accepted ≠ true := by simp [hreject]
        simp [haccNot, hfactor, orderedResultMap]

private theorem solverTail_observable_of_content {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    (e : ℕ) (he : e ≤ w) (heq : e = formContent Q) :
    (let tail : FactorRankOneExecution n w :=
      if hzero : e = w then zeroSolverTail n w
      else activeSolverExecute Q he (by omega)
     tail.observable) = orderedResultMap (factorRankOne? hn hw Q) := by
  subst e
  by_cases hzero : formContent Q = w
  · have hQzero : Q = 0 := (formContent_eq_width_iff_zero hw Q).mp hzero
    subst Q
    have hfac := factorRankOne?_zero hn hw (n := n)
    rw [hfac]
    simp [hzero, zeroSolverTail_observable, orderedResultMap]
  · have hstrict : formContent Q < w := by
      have := formContent_le_width Q
      omega
    have hact := activeSolverExecute_observable_eq_factorRankOne
      hn hw Q (formContent Q) he hstrict rfl
    simpa [hzero, FactorRankOneExecution.observable] using hact

theorem factorRankOneExecute_observable {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w) :
    (factorRankOneExecute Q hn hw).observable =
      orderedResultMap (factorRankOne? hn hw Q) := by
  unfold factorRankOneExecute
  dsimp only [FactorRankOneExecution.observable]
  exact solverTail_observable_of_content hn hw Q
    (executeFormContent Q).result
    (executeFormContent_contract Q).2.1
    (executeFormContent_eq_formContent Q)

/-- Output discipline of the active-width solver tail: rejection emits nothing
and performs no scalar output write; success emits exactly `n` pairs and
exactly `2*n` scalar output writes. -/
theorem activeSolverExecute_output_contract {n w e : ℕ}
    (Q : FormalQuadraticForm n w) (he : e ≤ w) (hstrict : e < w) :
    let run := activeSolverExecute Q he hstrict
    (run.runtime.accepted = false →
        run.runtime.outputs = [] ∧ run.resources.outputWrites = 0) ∧
      (run.runtime.accepted = true →
        run.runtime.outputs.length = n ∧
          run.resources.outputWrites = 2 * n) := by
  dsimp only [activeSolverExecute]
  split
  · constructor
    · intro _
      exact ⟨rfl, rfl⟩
    · intro h
      simp at h
  · rename_i branch hsome
    let phase := candidatePhaseExecute Q he hstrict branch
    have hp := candidatePhaseExecute_contract Q he hstrict branch
    constructor
    · intro hfalse
      have hphaseFalse : phase.accepted = false := by
        simpa [phase] using hfalse
      have hcheck : (candidateCheckExecute Q he hstrict branch).value = false := by
        have h1 := hp.1
        rw [hphaseFalse] at h1
        exact h1.symm
      have hout := hp.2.1
      have hwrites := hp.2.2.2.2.2.1
      simp [hcheck] at hout hwrites
      exact ⟨by simpa [phase] using hout, by simpa [phase] using hwrites⟩
    · intro htrue
      have hphaseTrue : phase.accepted = true := by
        simpa [phase] using htrue
      have hcheck : (candidateCheckExecute Q he hstrict branch).value = true := by
        have h1 := hp.1
        rw [hphaseTrue] at h1
        exact h1.symm
      have hout := hp.2.1
      have hwrites := hp.2.2.2.2.2.1
      simp [hcheck] at hout hwrites
      have hlen : (candidateEmitExpected Q he hstrict branch n
          (Nat.le_refl n)).length = n := by
        rw [← candidateEmitExecute_expected Q he hstrict branch]
        exact candidateEmitExecute_outputLength Q he hstrict branch
      exact ⟨by
        change phase.outputs.length = n
        rw [hout]
        exact hlen, by simpa [phase] using hwrites⟩

/-- End-to-end certified contract for one source execution of `factorRankOne?`.
The observable result is the reference decision with its factors in increasing
coordinate order. In the same execution, charged steps satisfy both an affine
triangular bound and the uniform `n² + clog w` bound, logical reads use the
triangular count, auxiliary storage is at most 58 words, rejection emits
nothing, and successful emission has exactly `n` pairs and `2*n` writes. -/
theorem factorRankOneExecute_contract {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w) :
    let run := factorRankOneExecute Q hn hw
    run.observable = orderedResultMap (factorRankOne? hn hw Q) ∧
      run.resources.chargedSteps ≤
        195 + 202 * n + 153 * triangular n + 146 * Nat.clog 2 w ∧
      run.resources.chargedSteps ≤ 550 * (n * n + Nat.clog 2 w) ∧
      run.resources.originalReads ≤
        5 + 14 * n + 13 * triangular n ∧
      run.resources.peakAuxWords ≤ 58 ∧
      (run.runtime.accepted = false →
        run.runtime.outputs = [] ∧ run.resources.outputWrites = 0) ∧
      (run.runtime.accepted = true →
        run.runtime.outputs.length = n ∧
          run.resources.outputWrites = 2 * n) := by
  dsimp only
  refine ⟨factorRankOneExecute_observable hn hw Q, ?_⟩
  let content := executeFormContent Q
  have hc := executeFormContent_contract Q
  have hcWidth : content.result ≤ w := hc.2.1
  have hcReads : content.logicalReads = n * (n + 1) / 2 := hc.2.2.2.1
  have hcSteps : content.chargedSteps ≤
      14 + 11 * n + 8 * (n * (n + 1) / 2) + 17 * Nat.clog 2 w :=
    hc.2.2.2.2.1
  have hcPeak : content.peakAuxWords ≤ 9 := hc.2.2.2.2.2.1
  have hcReadsTri : content.logicalReads = triangular n := by
    rw [hcReads, ← triangular_eq]
  have hcStepsTri : content.chargedSteps ≤
      14 + 11 * n + 8 * triangular n + 17 * Nat.clog 2 w := by
    calc content.chargedSteps
        ≤ 14 + 11 * n + 8 * (n * (n + 1) / 2) +
            17 * Nat.clog 2 w := hcSteps
      _ = 14 + 11 * n + 8 * triangular n +
            17 * Nat.clog 2 w := by rw [← triangular_eq]
  have htriLe : triangular n ≤ n * n := by
    rw [triangular_eq]
    have hle : n + 1 ≤ 2 * n := by omega
    have hprod : n * (n + 1) ≤ n * (2 * n) :=
      Nat.mul_le_mul_left n hle
    have hdouble : n * (2 * n) = 2 * (n * n) := by
      rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
    rw [hdouble] at hprod
    omega
  have hnLe : n ≤ n * n := by
    have := Nat.mul_le_mul_left n hn
    simpa using this
  have hnSqPos : 1 ≤ n * n := by
    have := Nat.mul_le_mul hn hn
    simpa using this
  have huniform : 195 + 202 * n + 153 * triangular n +
      146 * Nat.clog 2 w ≤ 550 * (n * n + Nat.clog 2 w) := by
    have h195 : 195 ≤ 195 * (n * n) := by
      calc 195 = 195 * 1 := by omega
        _ ≤ 195 * (n * n) := Nat.mul_le_mul_left 195 hnSqPos
    have h202 : 202 * n ≤ 202 * (n * n) :=
      Nat.mul_le_mul_left 202 hnLe
    have h153 : 153 * triangular n ≤ 153 * (n * n) :=
      Nat.mul_le_mul_left 153 htriLe
    have hsum : 195 + 202 * n + 153 * triangular n ≤
        195 * (n * n) + 202 * (n * n) + 153 * (n * n) := by omega
    have hpoly : 195 * (n * n) + 202 * (n * n) + 153 * (n * n) +
        146 * Nat.clog 2 w = 550 * (n * n) + 146 * Nat.clog 2 w := by ring
    have hfinal : 550 * (n * n) + 146 * Nat.clog 2 w ≤
        550 * (n * n + Nat.clog 2 w) := by
      rw [Nat.mul_add]
      omega
    omega
  unfold factorRankOneExecute
  dsimp only
  by_cases hzero : content.result = w
  · rw [dite_eq_left hzero]
    have hzt := zeroSolverTail_contract n w
    rcases hzt with ⟨hzAcc, hzOut, hzLen, hzSteps, hzReads, hzPeak,
      hzWrites, hzChecks, hzIter⟩
    have hpathLe : solverZeroPathReservedWords ≤ solverReservedAuxWords := by
      dsimp [solverReservedAuxWords]
      exact le_max_left _ _
    have hpeakAll : max content.peakAuxWords
        (zeroSolverTail n w).resources.peakAuxWords ≤ solverReservedAuxWords := by
      apply max_le
      · have hres := solverReservedAuxWords_eq
        omega
      · exact hzPeak.trans hpathLe
    have hpeak58 : max content.peakAuxWords
        (zeroSolverTail n w).resources.peakAuxWords ≤ 58 := by
      simpa [solverReservedAuxWords_eq] using hpeakAll
    have hsteps : content.chargedSteps + solverContentDispatchSteps +
        (zeroSolverTail n w).resources.chargedSteps ≤
          195 + 202 * n + 153 * triangular n + 146 * Nat.clog 2 w := by
      dsimp [solverContentDispatchSteps]
      have hzSteps' : (zeroSolverTail n w).resources.chargedSteps =
          2 + 5 * n := by simpa using hzSteps
      omega
    have hreads : content.logicalReads +
        (zeroSolverTail n w).resources.originalReads ≤
          5 + 14 * n + 13 * triangular n := by
      have hzReads' : (zeroSolverTail n w).resources.originalReads = 0 := hzReads
      omega
    refine ⟨hsteps, hsteps.trans huniform, hreads, hpeak58, ?_, ?_⟩
    · intro hfalse
      have hacc : (zeroSolverTail n w).runtime.accepted = true := hzAcc
      simp [hacc] at hfalse
    · intro htrue
      have hacc : (zeroSolverTail n w).runtime.accepted = true := hzAcc
      have hout : (zeroSolverTail n w).runtime.outputs.length = n := hzLen
      have hwrites : (zeroSolverTail n w).resources.outputWrites = 2 * n := hzWrites
      constructor
      · simpa using hout
      · simpa using hwrites
  · have hstrict : content.result < w := by omega
    rw [dite_eq_right hzero]
    let act := activeSolverExecute Q hcWidth hstrict
    have hact := activeSolverExecute_resource_bounds Q hcWidth hstrict
    rcases hact with ⟨haSteps, haReads, haPeak⟩
    have haSteps' : act.resources.chargedSteps ≤
        179 + 191 * n + 145 * triangular n + 129 * Nat.clog 2 w := by
      simpa [act] using haSteps
    have haReads' : act.resources.originalReads ≤
        5 + 14 * n + 12 * triangular n := by
      simpa [act] using haReads
    have haPeak' : act.resources.peakAuxWords ≤ solverReservedAuxWords := by
      simpa [act] using haPeak
    have houtput := activeSolverExecute_output_contract Q hcWidth hstrict
    rcases houtput with ⟨haReject, haSuccess⟩
    have hpeakAll : max content.peakAuxWords act.resources.peakAuxWords ≤
        solverReservedAuxWords := by
      apply max_le
      · have hres := solverReservedAuxWords_eq
        omega
      · exact haPeak'
    have hpeak58 : max content.peakAuxWords act.resources.peakAuxWords ≤ 58 := by
      simpa [solverReservedAuxWords_eq] using hpeakAll
    have hsteps : content.chargedSteps + solverContentDispatchSteps +
        act.resources.chargedSteps ≤
          195 + 202 * n + 153 * triangular n + 146 * Nat.clog 2 w := by
      dsimp [solverContentDispatchSteps]
      omega
    have hreads : content.logicalReads + act.resources.originalReads ≤
        5 + 14 * n + 13 * triangular n := by
      omega
    refine ⟨hsteps, hsteps.trans huniform, hreads, hpeak58, ?_, ?_⟩
    · intro hfalse
      have hfalse' : act.runtime.accepted = false := by
        simpa [act] using hfalse
      have hr := haReject hfalse'
      exact ⟨by simpa [act] using hr.1, by simpa [act] using hr.2⟩
    · intro htrue
      have htrue' : act.runtime.accepted = true := by
        simpa [act] using htrue
      have hr := haSuccess htrue'
      exact ⟨by simpa [act] using hr.1, by simpa [act] using hr.2⟩

/-- Soundness of the charged solver: any observable success yields the
factorization pair encoded by the emitted coordinate list. -/
theorem factorRankOneExecute_sound {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    {outputs : List (Rw w × Rw w)}
    (hobs : (factorRankOneExecute Q hn hw).observable = some outputs) :
    ∃ u v : CoeffVector n w,
      outputs = orderedPairs u v ∧ formalProduct u v = Q := by
  rw [factorRankOneExecute_observable hn hw Q] at hobs
  cases hfac : factorRankOne? hn hw Q with
  | none =>
      simp [orderedResultMap, hfac] at hobs
  | some uv =>
      rcases uv with ⟨u, v⟩
      simp only [orderedResultMap, hfac, Option.some.injEq] at hobs
      exact ⟨u, v, hobs.symm, factorRankOne?_sound hn hw Q hfac⟩

/-- Completeness of the charged solver: every formal rank-one input yields an
observable accepted payload of exactly `n` ordered pairs. -/
theorem factorRankOneExecute_complete {n w : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (Q : FormalQuadraticForm n w)
    (hfactor : IsFormalRankOne Q) :
    ∃ outputs : List (Rw w × Rw w),
      (factorRankOneExecute Q hn hw).observable = some outputs ∧
        outputs.length = n := by
  obtain ⟨u, v, hfac⟩ :=
    factorRankOne?_complete_of_factorization hn hw Q hfactor
  refine ⟨orderedPairs u v, ?_, orderedPairs_length u v⟩
  rw [factorRankOneExecute_observable hn hw Q, hfac]
  rfl

end Dyadic.RankOne
