module

public import Dyadic.RankOne.DenseInput
public import Dyadic.RankOne.CoupledNewton

@[expose] public section

namespace Dyadic.RankOne

/-- The midpoint of a nontrivial interval lies strictly inside it, and both
resulting intervals have at most half the original length, rounded up. -/
theorem ctz_midpoint_bounds (lo hi : ℕ) (h : lo + 2 ≤ hi) :
    let mid := lo + (hi - lo) / 2
    lo < mid ∧ mid < hi ∧
      mid - lo ≤ (hi - lo + 1) / 2 ∧
      hi - mid ≤ (hi - lo + 1) / 2 := by
  dsimp
  omega

/-- A search step preserves the interval containing the exact valuation. -/
theorem ctz_midpoint_invariant (x lo hi : ℕ) (hx : x ≠ 0)
    (hlo : lo ≤ x.factorization 2) (hhi : x.factorization 2 < hi)
    (_hinterval : lo + 2 ≤ hi) :
    let mid := lo + (hi - lo) / 2
    if lowBitsZero x mid then
      mid ≤ x.factorization 2 ∧ x.factorization 2 < hi
    else lo ≤ x.factorization 2 ∧ x.factorization 2 < mid := by
  dsimp
  by_cases h : lowBitsZero x (lo + (hi - lo) / 2) = true
  · simp only [h, ↓reduceIte]
    exact ⟨(Nat.prime_two.pow_dvd_iff_le_factorization hx).mp
      ((lowBitsZero_eq_true_iff_dvd _ _).mp h), hhi⟩
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hlo, ?_⟩
    by_contra hn
    have hdvd : 2 ^ (lo + (hi - lo) / 2) ∣ x :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hx).mpr (by omega)
    have ht := (lowBitsZero_eq_true_iff_dvd x _).mpr hdvd
    rw [h] at ht
    contradiction

/-- The operational interval is reused at each search step. -/
structure CTZState where
  lo : ℕ
  hi : ℕ
  deriving Repr, DecidableEq

/-- Step and peak fields are ghost accounting, not operational words. -/
structure CTZResult where
  state : CTZState
  remainingFuel : ℕ
  chargedSteps : ℕ
  peakWords : ℕ
  deriving Repr, DecidableEq

/-- Strict evaluation of the two shifts and comparison used in one low-bit
test. Steps and temporary words are ghost accounting annotations. -/
structure CTZLowBitResult where
  value : Bool
  steps : ℕ
  temporaryWords : ℕ
  deriving Repr, DecidableEq

def ctzLowBitTest (x e : ℕ) : CTZLowBitResult :=
  let shifted := x >>> e
  let restored := shifted <<< e
  ⟨decide (restored = x), 3, 1⟩

@[simp] theorem ctzLowBitTest_value (x e : ℕ) :
    (ctzLowBitTest x e).value = lowBitsZero x e := by
  rfl

@[simp] theorem ctzLowBitTest_cost (x e : ℕ) :
    (ctzLowBitTest x e).steps = 3 ∧ (ctzLowBitTest x e).temporaryWords = 1 := by
  simp [ctzLowBitTest]

/-- Both data intermediates in the low-bit test are no larger than the input
word; the reconstructed value clears low bits rather than growing the word. -/
theorem ctzLowBitTest_intermediate_bounds (x e : ℕ) :
    x >>> e ≤ x ∧ (x >>> e) <<< e ≤ x := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  constructor
  · exact Nat.div_le_self x _
  · exact Nat.div_mul_le_self x _

/-- Search-iteration charges: loop and interval comparisons, subtraction,
midpoint halving and addition, two shifts, equality, branch, update,
fuel decrement, successor calculation, and loop handoff.
The term describes source operations; it is not a host-allocation bound. -/
def ctzIterationCharge : ℕ := 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1

@[simp] theorem ctzIterationCharge_eq : ctzIterationCharge = 13 := by decide

/-- The iteration charge includes the actual low-bit test's two shifts and
comparison, plus ten control and update operations. -/
theorem ctzIterationCharge_includes_test (x e : ℕ) :
    ctzIterationCharge = (ctzLowBitTest x e).steps + 10 := by
  simp [ctzIterationCharge, ctzLowBitTest]

/-- source control words live during the search include the retained input and width, reusable interval,
remaining fuel, midpoint, test temporary, and program point. During count
setup the Newton counter uses four control words; retaining the input and
width accounts for two further words. Ghost cost metadata is excluded. -/
def ctzControlPeak : ℕ := max (4 + 2) 8

@[simp] theorem ctzControlPeak_eq : ctzControlPeak = 8 := by decide

/-- Fuelled bounded-state search. Each iteration charges comparison, midpoint
calculation, two shifts, equality, branch and interval update. -/
def ctzExecuteLoop (x : ℕ) : ℕ → CTZState → ℕ → CTZResult
  | 0, state, steps => ⟨state, 0, steps + 1, ctzControlPeak⟩
  | fuel + 1, state, steps =>
      if state.hi - state.lo ≤ 1 then ⟨state, fuel + 1, steps + 2, ctzControlPeak⟩
      else
        let mid := state.lo + (state.hi - state.lo) / 2
        let test := ctzLowBitTest x mid
        let out := if test.value then
          ctzExecuteLoop x fuel ⟨mid, state.hi⟩ (steps + (test.steps + 10))
        else
          ctzExecuteLoop x fuel ⟨state.lo, mid⟩ (steps + (test.steps + 10))
        { out with peakWords := max (7 + test.temporaryWords) out.peakWords }

/-- Tail-recursive search with a reusable peak accumulator. Accounting fields
are ghost metadata; the interval and fuel are the operational state. -/
def ctzExecuteLoopTail (x : ℕ) : ℕ → CTZState → ℕ → ℕ → CTZResult
  | 0, state, steps, peak => ⟨state, 0, steps + 1, peak⟩
  | fuel + 1, state, steps, peak =>
      if state.hi - state.lo ≤ 1 then ⟨state, fuel + 1, steps + 2, peak⟩
      else
        let mid := state.lo + (state.hi - state.lo) / 2
        let test := ctzLowBitTest x mid
        let nextPeak := max (7 + test.temporaryWords) peak
        if test.value then
          ctzExecuteLoopTail x fuel ⟨mid, state.hi⟩ (steps + (test.steps + 10)) nextPeak
        else
          ctzExecuteLoopTail x fuel ⟨state.lo, mid⟩ (steps + (test.steps + 10)) nextPeak

/-- Accumulating the peak before the recursive call gives the same state and
step count as the original loop, with the supplied initial peak included. -/
theorem ctzExecuteLoopTail_equiv (x fuel : ℕ) (state : CTZState) (steps peak : ℕ) :
    ctzExecuteLoopTail x fuel state steps (max ctzControlPeak peak) =
      { (ctzExecuteLoop x fuel state steps) with peakWords := max (ctzExecuteLoop x fuel state steps).peakWords peak } := by
  induction fuel generalizing state steps peak with
  | zero =>
    simp [ctzExecuteLoopTail, ctzExecuteLoop]
  | succ fuel ih =>
    simp only [ctzExecuteLoopTail, ctzExecuteLoop]
    split
    · simp
    · split
      · simp only [ctzLowBitTest_cost]
        simpa [max_assoc, max_left_comm, max_comm] using
          ih ⟨state.lo + (state.hi - state.lo) / 2, state.hi⟩
            (steps + ((ctzLowBitTest x (state.lo + (state.hi - state.lo) / 2)).steps + 10))
            (max (7 + (ctzLowBitTest x (state.lo + (state.hi - state.lo) / 2)).temporaryWords) peak)
      · simpa [max_assoc, max_left_comm, max_comm] using
          ih ⟨state.lo, state.lo + (state.hi - state.lo) / 2⟩
            (steps + ((ctzLowBitTest x (state.lo + (state.hi - state.lo) / 2)).steps + 10))
            (max (7 + (ctzLowBitTest x (state.lo + (state.hi - state.lo) / 2)).temporaryWords) peak)

@[simp] theorem ctzExecuteLoopTail_initial (x fuel : ℕ) (state : CTZState) (steps : ℕ) :
    ctzExecuteLoopTail x fuel state steps ctzControlPeak = ctzExecuteLoop x fuel state steps := by
  have h := ctzExecuteLoopTail_equiv x fuel state steps 0
  simpa using h

/-- With sufficient binary fuel, the loop finds the valuation and keeps the
upper endpoint within the original bound. -/
theorem ctzExecuteLoop_correct (x fuel : ℕ) (state : CTZState) (steps : ℕ)
    (hx : x ≠ 0) (hlo : state.lo ≤ x.factorization 2)
    (hhi : x.factorization 2 < state.hi)
    (hwidth : state.hi - state.lo ≤ 2 ^ fuel) :
    (ctzExecuteLoop x fuel state steps).state.lo = x.factorization 2 ∧
      (ctzExecuteLoop x fuel state steps).state.hi ≤ state.hi := by
  induction fuel generalizing state steps with
  | zero =>
    simp only [ctzExecuteLoop]
    simp only [pow_zero] at hwidth
    constructor <;> omega
  | succ fuel ih =>
    simp only [ctzExecuteLoop, ctzLowBitTest_value, ← ctzIterationCharge_includes_test]
    by_cases hstop : state.hi - state.lo ≤ 1
    · simp [hstop]
      omega
    · simp only [hstop, ↓reduceIte]
      let mid := state.lo + (state.hi - state.lo) / 2
      have hb := ctz_midpoint_bounds state.lo state.hi (by omega)
      change state.lo < mid ∧ mid < state.hi ∧
        mid - state.lo ≤ (state.hi - state.lo + 1) / 2 ∧
        state.hi - mid ≤ (state.hi - state.lo + 1) / 2 at hb
      have hhalf : (state.hi - state.lo + 1) / 2 ≤ 2 ^ fuel := by
        rw [pow_succ] at hwidth
        omega
      have hinv := ctz_midpoint_invariant x state.lo state.hi hx hlo hhi (by omega)
      change (if lowBitsZero x mid then mid ≤ x.factorization 2 ∧
        x.factorization 2 < state.hi else state.lo ≤ x.factorization 2 ∧
        x.factorization 2 < mid) at hinv
      by_cases hbit : lowBitsZero x mid = true
      · have hv : mid ≤ x.factorization 2 := (by simpa [hbit] using hinv : mid ≤ x.factorization 2 ∧ x.factorization 2 < state.hi).1
        have hr := ih ⟨mid, state.hi⟩ (steps + ctzIterationCharge) hv hhi (by simp; omega)
        simpa [mid, hbit] using hr
      · have hbit' : lowBitsZero x mid = false := Bool.eq_false_iff.mpr hbit
        have hv : x.factorization 2 < mid := (by simpa [hbit'] using hinv : state.lo ≤ x.factorization 2 ∧ x.factorization 2 < mid).2
        have hr := ih ⟨state.lo, mid⟩ (steps + ctzIterationCharge) hlo hv (by simp; omega)
        simp only [mid, hbit', Bool.false_eq_true, ↓reduceIte]
        exact ⟨hr.1, hr.2.trans hb.2.1.le⟩

theorem ctzExecuteLoop_accounting (x fuel : ℕ) (state : CTZState) (steps : ℕ) :
    (ctzExecuteLoop x fuel state steps).chargedSteps ≤ steps + 2 + 13 * fuel ∧
      (ctzExecuteLoop x fuel state steps).peakWords = 8 := by
  induction fuel generalizing state steps with
  | zero => simp [ctzExecuteLoop]
  | succ fuel ih =>
    simp only [ctzExecuteLoop, ctzLowBitTest_value, ← ctzIterationCharge_includes_test]
    split
    · simp
    · split
      · have h := ih ⟨state.lo + (state.hi - state.lo) / 2, state.hi⟩ (steps + ctzIterationCharge)
        constructor <;> simp only [ctzIterationCharge_eq, ctzLowBitTest] at * <;> omega
      · have h := ih ⟨state.lo, state.lo + (state.hi - state.lo) / 2⟩ (steps + ctzIterationCharge)
        constructor <;> simp only [ctzIterationCharge_eq, ctzLowBitTest] at * <;> omega

/-- Every recursive transition preserves ordered endpoints bounded by the
original width. The midpoint used as a shift count is strictly below `w`. -/
theorem ctzExecuteLoop_state_bounds (x fuel w : ℕ) (state : CTZState) (steps : ℕ)
    (horder : state.lo ≤ state.hi) (hwidth : state.hi ≤ w) :
    let out := ctzExecuteLoop x fuel state steps
    out.state.lo ≤ out.state.hi ∧ out.state.hi ≤ w ∧ out.remainingFuel ≤ fuel := by
  induction fuel generalizing state steps with
  | zero => simp [ctzExecuteLoop, horder, hwidth]
  | succ fuel ih =>
    simp only [ctzExecuteLoop, ctzLowBitTest_value, ← ctzIterationCharge_includes_test]
    by_cases hstop : state.hi - state.lo ≤ 1
    · simp [hstop, horder, hwidth]
    · simp only [hstop, ↓reduceIte]
      have hb := ctz_midpoint_bounds state.lo state.hi (by omega)
      dsimp only at hb
      split
      · have ht := ih ⟨state.lo + (state.hi - state.lo) / 2, state.hi⟩
          (steps + ctzIterationCharge) (by simp; omega) (by simpa using hwidth)
        dsimp only at ht ⊢
        omega
      · have ht := ih ⟨state.lo, state.lo + (state.hi - state.lo) / 2⟩
          (steps + ctzIterationCharge) (by simp) (by simp; omega)
        dsimp only at ht ⊢
        omega

/-- Inductive trace predicate for every state visited by the search. It records
bounded control words and a safe shift amount at each nonterminal step. -/
def ctzSafeTrace (x w : ℕ) : ℕ → CTZState → Prop
  | 0, state => state.lo ≤ state.hi ∧ state.hi ≤ w
  | fuel + 1, state =>
      state.lo ≤ state.hi ∧ state.hi ≤ w ∧
      if state.hi - state.lo ≤ 1 then True else
        let mid := state.lo + (state.hi - state.lo) / 2
        mid < w ∧
        if lowBitsZero x mid then ctzSafeTrace x w fuel ⟨mid, state.hi⟩
        else ctzSafeTrace x w fuel ⟨state.lo, mid⟩

theorem ctzSafeTrace_of_bounds (x w fuel : ℕ) (state : CTZState)
    (horder : state.lo ≤ state.hi) (hwidth : state.hi ≤ w) :
    ctzSafeTrace x w fuel state := by
  induction fuel generalizing state with
  | zero => simp [ctzSafeTrace, horder, hwidth]
  | succ fuel ih =>
    simp only [ctzSafeTrace]
    refine ⟨horder, hwidth, ?_⟩
    by_cases hstop : state.hi - state.lo ≤ 1
    · simp [hstop]
    · simp only [hstop, ↓reduceIte]
      have hb := ctz_midpoint_bounds state.lo state.hi (by omega)
      dsimp only at hb
      refine ⟨by omega, ?_⟩
      split
      · apply ih <;> simp_all
        omega
      · apply ih <;> simp_all
        omega

/-- CTZ for an input word below `2^w`. The zero case avoids shifting by the
physical width. The round-count computation and its charge are shared with
the bounded-control Newton model. -/
def ctzExecute (w x : ℕ) : CTZResult :=
  if x = 0 then ⟨⟨w, w⟩, 0, 3, 8⟩
  else
    let count := CoupledNewton.ceilLog₂Control w
    let out := ctzExecuteLoopTail x count.state.completedRounds ⟨0, w⟩ (count.chargedSteps + 4) ctzControlPeak
    { out with peakWords := max (count.peakControlWords + 2) out.peakWords }

theorem ctzExecute_correct (w x : ℕ) (hxw : x < 2 ^ w) :
    (ctzExecute w x).state.lo = ctzBounded w x := by
  by_cases hx : x = 0
  · subst x
    simp [ctzExecute, ctzBounded, lowBitsZero]
  · have hw : x.factorization 2 < w := by
      by_contra hn
      have hdvd : 2 ^ w ∣ x :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hx).mpr (by omega)
      exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hx) hxw) hdvd
    have hpow : w ≤ 2 ^ Nat.clog 2 w := Nat.le_pow_clog Nat.one_lt_two w
    have hcount := (CoupledNewton.ceilLog₂Control_spec w).1
    have hc := ctzExecuteLoop_correct x (Nat.clog 2 w) ⟨0, w⟩
      ((CoupledNewton.ceilLog₂Control w).chargedSteps + 4) hx (by simp) (by simpa using hw)
      (by simpa using hpow)
    simp only [ctzExecute, hx, ↓reduceIte, ctzExecuteLoopTail_initial, hcount]
    rw [ctzBounded_eq_truncatedFactorization]
    simp [hx, min_eq_right hw.le, hc.1]

theorem ctzExecute_steps (w x : ℕ) :
    (ctzExecute w x).chargedSteps ≤ 7 + 17 * Nat.clog 2 w := by
  by_cases hx : x = 0
  · simp [ctzExecute, hx]; omega
  · have hcount := CoupledNewton.ceilLog₂Control_spec w
    have hc := ctzExecuteLoop_accounting x
      (CoupledNewton.ceilLog₂Control w).state.completedRounds ⟨0, w⟩
      ((CoupledNewton.ceilLog₂Control w).chargedSteps + 4)
    simp only [ctzExecute, hx, ↓reduceIte, ctzExecuteLoopTail_initial]
    rw [hcount.1, hcount.2.1] at hc ⊢
    omega


/-- The accounting peak combines the count phase, its retained input and
width, and the search phase. This is a source model, not a host heap bound. -/
theorem ctzExecute_peak (w x : ℕ) : (ctzExecute w x).peakWords ≤ 8 := by
  by_cases hx : x = 0
  · simp [ctzExecute, hx]
  · have hcount := (CoupledNewton.ceilLog₂Control_spec w).2.2.2.2
    have hloop := (ctzExecuteLoop_accounting x
      (CoupledNewton.ceilLog₂Control w).state.completedRounds ⟨0, w⟩
      ((CoupledNewton.ceilLog₂Control w).chargedSteps + 4)).2
    simp only [ctzExecute, hx, ↓reduceIte, ctzExecuteLoopTail_initial]
    rw [hcount, hloop]
    decide

/-- Control arithmetic used by a search transition stays within `w`: the
interval length, its half, and the midpoint are all bounded. -/
theorem ctz_transition_control_bounds (lo hi w : ℕ)
    (horder : lo ≤ hi) (hwidth : hi ≤ w) :
    hi - lo ≤ w ∧ (hi - lo) / 2 ≤ w ∧
      lo + (hi - lo) / 2 ≤ w := by
  omega

/-- Every nonterminal search transition uses a shift below physical width. -/
theorem ctz_midpoint_lt_physical_width (lo hi w : ℕ)
    (hcontinue : ¬ hi ≤ lo + 1) (hwidth : hi ≤ w) :
    lo + (hi - lo) / 2 < w := by
  have h := ctz_midpoint_bounds lo hi (by omega)
  dsimp only at h
  omega

/-- The returned search state and its fuel remain bounded by the input width. -/
theorem ctzExecute_state_bounds (w x : ℕ) :
    (ctzExecute w x).state.lo ≤ (ctzExecute w x).state.hi ∧
      (ctzExecute w x).state.hi ≤ w ∧ (ctzExecute w x).remainingFuel ≤ w := by
  by_cases hx : x = 0
  · simp [ctzExecute, hx]
  · have hc := CoupledNewton.ceilLog₂Control_rounds_le w
    have hb := ctzExecuteLoop_state_bounds x
      (CoupledNewton.ceilLog₂Control w).state.completedRounds w ⟨0, w⟩
      ((CoupledNewton.ceilLog₂Control w).chargedSteps + 4) (by simp) (by simp)
    simp only [ctzExecute, hx, ↓reduceIte, ctzExecuteLoopTail_initial]
    exact ⟨hb.1, hb.2.1, hb.2.2.trans hc⟩

/-- The nonzero execution enters the search with bounded fuel and with a
safe trace: all interval endpoints and shift amounts stay within width. -/
theorem ctzExecute_initial_trace (w x : ℕ) :
    let fuel := (CoupledNewton.ceilLog₂Control w).state.completedRounds
    fuel ≤ w ∧ ctzSafeTrace x w fuel ⟨0, w⟩ := by
  exact ⟨CoupledNewton.ceilLog₂Control_rounds_le w,
    ctzSafeTrace_of_bounds x w _ ⟨0, w⟩ (by simp) (by simp)⟩

/-- The combined source-level contract: under the fixed-width input condition,
execution agrees with the reference, charges at most the stated logarithmic
steps, records a constant phase-composed control peak, and retains bounded
control values. The accounting abstracts from host allocation and from a
machine implementation of its word operations. -/
theorem ctzExecute_contract (w x : ℕ) (hxw : x < 2 ^ w) :
    (ctzExecute w x).state.lo = ctzBounded w x ∧
      (ctzExecute w x).chargedSteps ≤ 7 + 17 * Nat.clog 2 w ∧
      (ctzExecute w x).peakWords ≤ 8 ∧
      (ctzExecute w x).state.lo ≤ (ctzExecute w x).state.hi ∧
      (ctzExecute w x).state.hi ≤ w ∧ (ctzExecute w x).remainingFuel ≤ w := by
  exact ⟨ctzExecute_correct w x hxw, ctzExecute_steps w x, ctzExecute_peak w x,
    ctzExecute_state_bounds w x⟩

/-!
The execution and accounting above describe a fixed abstract source program,
not Lean's allocated records or a concrete processor. The count phase retains
`x` and `w` while the Newton count routine uses its four control slots. After
handoff, the search reuses slots for `lo`, `hi`, remaining fuel, midpoint, a
single shifted data temporary, and the program point. The shift test overwrites
its temporary with the restored word before comparing against the retained
input. The step and peak fields are ghost metadata and are not held in those
slots. This source slot assignment assumes in-place assignment and does not
establish a compiler or RAM realization. In particular, a target must implement
bounded shifts with the proved strict shift-count bound; no shift by `w` is
required on a valid input.
-/

/-- Boundary and representative evaluations of the executable search. -/
example : (ctzExecute 0 0).state.lo = 0 := by decide
example : (ctzExecute 1 0).state.lo = 1 := by decide
example : (ctzExecute 1 1).state.lo = 0 := by decide
example : (ctzExecute 5 1).state.lo = 0 := by decide
example : (ctzExecute 5 8).state.lo = 3 := by decide
example : (ctzExecute 5 16).state.lo = 4 := by decide
example : (ctzExecute 5 31).state.lo = 0 := by decide
example : (ctzExecute 8 128).state.lo = 7 := by decide
example : (ctzExecute 8 255).state.lo = 0 := by decide


end Dyadic.RankOne
