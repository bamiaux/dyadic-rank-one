module

import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Certified coupled scalar Newton iteration

This module isolates the shared scalar iteration used by three candidate
factorization branches. It does not implement a factorization solver.
-/

namespace Dyadic.RankOne
namespace CoupledNewton

abbrev Scalar (w : ℕ) := ZMod (2 ^ w)

/-- The canonical parity bit used to initialize the root register. -/
def initialBit (x : Scalar w) : Scalar w :=
  ((ZMod.val x % 2 : ℕ) : Scalar w)

variable {R : Type} [CommRing R]

/-- Divisibility by the `k`th power of two in a commutative ring. -/
def MultipleOfTwoPow (k : ℕ) (x : R) : Prop :=
  ∃ q, x = (2 : R) ^ k * q

theorem multiple_add {k : ℕ} {x y : R}
    (hx : MultipleOfTwoPow k x) (hy : MultipleOfTwoPow k y) :
    MultipleOfTwoPow k (x + y) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  refine ⟨a + b, ?_⟩
  ring

theorem multiple_neg {k : ℕ} {x : R}
    (hx : MultipleOfTwoPow k x) : MultipleOfTwoPow k (-x) := by
  rcases hx with ⟨a, rfl⟩
  refine ⟨-a, ?_⟩
  ring

theorem multiple_mul_left {k : ℕ} {a x : R}
    (hx : MultipleOfTwoPow k x) : MultipleOfTwoPow k (a * x) := by
  rcases hx with ⟨q, rfl⟩
  refine ⟨a * q, ?_⟩
  ring

theorem multiple_congr {k : ℕ} {x y : R} (h : x = y)
    (hx : MultipleOfTwoPow k x) : MultipleOfTwoPow k y := by
  rcases hx with ⟨q, hq⟩
  exact ⟨q, h ▸ hq⟩

theorem multiple_mul {k : ℕ} {x y : R}
    (hx : MultipleOfTwoPow k x) (hy : MultipleOfTwoPow k y) :
    MultipleOfTwoPow (k + k) (x * y) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  refine ⟨a * b, ?_⟩
  rw [pow_add]
  ring

/-- The quadratic and its formal derivative. -/
def polynomial (A B C t : R) : R := A * t ^ 2 + B * t + C

def derivative (A B t : R) : R := 2 * A * t + B

/-- One coupled Newton update. The derivative in the inverse update is
evaluated at the newly updated root. -/
def step (A B C t u : R) : R × R :=
  let t' := t - u * polynomial A B C t
  (t', u * (2 - u * derivative A B t'))

/-- Deliberately stale-derivative update used only to make the order-sensitive
regression explicit. -/
def stepWithOldDerivative (A B C t u : R) : R × R :=
  let t' := t - u * polynomial A B C t
  (t', u * (2 - u * derivative A B t))

theorem polynomial_shift (A B C t δ : R) :
    polynomial A B C (t + δ) =
      polynomial A B C t + derivative A B t * δ + A * δ ^ 2 := by
  simp [polynomial, derivative]
  ring

/-- If both coupled residuals vanish to precision `2^k`, one update doubles
that precision. The statement is algebraic and remains valid when the power
is already zero in a finite dyadic ring, in particular at width one. -/
theorem step_doubles (A B C t u : R) (k : ℕ)
    (hroot : MultipleOfTwoPow k (polynomial A B C t))
    (hinv : MultipleOfTwoPow k (1 - u * derivative A B t)) :
    MultipleOfTwoPow (k + k) (polynomial A B C (step A B C t u).1) ∧
      MultipleOfTwoPow (k + k)
        (1 - (step A B C t u).2 *
          derivative A B (step A B C t u).1) := by
  let f := polynomial A B C t
  let t' := t - u * f
  let d := derivative A B t
  let d' := derivative A B t'
  let u' := u * (2 - u * d')
  have hf : MultipleOfTwoPow k f := by
    simpa [f] using hroot
  have he : MultipleOfTwoPow k (1 - u * d) := by
    simpa [d] using hinv
  have hd : MultipleOfTwoPow k (d - d') := by
    have hdiff : d - d' = 2 * A * u * f := by
      dsimp [d, d', t', f, derivative, polynomial]
      ring
    rw [hdiff]
    exact multiple_mul_left (a := 2 * A * u) hf
  have he' : MultipleOfTwoPow k (1 - u * d') := by
    have hrewrite : 1 - u * d' = (1 - u * d) + u * (d - d') := by ring
    rw [hrewrite]
    exact multiple_add he (multiple_mul_left hd)
  have hroot' : MultipleOfTwoPow (k + k) (polynomial A B C t') := by
    have hexpand : polynomial A B C t' = f * (1 - u * d) + A * u ^ 2 * f ^ 2 := by
      have hshift := polynomial_shift A B C t (-u * f)
      have harg : t + -u * f = t' := by dsimp [t']; ring
      rw [← harg]
      rw [hshift]
      dsimp [f, d]
      ring
    rw [hexpand]
    apply multiple_add
    · exact multiple_mul hf he
    · have hsq := multiple_mul hf hf
      exact multiple_congr (by ring) <|
        multiple_mul_left (k := k + k) (a := A * u ^ 2) hsq
  have hinv' : MultipleOfTwoPow (k + k) (1 - u' * d') := by
    have hexpand : 1 - u' * d' = (1 - u * d') ^ 2 := by
      dsimp [u']
      ring
    rw [hexpand]
    simpa [pow_two] using multiple_mul he' he'
  have hstep : step A B C t u = (t', u') := by
    simp [step, t', u', f, d']
  rw [hstep]
  exact ⟨by simpa [t'] using hroot', by simpa [u', d'] using hinv'⟩

/-- A ring element is even if it is a multiple of two. -/
def Even (x : R) : Prop := MultipleOfTwoPow 1 x

/-- An odd ring element has the form `1 + 2q`. -/
def Odd (x : R) : Prop := ∃ q, x = 1 + 2 * q

theorem two_dvd_scalar_modulus (w : ℕ) (hwidth : 1 ≤ w) :
    2 ∣ 2 ^ w := by
  cases w with
  | zero => omega
  | succ w =>
      refine ⟨2 ^ w, ?_⟩
      rw [pow_succ]
      ring

/-- The low bit of a scalar divisible by two is zero. -/
theorem val_mod_two_eq_zero_of_even (w : ℕ) (hwidth : 1 ≤ w)
    (x : Scalar w) (hx : Even x) : ZMod.val x % 2 = 0 := by
  rcases hx with ⟨q, hq⟩
  rw [hq, pow_one, ZMod.val_mul]
  have hdiv := two_dvd_scalar_modulus w hwidth
  rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mul_mod]
  simp only [ZMod.val_ofNat]
  rw [Nat.mod_mod_of_dvd 2 hdiv]
  simp

/-- The low bit of an odd scalar is one. -/
theorem val_mod_two_eq_one_of_odd (w : ℕ) (hwidth : 1 ≤ w)
    (x : Scalar w) (hx : Odd x) : ZMod.val x % 2 = 1 := by
  rcases hx with ⟨q, rfl⟩
  rw [ZMod.val_add]
  have hdiv := two_dvd_scalar_modulus w hwidth
  rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod]
  have hvalOne : ZMod.val (1 : Scalar w) = 1 := by
    cases w with
    | zero => omega
    | succ w =>
        rw [ZMod.val_one_eq_one_mod]
        rw [pow_succ]
        apply Nat.mod_eq_of_lt
        have hp : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by omega)
        omega
  rw [hvalOne]
  have heven : ZMod.val ((2 : Scalar w) * q) % 2 = 0 :=
    val_mod_two_eq_zero_of_even w hwidth _ ⟨q, by ring⟩
  rw [heven]

theorem initialBit_eq_zero_of_even (w : ℕ) (hwidth : 1 ≤ w)
    (x : Scalar w) (hx : Even x) : initialBit x = 0 := by
  simp [initialBit, val_mod_two_eq_zero_of_even w hwidth x hx]

theorem initialBit_eq_one_of_odd (w : ℕ) (hwidth : 1 ≤ w)
    (x : Scalar w) (hx : Odd x) : initialBit x = 1 := by
  simp [initialBit, val_mod_two_eq_one_of_odd w hwidth x hx]

/-- An odd linear coefficient makes the initial inverse residual even. -/
theorem initial_inverse_residual_even (A B t : R) (hB : Odd B) :
    Even (1 - 1 * derivative A B t) := by
  rcases hB with ⟨q, hq⟩
  refine ⟨-(A * t + q), ?_⟩
  rw [pow_one, hq]
  simp [derivative]
  ring

/-- The high-level mathematical iteration, used as an independent
specification for the first-order term below. -/
def rounds (A B C : R) : ℕ → R × R → R × R
  | 0, state => state
  | n + 1, state => rounds A B C n (step A B C state.1 state.2)

def roundsWithOldDerivative (A B C : R) : ℕ → R × R → R × R
  | 0, state => state
  | n + 1, state =>
      roundsWithOldDerivative A B C n
        (stepWithOldDerivative A B C state.1 state.2)

theorem rounds_precision (A B C : R) (n k : ℕ)
    (state : R × R)
    (hroot : MultipleOfTwoPow k (polynomial A B C state.1))
    (hinv : MultipleOfTwoPow k
      (1 - state.2 * derivative A B state.1)) :
    MultipleOfTwoPow (k * 2 ^ n)
      (polynomial A B C (rounds A B C n state).1) ∧
      MultipleOfTwoPow (k * 2 ^ n)
        (1 - (rounds A B C n state).2 *
          derivative A B (rounds A B C n state).1) := by
  induction n generalizing k state with
  | zero => simpa [rounds] using And.intro hroot hinv
  | succ n ih =>
      have hnext := step_doubles A B C state.1 state.2 k hroot hinv
      have hmore := ih (k + k) (step A B C state.1 state.2)
        hnext.1 hnext.2
      have hpow : (k + k) * 2 ^ n = k * 2 ^ (n + 1) := by
        rw [pow_succ]
        ring
      simpa [rounds, hpow] using hmore

theorem rounds_double_precision (A B C : R) (n : ℕ)
    (state : R × R)
    (hroot : MultipleOfTwoPow 1 (polynomial A B C state.1))
    (hinv : MultipleOfTwoPow 1
      (1 - state.2 * derivative A B state.1)) :
    MultipleOfTwoPow (2 ^ n) (polynomial A B C (rounds A B C n state).1) ∧
      MultipleOfTwoPow (2 ^ n)
        (1 - (rounds A B C n state).2 *
          derivative A B (rounds A B C n state).1) := by
  simpa using rounds_precision A B C n 1 state hroot hinv

/-- The power of two equal to the ring characteristic vanishes. -/
theorem dyadic_pow_width_zero (w : ℕ) :
    (2 : Scalar w) ^ w = 0 := by
  change ((2 : ℕ) : ZMod (2 ^ w)) ^ w = 0
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self (2 ^ w)

theorem multiple_zero_of_width (w k : ℕ) (hkw : w ≤ k)
    (x : Scalar w) (hx : CoupledNewton.MultipleOfTwoPow k x) : x = 0 := by
  rcases hx with ⟨q, hq⟩
  rw [hq]
  have hpow : (2 : Scalar w) ^ k = 0 := by
    rw [← Nat.add_sub_of_le hkw, pow_add, dyadic_pow_width_zero]
    simp
  simp [hpow]

/-- After `ceil(log₂ w)` updates, both coupled residuals vanish in
`ℤ/(2^w)`. The hypotheses encode a compatible initial root bit and the
initial inverse supplied by odd `B`. -/
theorem rounds_exact (w : ℕ) (_hwidth : 1 ≤ w)
    (A B C t₀ : Scalar w) (hB : Odd B)
    (hcompatible : Even (polynomial A B C t₀)) :
    let result := rounds A B C (Nat.clog 2 w) (t₀, 1)
    polynomial A B C result.1 = 0 ∧
      1 - result.2 * derivative A B result.1 = 0 := by
  let result := rounds A B C (Nat.clog 2 w) (t₀, 1)
  have hprecision := rounds_double_precision A B C (Nat.clog 2 w)
    (t₀, 1) hcompatible (initial_inverse_residual_even A B t₀ hB)
  have hwidthPrecision : w ≤ 2 ^ Nat.clog 2 w :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp le_rfl
  constructor
  · exact multiple_zero_of_width w (2 ^ Nat.clog 2 w) hwidthPrecision
      (polynomial A B C result.1) (by simpa [result] using hprecision.1)
  · exact multiple_zero_of_width w (2 ^ Nat.clog 2 w) hwidthPrecision
      (1 - result.2 * derivative A B result.1)
      (by simpa [result] using hprecision.2)

/-- The odd-cross quadratic application: whenever the low input bit is a
compatible root bit, the coupled iteration returns a root and inverse for the
quadratic with odd linear coefficient. -/
theorem oddCross_quadratic_application (w : ℕ) (hwidth : 1 ≤ w)
    (A B C : Scalar w) (hB : Odd B)
    (hcompatible : Even (polynomial A B C
      (initialBit C))) :
    let result := rounds A B C (Nat.clog 2 w)
      (initialBit C, 1)
    polynomial A B C result.1 = 0 ∧
      1 - result.2 * derivative A B result.1 = 0 := by
  exact rounds_exact w hwidth A B C
    (initialBit C) hB hcompatible

/-- Inverting an odd scalar is the linear case `A=0, B=a, C=-1`.
The initial root bit is one and the initial residual is even. -/
theorem odd_inverse_application (w : ℕ) (hwidth : 1 ≤ w)
    (a : Scalar w) (ha : Odd a) :
    let result := rounds 0 a (-1) (Nat.clog 2 w) (1, 1)
    a * result.1 = 1 ∧ 1 - result.2 * a = 0 := by
  have hcompatible : Even (polynomial (0 : Scalar w) a (-1) 1) := by
    rcases ha with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [pow_one]
    simp [polynomial, hq]
  let result := rounds 0 a (-1) (Nat.clog 2 w) (1, 1)
  have hresult : polynomial 0 a (-1) result.1 = 0 ∧
      1 - result.2 * derivative 0 a result.1 = 0 := by
    simpa [result] using rounds_exact w hwidth 0 a (-1) 1 ha hcompatible
  constructor
  · have hpoly : a * result.1 + (-1) = 0 := by
      simpa [polynomial] using hresult.1
    calc
      a * result.1 = (a * result.1 + (-1)) + 1 := by ring
      _ = 1 := by rw [hpoly]; simp
  · simpa [derivative] using hresult.2

/-- Formal-square solving is the quadratic case `t²+t-q`; for even `q`,
zero is a compatible initial root bit. -/
theorem formalSquare_application (w : ℕ) (hwidth : 1 ≤ w)
    (q : Scalar w) (hq : Even q) :
    let result := rounds 1 1 (-q) (Nat.clog 2 w) (0, 1)
    result.1 ^ 2 + result.1 - q = 0 ∧
      1 - result.2 * (2 * result.1 + 1) = 0 := by
  have hcompatible : Even (polynomial (1 : Scalar w) 1 (-q) 0) := by
    rcases hq with ⟨r, hr⟩
    refine ⟨-r, ?_⟩
    rw [pow_one]
    simp [polynomial, hr]
  let result := rounds 1 1 (-q) (Nat.clog 2 w) (0, 1)
  have hresult : polynomial 1 1 (-q) result.1 = 0 ∧
      1 - result.2 * derivative 1 1 result.1 = 0 := by
    simpa [result] using rounds_exact w hwidth 1 1 (-q) 0
      ⟨0, by ring⟩ hcompatible
  constructor
  · calc
      result.1 ^ 2 + result.1 - q = polynomial 1 1 (-q) result.1 := by
        simp [polynomial]
        ring
      _ = 0 := hresult.1
  · have hderivative : derivative 1 1 result.1 = 2 * result.1 + 1 := by
      simp [derivative]
    rw [← hderivative]
    exact hresult.2

/-- The six statically bounded scalar registers of the executable term. -/
inductive Register where
  | a | b | c | t | u | residual
  deriving DecidableEq, Repr

/-- A fixed scalar register file; it has no heap or input-sized storage. -/
structure RegisterFile (w : ℕ) where
  a : Scalar w
  b : Scalar w
  c : Scalar w
  t : Scalar w
  u : Scalar w
  residual : Scalar w

def RegisterFile.read (s : RegisterFile w) : Register → Scalar w
  | .a => s.a
  | .b => s.b
  | .c => s.c
  | .t => s.t
  | .u => s.u
  | .residual => s.residual

def RegisterFile.write (s : RegisterFile w) :
    Register → Scalar w → RegisterFile w
  | .a, x => { s with a := x }
  | .b, x => { s with b := x }
  | .c, x => { s with c := x }
  | .t, x => { s with t := x }
  | .u, x => { s with u := x }
  | .residual, x => { s with residual := x }

/-- First-order scalar expressions. Variable references use the bounded
six-register enum, and each expression is evaluated strictly from left to
right. -/
inductive ScalarExpr where
  | register (r : Register)
  | literal (n : ℕ)
  | lowBit (x : ScalarExpr)
  | add (x y : ScalarExpr)
  | sub (x y : ScalarExpr)
  | mul (x y : ScalarExpr)
  deriving Repr, DecidableEq

def ScalarExpr.denote (w : ℕ) (s : RegisterFile w) : ScalarExpr → Scalar w
  | .register r => s.read r
  | .literal n => n
  | .lowBit x => (ZMod.val (x.denote w s) % 2 : ℕ)
  | .add x y => x.denote w s + y.denote w s
  | .sub x y => x.denote w s - y.denote w s
  | .mul x y => x.denote w s * y.denote w s

/-- Source-level primitive operations performed by an expression. -/
def ScalarExpr.cost : ScalarExpr → ℕ
  | .register _ => 1
  | .literal _ => 1
  | .lowBit x => x.cost + 1
  | .add x y | .sub x y | .mul x y => x.cost + y.cost + 1

/-- Extra scalar slots needed to evaluate an expression strictly. -/
def ScalarExpr.peak : ScalarExpr → ℕ
  | .register _ => 1
  | .literal _ => 1
  | .lowBit x => x.peak
  | .add x y | .sub x y | .mul x y =>
      max x.peak (max (1 + y.peak) 2)

/-- The evaluated scalar, primitive step count, and extra live scalar slots. -/
structure ExprResult (w : ℕ) where
  value : Scalar w
  steps : ℕ
  temporaries : ℕ

def evaluateExpr (w : ℕ) (s : RegisterFile w) : ScalarExpr → ExprResult w
  | .register r => ⟨s.read r, 1, 1⟩
  | .literal n => ⟨n, 1, 1⟩
  | .lowBit x =>
      let a := evaluateExpr w s x
      ⟨((ZMod.val a.value % 2 : ℕ) : Scalar w),
        a.steps + 1, a.temporaries⟩
  | .add x y =>
      let a := evaluateExpr w s x
      let b := evaluateExpr w s y
      ⟨a.value + b.value, a.steps + b.steps + 1,
        max a.temporaries (max (1 + b.temporaries) 2)⟩
  | .sub x y =>
      let a := evaluateExpr w s x
      let b := evaluateExpr w s y
      ⟨a.value - b.value, a.steps + b.steps + 1,
        max a.temporaries (max (1 + b.temporaries) 2)⟩
  | .mul x y =>
      let a := evaluateExpr w s x
      let b := evaluateExpr w s y
      ⟨a.value * b.value, a.steps + b.steps + 1,
        max a.temporaries (max (1 + b.temporaries) 2)⟩

theorem evaluateExpr_value (w : ℕ) (s : RegisterFile w) (e : ScalarExpr) :
    (evaluateExpr w s e).value = e.denote w s := by
  induction e <;> simp [evaluateExpr, ScalarExpr.denote, *]

theorem evaluateExpr_steps (w : ℕ) (s : RegisterFile w) (e : ScalarExpr) :
    (evaluateExpr w s e).steps = e.cost := by
  induction e <;> simp [evaluateExpr, ScalarExpr.cost, *]

theorem evaluateExpr_peak (w : ℕ) (s : RegisterFile w) (e : ScalarExpr) :
    (evaluateExpr w s e).temporaries = e.peak := by
  induction e <;> simp [evaluateExpr, ScalarExpr.peak, *]

/-- One strict assignment instruction. The seven extra charged steps are one
assignment and six scalar tuple-field moves in the fixed register file. -/
structure Instruction where
  destination : Register
  expression : ScalarExpr
  deriving Repr, DecidableEq

def Instruction.cost (i : Instruction) : ℕ := i.expression.cost + 7

structure InstructionResult (w : ℕ) where
  state : RegisterFile w
  /-- Charged-step total, carried as accounting metadata. -/
  steps : ℕ
  /-- Expression peak, carried as accounting metadata. -/
  temporaries : ℕ

def executeInstruction (w : ℕ) (s : RegisterFile w) (i : Instruction) :
    InstructionResult w :=
  let e := evaluateExpr w s i.expression
  ⟨s.write i.destination e.value, e.steps + 7, e.temporaries⟩

theorem executeInstruction_correct (w : ℕ) (s : RegisterFile w)
    (i : Instruction) :
    (executeInstruction w s i).state =
      s.write i.destination (i.expression.denote w s) := by
  simp [executeInstruction, evaluateExpr_value]

theorem executeInstruction_steps (w : ℕ) (s : RegisterFile w)
    (i : Instruction) :
    (executeInstruction w s i).steps = i.cost := by
  simp [executeInstruction, Instruction.cost, evaluateExpr_steps]

theorem executeInstruction_peak (w : ℕ) (s : RegisterFile w)
    (i : Instruction) :
    (executeInstruction w s i).temporaries = i.expression.peak := by
  simp [executeInstruction, evaluateExpr_peak]

/-- The fixed body of the counted Newton loop. -/
structure RoundTerm where
  calculateResidual : Instruction
  updateRoot : Instruction
  updateInverse : Instruction
  deriving Repr, DecidableEq

def RoundTerm.cost (r : RoundTerm) : ℕ :=
  r.calculateResidual.cost + r.updateRoot.cost + r.updateInverse.cost

def RoundTerm.peak (r : RoundTerm) : ℕ :=
  max r.calculateResidual.expression.peak
    (max r.updateRoot.expression.peak r.updateInverse.expression.peak)

structure RoundResult (w : ℕ) where
  state : RegisterFile w
  /-- Charged-step total, carried as accounting metadata. -/
  steps : ℕ
  /-- Expression peak, carried as accounting metadata. -/
  temporaries : ℕ

def executeRound (w : ℕ) (s : RegisterFile w) (r : RoundTerm) : RoundResult w :=
  let f := executeInstruction w s r.calculateResidual
  let t := executeInstruction w f.state r.updateRoot
  let u := executeInstruction w t.state r.updateInverse
  ⟨u.state, f.steps + t.steps + u.steps,
    max f.temporaries (max t.temporaries u.temporaries)⟩

theorem executeRound_steps (w : ℕ) (s : RegisterFile w) (r : RoundTerm) :
    (executeRound w s r).steps = r.cost := by
  simp [executeRound, RoundTerm.cost, executeInstruction_steps]

theorem executeRound_peak (w : ℕ) (s : RegisterFile w) (r : RoundTerm) :
    (executeRound w s r).temporaries = r.peak := by
  simp [executeRound, RoundTerm.peak, executeInstruction_peak]

/-- A bounded-control expression for the number of Newton rounds. -/
inductive ControlExpr where
  | ceilLog₂Width
  deriving Repr, DecidableEq

/-- The reusable state of the round-count loop. Each natural is one bounded
control word in the abstract model. -/
structure CountControlState where
  remainingWidth : ℕ
  completedRounds : ℕ
  deriving Repr, DecidableEq

/-- The step total is ghost accounting metadata; it is not loop state. -/
structure CountControlResult where
  state : CountControlState
  remainingFuel : ℕ
  chargedSteps : ℕ
  /-- Three reusable control words plus one program-counter word. -/
  peakControlWords : ℕ
  deriving Repr, DecidableEq

/-- Structurally iterative halving with a reusable fuel/current-width/round
triple plus a program counter. The separate cost and peak fields are
accounting metadata. Four steps are charged per halving and one final branch. -/
def ceilLog₂ControlAux : ℕ → CountControlState → ℕ → CountControlResult
  | 0, state, chargedSteps => ⟨state, 0, chargedSteps + 1, 4⟩
  | fuel + 1, ⟨0, rounds⟩, chargedSteps =>
      ⟨⟨0, rounds⟩, fuel + 1, chargedSteps + 1, 4⟩
  | fuel + 1, ⟨1, rounds⟩, chargedSteps =>
      ⟨⟨1, rounds⟩, fuel + 1, chargedSteps + 1, 4⟩
  | fuel + 1, ⟨n + 2, rounds⟩, chargedSteps =>
      ceilLog₂ControlAux fuel
        ⟨(n + 3) / 2, rounds + 1⟩
        (chargedSteps + 4)

def ceilLog₂Control (w : ℕ) : CountControlResult :=
  ceilLog₂ControlAux w ⟨w, 0⟩ 0

theorem ceilLog₂ControlAux_spec (fuel width rounds chargedSteps : ℕ)
    (hwidth : width ≤ fuel) :
    let result := ceilLog₂ControlAux fuel ⟨width, rounds⟩ chargedSteps
    result.state.completedRounds =
        rounds + Nat.clog 2 width ∧
      result.chargedSteps = chargedSteps + 1 +
        4 * Nat.clog 2 width ∧
      result.remainingFuel + Nat.clog 2 width = fuel ∧
      result.state.remainingWidth ≤ 1 ∧
      result.peakControlWords = 4 := by
  induction fuel generalizing width rounds chargedSteps with
  | zero =>
      have : width = 0 := by omega
      subst width
      simp [ceilLog₂ControlAux]
  | succ fuel ih =>
      cases width with
      | zero => simp [ceilLog₂ControlAux]
      | succ width =>
          cases width with
          | zero => simp [ceilLog₂ControlAux]
          | succ n =>
              have hw' : (n + 3) / 2 ≤ fuel := by omega
              have ih' := ih ((n + 3) / 2) (rounds + 1)
                (chargedSteps + 4) hw'
              have hclog := Nat.clog_of_two_le Nat.one_lt_two
                (by omega : 2 ≤ n + 2)
              have harg : ((n + 2 + 2 - 1) / 2) = (n + 3) / 2 := by omega
              rw [harg] at hclog
              rcases ih' with ⟨hr, hs, hf, hw, hp⟩
              simp only [ceilLog₂ControlAux, hclog]
              refine ⟨?_, ?_, ?_, hw, hp⟩
              · rw [hr]
                omega
              · rw [hs]
                omega
              · omega

theorem ceilLog₂Control_spec (w : ℕ) :
    (ceilLog₂Control w).state.completedRounds = Nat.clog 2 w ∧
      (ceilLog₂Control w).chargedSteps = 1 + 4 * Nat.clog 2 w ∧
      (ceilLog₂Control w).remainingFuel + Nat.clog 2 w = w ∧
      (ceilLog₂Control w).state.remainingWidth ≤ 1 ∧
      (ceilLog₂Control w).peakControlWords = 4 := by
  simpa [ceilLog₂Control] using
    (ceilLog₂ControlAux_spec w w 0 0 le_rfl)

theorem ceilLog₂Control_rounds_le (w : ℕ) :
    (ceilLog₂Control w).state.completedRounds ≤ w := by
  rcases ceilLog₂Control_spec w with ⟨hr, -, hfuel, -, -⟩
  omega

theorem ceilLog₂Control_state_le (w : ℕ) :
    (ceilLog₂Control w).remainingFuel ≤ w ∧
      (ceilLog₂Control w).state.remainingWidth ≤ w ∧
      (ceilLog₂Control w).state.completedRounds ≤ w := by
  have h := ceilLog₂Control_spec w
  rcases h with ⟨hr, -, hf, hw, -⟩
  have hrounds : (ceilLog₂Control w).state.completedRounds ≤ w := by omega
  have hfuel : (ceilLog₂Control w).remainingFuel ≤ w := by omega
  have hwidth : (ceilLog₂Control w).state.remainingWidth ≤ w := by
    by_cases hwzero : w = 0
    · subst w
      simp [ceilLog₂Control, ceilLog₂ControlAux]
    · omega
  exact ⟨hfuel, hwidth, hrounds⟩

def ControlExpr.evaluate (w : ℕ) : ControlExpr → CountControlResult
  | .ceilLog₂Width => ceilLog₂Control w

structure CountedLoopTerm where
  count : ControlExpr
  body : RoundTerm
  deriving Repr, DecidableEq

/-- The complete, fixed first-order term. It initializes the low input bit
and inverse, executes a counted loop, then returns the two shared scalars. -/
structure Term where
  initializeRoot : Instruction
  initializeInverse : Instruction
  loop : CountedLoopTerm
  deriving Repr, DecidableEq

def coupledNewtonRootInit : Instruction :=
  ⟨.t, .lowBit (.register .c)⟩

def coupledNewtonInverseInit : Instruction :=
  ⟨.u, .literal 1⟩

def coupledNewtonRound : RoundTerm :=
  let a := ScalarExpr.register .a
  let b := ScalarExpr.register .b
  let c := ScalarExpr.register .c
  let t := ScalarExpr.register .t
  let u := ScalarExpr.register .u
  let residual := ScalarExpr.register .residual
  let two := ScalarExpr.literal 2
  {
    calculateResidual := ⟨.residual,
      .add (.add (.mul (.mul a t) t) (.mul b t)) c⟩
    updateRoot := ⟨.t, .sub t (.mul u residual)⟩
    updateInverse := ⟨.u,
      .mul u (.sub two (.mul u (.add (.mul (.mul two a) t) b)))⟩
  }

def coupledNewtonTerm : Term := {
  initializeRoot := coupledNewtonRootInit
  initializeInverse := coupledNewtonInverseInit
  loop := { count := .ceilLog₂Width, body := coupledNewtonRound }
}

def expectedRoundState (s : RegisterFile w) : RegisterFile w :=
  let result := step s.a s.b s.c s.t s.u
  { s with
    residual := polynomial s.a s.b s.c s.t
    t := result.1
    u := result.2 }

theorem executeRound_coupled (w : ℕ) (s : RegisterFile w) :
    (executeRound w s coupledNewtonTerm.loop.body).state = expectedRoundState s := by
  change (executeRound w s coupledNewtonRound).state = expectedRoundState s
  cases s
  simp only [executeRound, executeInstruction_correct]
  simp [coupledNewtonRound, expectedRoundState, ScalarExpr.denote,
    RegisterFile.read, RegisterFile.write, step, polynomial, derivative,
    pow_two]
  ring_nf
  simp

structure LoopResult (w : ℕ) where
  state : RegisterFile w
  /-- Charged-step total, carried only as accounting metadata. -/
  steps : ℕ
  /-- Peak expression and loop-control slots, carried as accounting metadata. -/
  temporaries : ℕ

/-- Tail-recursive loop control. The remaining-iteration counter is reused;
step totals and peak slots are accounting annotations, not target state. -/
def executeLoopAux (w : ℕ) (body : RoundTerm) :
    ℕ → RegisterFile w → ℕ → ℕ → LoopResult w
  | 0, s, chargedSteps, peakSlots =>
      ⟨s, chargedSteps + 1, max peakSlots 2⟩
  | n + 1, s, chargedSteps, peakSlots =>
      let r := executeRound w s body
      executeLoopAux w body n r.state (chargedSteps + r.steps + 2)
        (max peakSlots (r.temporaries + 2))

def executeLoop (w : ℕ) (body : RoundTerm) (n : ℕ)
    (s : RegisterFile w) : LoopResult w :=
  executeLoopAux w body n s 0 0

theorem executeLoopAux_coupled (w n : ℕ) (s : RegisterFile w)
    (chargedSteps peakSlots : ℕ) :
    let result := executeLoopAux w coupledNewtonRound n s chargedSteps peakSlots
    result.state.a = s.a ∧ result.state.b = s.b ∧ result.state.c = s.c ∧
      (result.state.t, result.state.u) =
        rounds s.a s.b s.c n (s.t, s.u) := by
  induction n generalizing s chargedSteps peakSlots with
  | zero => simp [executeLoopAux, rounds]
  | succ n ih =>
      let first := executeRound w s coupledNewtonTerm.loop.body
      have hfirst := executeRound_coupled w s
      have htail := ih first.state (chargedSteps + first.steps + 2)
        (max peakSlots (first.temporaries + 2))
      have ha : first.state.a = s.a := by simp [first, hfirst, expectedRoundState]
      have hb : first.state.b = s.b := by simp [first, hfirst, expectedRoundState]
      have hc : first.state.c = s.c := by simp [first, hfirst, expectedRoundState]
      have ht : first.state.t = (step s.a s.b s.c s.t s.u).1 := by
        simp [first, hfirst, expectedRoundState]
      have hu : first.state.u = (step s.a s.b s.c s.t s.u).2 := by
        simp [first, hfirst, expectedRoundState]
      rcases htail with ⟨hA, hB, hC, hTU⟩
      simp only [executeLoopAux, rounds]
      refine ⟨hA.trans ha, hB.trans hb, hC.trans hc, ?_⟩
      rw [ha, hb, hc, ht, hu] at hTU
      exact hTU

theorem executeLoop_coupled (w n : ℕ) (s : RegisterFile w) :
    let result := executeLoop w coupledNewtonRound n s
    result.state.a = s.a ∧ result.state.b = s.b ∧ result.state.c = s.c ∧
      (result.state.t, result.state.u) =
        rounds s.a s.b s.c n (s.t, s.u) := by
  simpa [executeLoop] using
    (executeLoopAux_coupled w n s 0 0)

theorem coupledNewtonRound_cost : coupledNewtonRound.cost = 50 := by
  norm_num [coupledNewtonRound, RoundTerm.cost,
    Instruction.cost, ScalarExpr.cost]

theorem coupledNewtonRound_peak : coupledNewtonRound.peak = 5 := by
  norm_num [coupledNewtonRound, RoundTerm.peak,
    ScalarExpr.peak]

@[simp] theorem coupledNewtonRootInit_cost :
    coupledNewtonRootInit.cost = 9 := by
  norm_num [coupledNewtonRootInit, Instruction.cost, ScalarExpr.cost]

@[simp] theorem coupledNewtonInverseInit_cost :
    coupledNewtonInverseInit.cost = 8 := by
  norm_num [coupledNewtonInverseInit, Instruction.cost, ScalarExpr.cost]

@[simp] theorem coupledNewtonRootInit_peak :
    coupledNewtonRootInit.expression.peak = 1 := by
  norm_num [coupledNewtonRootInit, ScalarExpr.peak]

@[simp] theorem coupledNewtonInverseInit_peak :
    coupledNewtonInverseInit.expression.peak = 1 := by
  norm_num [coupledNewtonInverseInit, ScalarExpr.peak]

theorem executeLoopAux_steps (w n : ℕ) (s : RegisterFile w)
    (chargedSteps peakSlots : ℕ) :
    (executeLoopAux w coupledNewtonRound n s chargedSteps peakSlots).steps =
      chargedSteps + 52 * n + 1 := by
  induction n generalizing s chargedSteps peakSlots with
  | zero => simp [executeLoopAux]
  | succ n ih =>
      simp only [executeLoopAux, executeRound_steps, coupledNewtonRound_cost]
      rw [ih]
      omega

theorem executeLoop_steps (w n : ℕ) (s : RegisterFile w) :
    (executeLoop w coupledNewtonRound n s).steps = 52 * n + 1 := by
  simpa [executeLoop] using (executeLoopAux_steps w n s 0 0)

theorem executeLoopAux_peak_le (w n : ℕ) (s : RegisterFile w)
    (chargedSteps peakSlots : ℕ) (hpeak : peakSlots ≤ 7) :
    (executeLoopAux w coupledNewtonRound n s chargedSteps peakSlots).temporaries ≤
      7 := by
  induction n generalizing s chargedSteps peakSlots with
  | zero => simp [executeLoopAux]; omega
  | succ n ih =>
      simp only [executeLoopAux, executeRound_peak, coupledNewtonRound_peak]
      exact ih _ _ _ (by omega)

theorem executeLoop_peak_le (w n : ℕ) (s : RegisterFile w) :
    (executeLoop w coupledNewtonRound n s).temporaries ≤ 7 := by
  simpa [executeLoop] using
    (executeLoopAux_peak_le w n s 0 0 (by omega))

structure ExecutionResult (w : ℕ) where
  output : Scalar w × Scalar w
  steps : ℕ
  /-- Peak slots in the abstract reusable-state source model. -/
  peakLiveScalars : ℕ

structure InitializationResult (w : ℕ) where
  state : RegisterFile w
  /-- Charged-step total, carried as accounting metadata. -/
  steps : ℕ
  /-- Expression peak, carried as accounting metadata. -/
  temporaries : ℕ

def initializeByInstructions (w : ℕ) (A B C : Scalar w)
    (root inverse : Instruction) : InitializationResult w :=
  let initial : RegisterFile w := ⟨A, B, C, 0, 0, 0⟩
  let rootResult := executeInstruction w initial root
  let inverseResult := executeInstruction w rootResult.state inverse
  ⟨inverseResult.state, rootResult.steps + inverseResult.steps,
    max rootResult.temporaries inverseResult.temporaries⟩

def initializeRegisters (w : ℕ) (A B C : Scalar w) : InitializationResult w :=
  initializeByInstructions w A B C coupledNewtonRootInit coupledNewtonInverseInit

theorem initializeRegisters_state (w : ℕ) (A B C : Scalar w) :
    (initializeRegisters w A B C).state =
      ⟨A, B, C, (ZMod.val C % 2 : ℕ), 1, 0⟩ := by
  simp [initializeRegisters, initializeByInstructions,
    executeInstruction_correct, coupledNewtonRootInit,
    coupledNewtonInverseInit, ScalarExpr.denote, RegisterFile.read,
    RegisterFile.write]

theorem initializeRegisters_steps (w : ℕ) (A B C : Scalar w) :
    (initializeRegisters w A B C).steps = 17 := by
  simp [initializeRegisters, initializeByInstructions,
    executeInstruction_steps, Instruction.cost,
    ScalarExpr.cost, coupledNewtonRootInit, coupledNewtonInverseInit]

theorem initializeRegisters_peak (w : ℕ) (A B C : Scalar w) :
    (initializeRegisters w A B C).temporaries ≤ 1 := by
  simp [initializeRegisters, initializeByInstructions,
    executeInstruction_peak, ScalarExpr.peak,
    coupledNewtonRootInit, coupledNewtonInverseInit]

/-- Evaluate a first-order term and count its primitive operations from the
same strict execution. The interpreter accepts only the bounded AST above;
its scalar state is a fixed six-field tuple. -/
def executeTerm (w : ℕ) (A B C : Scalar w) (program : Term) :
    ExecutionResult w :=
  let init := initializeByInstructions w A B C
    program.initializeRoot program.initializeInverse
  let count := program.loop.count.evaluate w
  let rounds := count.state.completedRounds
  let body := executeLoop w program.loop.body rounds init.state
  ⟨(body.state.read .t, body.state.read .u),
    6 + init.steps + count.chargedSteps + body.steps + 3,
    6 + max 2 (max init.temporaries (max count.peakControlWords
      (max body.temporaries 3)))⟩

/-- Execute the fixed coupled Newton term. -/
def executeComponents (w : ℕ) (A B C : Scalar w) : ExecutionResult w :=
  let init := initializeRegisters w A B C
  let count := ceilLog₂Control w
  let rounds := count.state.completedRounds
  let body := executeLoop w coupledNewtonRound rounds init.state
  ⟨(body.state.read .t, body.state.read .u),
    6 + init.steps + count.chargedSteps + body.steps + 3,
    6 + max 2 (max init.temporaries (max count.peakControlWords
      (max body.temporaries 3)))⟩

def execute (w : ℕ) (A B C : Scalar w) : ExecutionResult w :=
  executeTerm w A B C coupledNewtonTerm

theorem executeTerm_coupledNewton_eq_components (w : ℕ) (A B C : Scalar w) :
    executeTerm w A B C coupledNewtonTerm = executeComponents w A B C := by
  rfl

theorem execute_eq_components (w : ℕ) (A B C : Scalar w) :
    execute w A B C = executeComponents w A B C :=
  executeTerm_coupledNewton_eq_components w A B C

theorem execute_steps (w : ℕ) (A B C : Scalar w) :
    (execute w A B C).steps = 28 + 56 * Nat.clog 2 w := by
  rw [execute_eq_components]
  dsimp [executeComponents]
  have hcount := ceilLog₂Control_spec w
  rw [initializeRegisters_steps, hcount.1, hcount.2.1,
    executeLoop_steps]
  omega

theorem execute_peak_le (w : ℕ) (A B C : Scalar w) :
    (execute w A B C).peakLiveScalars ≤ 13 := by
  rw [execute_eq_components]
  dsimp [executeComponents]
  have hcount := ceilLog₂Control_spec w
  rw [hcount.1, hcount.2.2.2.2]
  change 6 + max 2 (max (initializeRegisters w A B C).temporaries
    (max 4 (max (executeLoop w coupledNewtonRound (Nat.clog 2 w)
      (initializeRegisters w A B C).state).temporaries 3))) ≤ 13
  have hinit := initializeRegisters_peak w A B C
  have hloop := executeLoop_peak_le w (Nat.clog 2 w)
    (initializeRegisters w A B C).state
  omega

theorem execute_correct (w : ℕ) (A B C : Scalar w) :
    (execute w A B C).output =
      rounds A B C (Nat.clog 2 w)
        (initialBit C, 1) := by
  rw [execute_eq_components]
  dsimp [executeComponents]
  rw [(ceilLog₂Control_spec w).1]
  rw [initializeRegisters_state]
  have hloops := executeLoop_coupled w (Nat.clog 2 w)
    (initializeRegisters w A B C).state
  rw [initializeRegisters_state] at hloops
  rcases hloops with ⟨-, -, -, htu⟩
  simpa [RegisterFile.read, initialBit] using htu

theorem executeTerm_coupledNewton_correct (w : ℕ) (A B C : Scalar w) :
    (executeTerm w A B C coupledNewtonTerm).output =
      rounds A B C (Nat.clog 2 w) (initialBit C, 1) := by
  rw [executeTerm_coupledNewton_eq_components, ← execute_eq_components]
  exact execute_correct w A B C

theorem executeTerm_coupledNewton_steps (w : ℕ) (A B C : Scalar w) :
    (executeTerm w A B C coupledNewtonTerm).steps =
      28 + 56 * Nat.clog 2 w := by
  rw [executeTerm_coupledNewton_eq_components]
  exact execute_steps w A B C

theorem executeTerm_coupledNewton_peak_le (w : ℕ) (A B C : Scalar w) :
    (executeTerm w A B C coupledNewtonTerm).peakLiveScalars ≤ 13 := by
  rw [executeTerm_coupledNewton_eq_components]
  exact execute_peak_le w A B C

/-- The first-order term returns a root and a checked derivative inverse on
every compatible input. -/
theorem execute_sound (w : ℕ) (hwidth : 1 ≤ w) (A B C : Scalar w)
    (hB : Odd B)
    (hcompatible : Even (polynomial A B C
      (initialBit C))) :
    polynomial A B C (execute w A B C).output.1 = 0 ∧
      1 - (execute w A B C).output.2 *
        derivative A B (execute w A B C).output.1 = 0 := by
  rw [execute_correct]
  exact rounds_exact w hwidth A B C (initialBit C)
    hB hcompatible

/-- Executable-term contract for the compatible odd-cross quadratic case. -/
theorem execute_oddCross_quadratic_application (w : ℕ)
    (hwidth : 1 ≤ w) (A B C : Scalar w) (hB : Odd B)
    (hcompatible : Even (polynomial A B C (initialBit C))) :
    polynomial A B C (execute w A B C).output.1 = 0 ∧
      1 - (execute w A B C).output.2 *
        derivative A B (execute w A B C).output.1 = 0 :=
  execute_sound w hwidth A B C hB hcompatible

/-- The first-order term covers inversion of any odd scalar through the
linear polynomial `a*t - 1`. -/
theorem execute_odd_inverse_application (w : ℕ) (hwidth : 1 ≤ w)
    (a : Scalar w) (ha : Odd a) :
    let result := execute w 0 a (-1)
    a * result.output.1 = 1 ∧ 1 - result.output.2 * a = 0 := by
  let result := execute w 0 a (-1)
  have hbit : initialBit (-1 : Scalar w) = 1 :=
    initialBit_eq_one_of_odd w hwidth (-1) ⟨-1, by ring⟩
  have hrun : result.output = rounds 0 a (-1) (Nat.clog 2 w) (1, 1) := by
    dsimp [result]
    rw [execute_correct, hbit]
  change a * result.output.1 = 1 ∧ 1 - result.output.2 * a = 0
  rw [hrun]
  exact odd_inverse_application w hwidth a ha

/-- The first-order term covers `t²+t-q` when the target `q` is even; its
canonical initial root bit is zero. -/
theorem execute_formalSquare_application (w : ℕ) (hwidth : 1 ≤ w)
    (q : Scalar w) (hq : Even q) :
    let result := execute w 1 1 (-q)
    result.output.1 ^ 2 + result.output.1 - q = 0 ∧
      1 - result.output.2 * (2 * result.output.1 + 1) = 0 := by
  let result := execute w 1 1 (-q)
  rcases hq with ⟨r, hr⟩
  have hnegativeEven : Even (-q) := by
    refine ⟨-r, ?_⟩
    rw [pow_one, hr]
    ring
  have hbit : initialBit (-q) = 0 :=
    initialBit_eq_zero_of_even w hwidth (-q) hnegativeEven
  have hrun : result.output = rounds 1 1 (-q) (Nat.clog 2 w) (0, 1) := by
    dsimp [result]
    rw [execute_correct, hbit]
  change result.output.1 ^ 2 + result.output.1 - q = 0 ∧
    1 - result.output.2 * (2 * result.output.1 + 1) = 0
  rw [hrun]
  exact formalSquare_application w hwidth q ⟨r, hr⟩

/-- Width one is included: the counted loop has zero rounds and preserves
the already-correct initial state. -/
theorem execute_width_one_regression :
    (execute 1 0 1 1).output = (1, 1) := by
  decide

/-- Regression: four updates with the derivative evaluated after
the root update reach the even root `2` modulo `2^16`. -/
theorem execute_newton_regression_w16 :
    (execute 16 1 (-3) 2).output = (2, 1) ∧
      (execute 16 1 (-3) 2).steps = 252 := by
  decide

/-- The stale-derivative variant fails the same four-round width-16
regression, so the test detects the required update order. -/
theorem old_derivative_regression_w16_fails :
    polynomial (1 : Scalar 16) (-3) 2
      (roundsWithOldDerivative 1 (-3) 2 4 (0, 1)).1 ≠ 0 := by
  decide

end CoupledNewton
end Dyadic.RankOne
