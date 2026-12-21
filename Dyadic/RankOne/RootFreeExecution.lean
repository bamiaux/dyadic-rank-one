module

public import Dyadic.RankOne.RootFree
public import Dyadic.RankOne.ParameterExecution
public import Dyadic.RankOne.GlobalContentExecution

@[expose] public section

/-!
# Charged source execution of root-free rank-one decision

Costs use the same word primitives as ParameterExecution. Counters are ghost
observations. Every view is a reader into the immutable input, with no table
of intermediate coefficients. Local arithmetic uses fixed worst-case slots
and charges (including the cheaper diagonal cases). Reads count original
coefficients. The execution returns only a Boolean and never emits factors.

Write N = n(n+1)/2 and L = ⌈log₂ w⌉. The worst-case envelope follows
from these charges (the two final tests are mutually exclusive).

| Phase | Steps | Original reads |
| --- | --- | --- |
| Input OR and CTZ | 14 + 11n + 8N + 17L | N |
| First odd cross | 6 + 11n + 14N | ≤ N |
| Cross gate and sweep, including dispatch | 27 + 11n + 80N | ≤ 2 + 8N |
| First odd diagonal | 5 + 14n | n |
| Target OR and CTZ | ≤ 14 + 11n + 32N + 17L | 3N |
| Residual diagonal | 5 + 38n | 3n |
| Square gate and sweep, including dispatch | 39 + 11n + 84N | ≤ 2 + 5N |

Five further dispatches on the longest path cost 40 steps. Reading and
keeping the active pivot adds one read and five steps. The largest frames
are target aggregation (24) and residual selection (24), each with 12
caller words and one retained pivot. All dispatch continuations are tail calls.
The CTZ routine uses the shared ceilLog₂Control counter, with no Newton
iterations. This is a source schedule, not a bound for compiled Lean.
-/

namespace Dyadic.RankOne.RootFree

variable {n w e m : ℕ}

abbrev Run := CandidateLocalRun
abbrev Reader (n m : ℕ) := Fin n → Fin n → Run (Rw m)

structure Spec {α : Type} (r : Run α) (x : α) (c l b : ℕ) : Prop where
  value : r.value = x
  steps : r.chargedSteps ≤ c
  reads : r.originalReads ≤ l
  peak : r.peakAuxWords ≤ b

-- Strict evaluation of both children. One word holds the first scalar
-- across the second evaluation. The result and local scratch fit in slots.
def combine {α β γ : Type} (a : Run α) (b : Run β) (cost slots : ℕ)
    (f : α → β → γ) : Run γ :=
  ⟨f a.value b.value, a.chargedSteps + b.chargedSteps + cost,
    a.originalReads + b.originalReads, max a.peakAuxWords (max (1 + b.peakAuxWords) slots)⟩

theorem Spec.combine {α β γ : Type} {a : Run α} {b : Run β}
    {x y c l p d k q} (ha : Spec a x c l p) (hb : Spec b y d k q)
    (cost slots : ℕ) (f : α → β → γ) :
    Spec (RootFree.combine a b cost slots f) (f x y) (c+d+cost) (l+k)
      (max p (max (1+q) slots)) := by
  obtain ⟨rfl,ha,la,pa⟩ := ha
  obtain ⟨rfl,hb,lb,pb⟩ := hb
  constructor <;> simp only [RootFree.combine] <;> omega

def activeRead (Q : FormalQuadraticForm n w) (h : e < w) : Reader n (w-e) :=
  fun i j => activeViewCoefficientExecute Q h.le h s(i,j)


-- One shift, quotient and cast on top of a charged target read.
def lowerRead (R : Reader n m) {d : ℕ} (h : d < m) : Reader n (m-d) :=
  fun k l =>
    let r := R k l
    ⟨exactDivPowTwo h.le r.value, r.chargedSteps + 3, r.originalReads, max 3 r.peakAuxWords⟩

def Access (R : Reader n m) (P : FormalQuadraticForm n m) (c l b : ℕ) : Prop :=
  ∀ i j, Spec (R i j) (P s(i,j)) c l b

theorem active_spec (Q : FormalQuadraticForm n w) (h : e < w) :
    Access (activeRead Q h) (activeFormAt Q e h.le) 4 1 2 := by
  intro i j
  obtain ⟨a,b,c,d⟩ := activeViewCoefficientExecute_contract Q h.le h s(i,j)
  exact ⟨a,b.le,c.le,d⟩


theorem lower_spec {R : Reader n m} {S : FormalQuadraticForm n m}
    (hr : Access R S 25 3 7) {d : ℕ} (h : d < m) :
    Access (lowerRead R h) (activeFormAt S d h.le) 28 3 7 := by
  intro k l
  obtain ⟨hv,hs,hl,hp⟩ := hr k l
  constructor <;> simp only [lowerRead, activeFormAt, hv] <;> omega

-- OR and replacement after a target read. The 8 persistent words cover
-- input handle, dimensions, original shift, pivot, active width and two spares.
def orUpdate (R : Reader n m) (a : ℕ) (i j : Fin n) : TriangleUpdate ℕ :=
  let r := R i j
  ⟨a ||| r.value.val, r.chargedSteps + 2, 8 + r.peakAuxWords + 2, r.originalReads⟩

def targetContent (R : Reader n m) : Run ℕ :=
  let t := triangleExecute (orUpdate R) (fun _ => 1) 0
  let z := ctzExecute m t.value
  ⟨z.state.lo, t.steps + 1 + z.chargedSteps, t.reads, max t.peak (8 + z.peakWords)⟩

theorem targetContent_spec {R : Reader n m} {S : FormalQuadraticForm n m}
    (hr : Access R S 25 3 7) :
    Spec (targetContent R) (formContent S)
      (14 + 11*n + 32*triangular n + 17*Nat.clog 2 m) (3*triangular n) 24 := by
  have hu : TriangleUpdateBoundSpec (orUpdate R)
      (fun a i j => a ||| (S s(i,j)).val) (fun a => a < 2 ^ m)
      (fun _ => 1) 1 17 27 3 := by
    constructor
    · exact fun _ _ => le_rfl
    · intro a i j ha _
      obtain ⟨hv,hs,hl,hp⟩ := hr i j
      simp only [orUpdate, hv]
      exact ⟨trivial, Nat.or_lt_two_pow ha (ZMod.val_lt _), by omega, by omega⟩
    · exact fun _ i j _ _ => (hr i j).reads
  let t := triangleExecute (orUpdate R) (fun _ => 1) 0
  obtain ⟨hv,ha,hs,hp,hl,_⟩ := triangleExecute_bound_spec hu 0 (Nat.two_pow_pos m)
  have he : t.value = aggregateFormBits S := hv
  obtain ⟨hz,hc,hb,_⟩ := ctzExecute_contract m t.value ha
  constructor
  · exact hz.trans (congrArg (ctzBounded m) he)
  · change t.steps + 1 + (ctzExecute m t.value).chargedSteps ≤ _
    change t.steps ≤ _ at hs
    omega
  · exact hl
  · change max t.peak (8 + (ctzExecute m t.value).peakWords) ≤ _
    change t.peak ≤ _ at hp
    omega

-- Store a scalar once. Charge one move and keep its word live across
-- the entire continuation, including any nested traversal.
def keep {α : Type} (a : Run (Rw m)) (next : Rw m → Run α) : Run α :=
  let b := next a.value
  ⟨b.value, a.chargedSteps + 1 + b.chargedSteps, a.originalReads + b.originalReads,
    max a.peakAuxWords (1 + b.peakAuxWords)⟩

theorem Spec.keep {α : Type} {a : Run (Rw m)} {x c l p d k q}
    (ha : Spec a x c l p) (next : Rw m → Run α) {y : α}
    (hb : Spec (next x) y d k q) :
    Spec (RootFree.keep a next) y (c+1+d) (l+k) (max p (1+q)) := by
  obtain ⟨rfl,hs,hr,hp⟩ := ha
  exact ⟨hb.value, Nat.add_le_add (Nat.add_le_add_right hs _) hb.steps,
    Nat.add_le_add hr hb.reads, max_le_max hp (Nat.add_le_add_left hb.peak _)⟩

-- A product coefficient from registers. The off-diagonal path needs
-- two multiplies, an addition, an index test and selection.
def coeff (k l : Fin n) (x y z t : Rw m) : Rw m :=
  if k = l then x * t else x * t + y * z

theorem coeff_eq (k l : Fin n) (U V : CoeffVector n m) :
    coeff k l (U k) (U l) (V k) (V l) = formalProduct U V s(k,l) := by
  by_cases h : k = l <;> simp [coeff, formalProduct_apply, h]

-- The row test and optional doubling cost at most two operations.
def polarRead (R : Reader n m) (i k : Fin n) : Run (Rw m) :=
  let r := R i k
  ⟨if i = k then 2 * r.value else r.value,
    r.chargedSteps + 2, r.originalReads, max 3 r.peakAuxWords⟩

theorem polarRead_spec {R : Reader n m} {P : FormalQuadraticForm n m}
    (hr : Access R P 4 1 2) (i k : Fin n) :
    Spec (polarRead R i k) (doubledEntry P i k) 6 1 3 := by
  obtain ⟨hv,hs,hl,hp⟩ := hr i k
  constructor
  · simp only [polarRead, doubledEntry, hv]; split <;> simp_all only
  all_goals simp only [polarRead]; omega

-- Four row entries serve all three products. The same a,b,c also
-- supply the discriminant. After the last read the arithmetic uses
-- 3×5 product steps, 3 scales, 2 subtractions, 4 discriminant steps,
-- one final scale and a comparison. Eight local words suffice for the
-- cell, running difference, current product, discriminant and scratch.
def crossCell (R : Reader n m) (i j k l : Fin n) : Run Bool :=
  keep (polarRead R i k) fun x =>
  keep (polarRead R i l) fun y =>
  keep (polarRead R j k) fun z =>
  keep (polarRead R j l) fun t =>
  keep (R i i) fun a =>
  keep (R i j) fun b =>
  keep (R j j) fun c =>
    let r := R k l
    let lhs := b * coeff k l x y z t - a * coeff k l z t z t - c * coeff k l x y x y
    ⟨decide (lhs = (b ^ 2 - 4 * a * c) * r.value),
      r.chargedSteps + 26, r.originalReads, max r.peakAuxWords 8⟩

theorem crossCell_spec {R : Reader n m} {P : FormalQuadraticForm n m}
    (hr : Access R P 4 1 2) (i j k l : Fin n) :
    Spec (crossCell R i j k l) (decide (polarRhs P i j s(k,l) =
      (P s(i,j) ^ 2 - 4 * P s(i,i) * P s(j,j)) * P s(k,l))) 73 8 15 := by
  refine (polarRead_spec hr i k).keep (d := 66) (k := 7) (q := 14) _ ?_
  refine (polarRead_spec hr i l).keep (d := 59) (k := 6) (q := 13) _ ?_
  refine (polarRead_spec hr j k).keep (d := 52) (k := 5) (q := 12) _ ?_
  refine (polarRead_spec hr j l).keep (d := 45) (k := 4) (q := 11) _ ?_
  refine (hr i i).keep (d := 40) (k := 3) (q := 10) _ ?_
  refine (hr i j).keep (d := 35) (k := 2) (q := 9) _ ?_
  refine (hr j j).keep (d := 30) (k := 1) (q := 8) _ ?_
  obtain ⟨hv,hs,hl,hp⟩ := hr k l
  constructor
  · simp only [hv, coeff_eq, polarRhs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  all_goals dsimp; omega

-- The active pivot a is already in a register. Read Pᵢₖ once, even
-- at the pivot, and charge an index test plus shift and cast.
def centerRead (R : Reader n m) (i : Fin n) (a : Rw m) (k : Fin n) : Run (Rw m) :=
  let r := R i k
  ⟨if k = i then a else half r.value, r.chargedSteps + 3, r.originalReads,
    max r.peakAuxWords 4⟩

theorem centerRead_spec {R : Reader n m} {P : FormalQuadraticForm n m}
    (hr : Access R P 4 1 2) (i k : Fin n) :
    Spec (centerRead R i (P s(i,i)) k) (centerVector P i k) 7 1 4 := by
  obtain ⟨hv,hs,hl,hp⟩ := hr i k
  constructor
  · simp only [centerRead, centerVector, centerCoordinate, hv]
  all_goals simp only [centerRead]; omega

-- With both center coordinates available, residual access requires just
-- Pₖₗ. Pay five for the product, two for scale/subtract, three for reduction.
def cachedRead (R : Reader n m) {d : ℕ} (h : d < m) (a : Rw m)
    (k l : Fin n) (x y : Rw m) : Run (Rw (m-d)) :=
  let r := R k l
  let s := coeff k l x y x y - a * r.value
  ⟨exactDivPowTwo h.le s, r.chargedSteps + 10, r.originalReads, max r.peakAuxWords 6⟩

abbrev residual (P : FormalQuadraticForm n m) (i : Fin n) {d : ℕ} (h : d < m) :=
  activeFormAt (squareTarget P i) d h.le

theorem cachedRead_spec {R : Reader n m} {P : FormalQuadraticForm n m}
    (hr : Access R P 4 1 2) {d : ℕ} (h : d < m) (i k l : Fin n) :
    Spec (cachedRead R h (P s(i,i)) k l (centerVector P i k) (centerVector P i l))
      (residual P i h s(k,l)) 14 1 6 := by
  obtain ⟨hv,hs,hl,hp⟩ := hr k l
  constructor
  · simp only [cachedRead, hv, coeff_eq, residual, activeFormAt, squareTarget,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  all_goals simp only [cachedRead]; omega

-- At residual width one take the diagonal. Otherwise use the pivot row.
-- Budget two tests, doubling, half (shift and cast) and selection.
def cachedRow (R : Reader n m) {d : ℕ} (h : d < m) (a cj : Rw m)
    (j k : Fin n) (x : Rw m) : Run (Rw (m-d)) :=
  let r := if m-d = 1 then cachedRead R h a k k x x else cachedRead R h a j k cj x
  ⟨if m-d = 1 then r.value else half (if j = k then 2 * r.value else r.value),
    r.chargedSteps + 6, r.originalReads, max 4 r.peakAuxWords⟩

theorem cachedRow_spec {R : Reader n m} {P : FormalQuadraticForm n m}
    (hr : Access R P 4 1 2) {d : ℕ} (h : d < m) (i j k : Fin n) :
    Spec (cachedRow R h (P s(i,i)) (centerVector P i j) j k (centerVector P i k))
      (squareRow (residual P i h) j k) 20 1 6 := by
  by_cases hm : m-d = 1
  · obtain ⟨hv,hs,hl,hp⟩ := cachedRead_spec hr h i k k
    constructor <;> simp only [cachedRow, squareRow, hm, ↓reduceIte, hv] <;> omega
  · obtain ⟨hv,hs,hl,hp⟩ := cachedRead_spec hr h i j k
    constructor
    · simp only [cachedRow, squareRow, doubledEntry, hm, ↓reduceIte, hv]
      split <;> simp_all only
    all_goals simp only [cachedRow, hm, ↓reduceIte]; omega

-- a, cj and u = Tⱼⱼ are retained across the sweep. Within each cell
-- x and y serve both the two row entries and Tₖₗ. No row is materialized.
def squareCell (R : Reader n m) {d : ℕ} (h : d < m) (i j : Fin n)
    (a cj : Rw m) (u : Rw (m-d)) (k l : Fin n) : Run Bool :=
  keep (centerRead R i a k) fun x =>
  keep (centerRead R i a l) fun y =>
    let lhs := combine (cachedRow R h a cj j k x) (cachedRow R h a cj j l y)
      5 5 (fun v z => coeff k l v z v z)
    combine lhs (cachedRead R h a k l x y) 2 4 (fun v z => decide (v = u * z))

theorem squareCell_spec {R : Reader n m} {P : FormalQuadraticForm n m}
    (hr : Access R P 4 1 2) {d : ℕ} (h : d < m) (i j k l : Fin n) :
    let T := residual P i h
    Spec (squareCell R h i j (P s(i,i)) (centerVector P i j) (T s(j,j)) k l)
      (decide (formalProduct (squareRow T j) (squareRow T j) s(k,l) =
        T s(j,j) * T s(k,l))) 77 5 9 := by
  intro T
  refine (centerRead_spec hr i k).keep (d := 69) (k := 4) (q := 8) _ ?_
  refine (centerRead_spec hr i l).keep (d := 61) (k := 3) (q := 7) _ ?_
  have lhs := (cachedRow_spec hr h i j k).combine (cachedRow_spec hr h i j l)
    5 5 (fun x y => coeff k l x y x y)
  rw [coeff_eq] at lhs
  exact lhs.combine (cachedRead_spec hr h i k l) 2 4 (fun v z => decide (v = T s(j,j) * z))

-- Only a is live throughout the diagonal branch. Before j is known,
-- two independent center reads and Pₖₗ suffice. Hold x across the y
-- read and x,y across the final read. Seven arithmetic slots include
-- both retained coordinates, Pₖₗ, both products, sum and difference.
def targetRead (R : Reader n m) (i : Fin n) (a : Rw m) : Reader n m :=
  fun k l =>
    let x := centerRead R i a k
    let y := centerRead R i a l
    let r := R k l
    ⟨coeff k l x.value y.value x.value y.value - a * r.value,
      x.chargedSteps + y.chargedSteps + r.chargedSteps + 7,
      x.originalReads + y.originalReads + r.originalReads,
      max 7 (max x.peakAuxWords (max (1+y.peakAuxWords) (2+r.peakAuxWords)))⟩

theorem target_spec {R : Reader n m} {P : FormalQuadraticForm n m}
    (hr : Access R P 4 1 2) (i : Fin n) :
    Access (targetRead R i (P s(i,i))) (squareTarget P i) 25 3 7 := by
  intro k l
  obtain ⟨hx,cx,lx,bx⟩ := centerRead_spec hr i k
  obtain ⟨hy,cy,ly,by'⟩ := centerRead_spec hr i l
  obtain ⟨hz,cz,lz,bz⟩ := hr k l
  constructor
  · simp only [targetRead, hx, hy, hz, coeff_eq, squareTarget, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
  all_goals simp only [targetRead]; omega

-- Twelve callback words cover input handle, n, w, e, m, both pivots,
-- residual shift and width, a return tag, conjunction and replacement.
def sweepUpdate (cell : Fin n → Fin n → Run Bool) (a : Bool) (i j : Fin n) :
    TriangleUpdate Bool :=
  let r := cell i j
  ⟨a && r.value, r.chargedSteps + 2, 12 + r.peakAuxWords, r.originalReads⟩

def sweep (cell : Fin n → Fin n → Run Bool) : Run Bool :=
  let t := triangleExecute (sweepUpdate cell) (fun _ => 1) true
  ⟨t.value, t.steps, t.reads, t.peak⟩

theorem sweep_spec {cell : Fin n → Fin n → Run Bool} {test : Fin n → Fin n → Bool}
    {c l p : ℕ} (h : ∀ i j, Spec (cell i j) (test i j) c l p) :
    Spec (sweep cell) (triangleFold (fun a i j => a && test i j) true)
      (6 + 11*n + (5+(c+2))*triangular n) (l*triangular n) (6+1+(12+p)) := by
  have hu : TriangleUpdateBoundSpec (sweepUpdate cell)
      (fun a i j => a && test i j) (fun _ => True) (fun _ => 1) 1 (12+p) (c+2) l := by
    constructor
    · exact fun _ _ => le_rfl
    · intro a i j _ _
      obtain ⟨hv,hs,_,hp⟩ := h i j
      exact ⟨congrArg (fun x => a && x) hv, trivial, Nat.add_le_add_right hs _,
        Nat.add_le_add_left hp _⟩
    · exact fun _ i j _ _ => (h i j).reads
  obtain ⟨hv,_,hs,hp,hl,_⟩ := triangleExecute_bound_spec hu true trivial
  exact ⟨hv,hs,hl,hp⟩

-- Tail dispatch. During the first phase reserve twelve caller slots for
-- the input handle, n,w,e,m, two pivot indices, residual shift and width,
-- return label and two control temporaries. The continuation takes over
-- this context (no saved frames). Eight steps cover tag/test, projection
-- of up to two indices, width subtraction, parity, branch and handoff.
def dispatch {α : Type} (a : Run α) (next : α → Run Bool) : Run Bool :=
  let b := next a.value
  ⟨b.value, a.chargedSteps + 8 + b.chargedSteps, a.originalReads + b.originalReads,
    max (12 + a.peakAuxWords) b.peakAuxWords⟩

def stop (b : Bool) : Run Bool := ⟨b, 1, 0, 12⟩

theorem Spec.dispatch {α : Type} {a : Run α} {x c l p d k q}
    (ha : Spec a x c l p) (next : α → Run Bool) {y : Bool}
    (hb : Spec (next x) y d k q) :
    Spec (RootFree.dispatch a next) y (c+8+d) (l+k) (max (12+p) q) := by
  obtain ⟨rfl,hs,hr,hp⟩ := ha
  obtain ⟨hv,ht,hl,hq⟩ := hb
  exact ⟨hv,Nat.add_le_add (Nat.add_le_add_right hs _) ht,Nat.add_le_add hr hl,
    max_le_max (Nat.add_le_add_left hp _) hq⟩

theorem Spec.weaken {α : Type} {a : Run α} {x c l p d k q}
    (ha : Spec a x c l p) (hc : c ≤ d) (hl : l ≤ k) (hp : p ≤ q) :
    Spec a x d k q := ⟨ha.value, ha.steps.trans hc, ha.reads.trans hl, ha.peak.trans hp⟩

theorem stop_spec {c l p : ℕ} (b : Bool) (hc : 1 ≤ c) (hp : 12 ≤ p) :
    Spec (stop b) b c l p := ⟨rfl,hc,Nat.zero_le _,hp⟩

-- The parity gate reads two diagonal cells and pays two low-bit tests,
-- two comparisons and one Boolean operation.
def crossRun (R : Reader n m) (i j : Fin n) : Run Bool :=
  dispatch (combine (R i i) (R j j) 5 5
    (fun a c => decide (¬ (a.val % 2 = 1 ∧ c.val % 2 = 1))))
    (fun ok => if ok then sweep (crossCell R i j) else stop false)

theorem crossRun_spec {R : Reader n m} {P : FormalQuadraticForm n m}
    (hr : Access R P 4 1 2) (i j : Fin n) :
    Spec (crossRun R i j) (crossTest P i j)
      (27 + 11*n + 80*triangular n) (2 + 8*triangular n) 34 := by
  have hg := (hr i i).combine (hr j j) 5 5
    (fun a c => decide (¬ (a.val % 2 = 1 ∧ c.val % 2 = 1)))
  have ht := sweep_spec (crossCell_spec hr i j)
  unfold crossRun
  refine Spec.weaken (hg.dispatch (d := 6 + 11*n + 80*triangular n)
    (k := 8*triangular n) (q := 34) _ ?_) (by omega) le_rfl (by decide)
  unfold crossTest
  split
  · rename_i h
    simp only [h, Bool.true_and]
    exact ht
  · rename_i h
    simp only [Bool.eq_false_iff.mpr h, Bool.false_and]
    exact stop_spec _ (by omega) (by decide)

-- Keep Cⱼ and Tⱼⱼ across the whole check, including the mod-eight gate.
def squareRun (R : Reader n m) {d : ℕ} (h : d < m) (i j : Fin n) (a : Rw m) : Run Bool :=
  keep (centerRead R i a j) fun cj =>
  keep (cachedRead R h a j j cj cj) fun u =>
    dispatch (⟨decide (u.val % 8 = 1), 2, 0, 3⟩ : Run Bool)
      (fun ok => if ok then sweep (squareCell R h i j a cj u) else stop false)

theorem squareRun_spec {R : Reader n m} {P : FormalQuadraticForm n m}
    (hr : Access R P 4 1 2) {d : ℕ} (h : d < m) (i j : Fin n) :
    Spec (squareRun R h i j (P s(i,i))) (squarePivot (residual P i h) j)
      (39 + 11*n + 84*triangular n) (2 + 5*triangular n) 30 := by
  let T := residual P i h
  let ok := decide ((T s(j,j)).val % 8 = 1)
  have hg : Spec (⟨ok,2,0,3⟩ : Run Bool) ok 2 0 3 := ⟨rfl,le_rfl,le_rfl,le_rfl⟩
  refine Spec.weaken ((centerRead_spec hr i j).keep (d := 31 + 11*n + 84*triangular n)
    (k := 1 + 5*triangular n) (q := 29) _ ?_) (by omega) (by omega) (by decide)
  refine Spec.weaken ((cachedRead_spec hr h i j j).keep (d := 16 + 11*n + 84*triangular n)
    (k := 5*triangular n) (q := 28) _ ?_) (by omega) le_rfl (by decide)
  refine Spec.weaken (hg.dispatch (d := 6 + 11*n + 84*triangular n)
    (k := 5*triangular n) (q := 28) _ ?_) (by omega) (by omega) (by decide)
  change Spec _ (ok && candidateCheck (T s(j,j) • T) (squareRow T j) (squareRow T j)) _ _ _
  split
  · rename_i ho
    simp only [ho, Bool.true_and]
    exact sweep_spec (squareCell_spec hr h i j)
  · rename_i ho
    simp only [Bool.eq_false_iff.mpr ho, Bool.false_and]
    exact stop_spec _ (by omega) (by decide)

-- Residual diagonal selection keeps the earliest match. The full pass
-- probes all n entries, charging a mask, comparison and Boolean result.
def reducedProbe (R : Reader n m) (i : Fin n) : DiagonalProbe :=
  let r := R i i
  ⟨decide (r.value.val % 2 = 1), r.chargedSteps + 3, 3 + r.peakAuxWords, r.originalReads⟩

def packDiagonal (a : DiagonalRun (Option (Fin n))) : Run (Option (Fin n)) :=
  ⟨a.value, a.steps, a.reads, a.peak⟩

def reducedRun (A : Reader n m) (i : Fin n) (a : Rw m) {d : ℕ} (h : d < m) : Run Bool :=
  let R := lowerRead (targetRead A i a) h
  dispatch (packDiagonal (diagonalFindExecute (reducedProbe R) 10)) fun
    | none => stop false
    | some j => squareRun A h i j a

theorem reducedRun_spec {A : Reader n m} {P : FormalQuadraticForm n m}
    (ha : Access A P 4 1 2) (hex : ∀ i j, (A i j).originalReads = 1)
    (i : Fin n) {d : ℕ} (h : d < m) :
    Spec (reducedRun A i (P s(i,i)) h) (primitiveSquare (residual P i h))
      (52 + 49*n + 84*triangular n) (2 + 3*n + 5*triangular n) 36 := by
  let T := residual P i h
  let R := lowerRead (targetRead A i (P s(i,i))) h
  have hm : 1 ≤ m-d := by omega
  have hr : Access R T 28 3 7 := lower_spec (target_spec ha i) h
  have hu : DiagonalProbeSpec (reducedProbe R)
      (fun i => decide ((T s(i,i)).val % 2 = 1)) 10 31 3 := by
    constructor
    intro k
    obtain ⟨hv,hs,_,hp⟩ := hr k k
    refine ⟨by simp only [reducedProbe, hv], Nat.add_le_add_right hs _,
      Nat.add_le_add_left hp _, ?_⟩
    simp [reducedProbe, R, lowerRead, targetRead, centerRead, hex]
  have hs : Spec (packDiagonal (diagonalFindExecute (reducedProbe R) 10))
      (firstOddDiagonalExec? T) (5+38*n) (3*n) 24 := by
    obtain ⟨hv,_,_,ht,hp,hl,_⟩ := diagonalFindExecute_spec (retainedWords := 10) hu
    refine ⟨?_, ht, hl.le, hp⟩
    rw [firstOddDiagonalExec_eq, ← firstOddDiagonalFast_eq hm,
      firstOddDiagonalFast?, triangleFindDiagonal_eq_diagonalFold]
    exact hv
  unfold reducedRun
  refine Spec.weaken (hs.dispatch (d := 39 + 11*n + 84*triangular n)
    (k := 2 + 5*triangular n) (q := 30) _ ?_) (by omega) (by omega) (by decide)
  change Spec _ (primitiveSquare T) _ _ _
  unfold primitiveSquare
  cases firstOddDiagonalExec? T with
  | none => exact stop_spec _ (by omega) (by decide)
  | some j => exact squareRun_spec ha h i j

def targetRun (A : Reader n m) (i : Fin n) : Run Bool :=
  keep (A i i) fun a =>
  dispatch (targetContent (targetRead A i a)) fun d =>
    if h : d < m then
      if d % 2 = 0 then reducedRun A i a h else stop false
    else stop true

theorem targetRun_spec {A : Reader n m} {P : FormalQuadraticForm n m}
    (ha : Access A P 4 1 2) (hex : ∀ i j, (A i j).originalReads = 1) (i : Fin n) :
    Spec (targetRun A i) (squareTest (squareTarget P i))
      (79 + 60*n + 116*triangular n + 17*Nat.clog 2 m)
      (3 + 3*n + 8*triangular n) 37 := by
  let S := squareTarget P i
  refine Spec.weaken ((ha i i).keep
    (d := 74 + 60*n + 116*triangular n + 17*Nat.clog 2 m)
    (k := 2 + 3*n + 8*triangular n) (q := 36) _ ?_) (by omega) (by omega) (by decide)
  refine Spec.weaken ((targetContent_spec (target_spec ha i)).dispatch
    (d := 52 + 49*n + 84*triangular n) (k := 2 + 3*n + 5*triangular n)
    (q := 36) _ ?_) (by omega) (by omega) (by decide)
  by_cases h : formContent S < m
  · rw [dite_eq_left h]
    by_cases he : formContent S % 2 = 0
    · simp only [squareTest, ← show S = squareTarget P i from rfl, he, h.ne,
        ↓reduceIte, decide_true, Bool.true_and]
      exact reducedRun_spec ha hex i h
    · simp only [squareTest, ← show S = squareTarget P i from rfl, he, h.ne,
        ↓reduceIte, decide_false, Bool.false_and]
      exact stop_spec _ (by omega) (by decide)
  · have he := le_antisymm (formContent_le_width S) (le_of_not_gt h)
    rw [dite_eq_right h]
    simp only [squareTest, ← show S = squareTarget P i from rfl, he, ↓reduceIte]
    exact stop_spec _ (by omega) (by decide)

def diagonalRun (Q : FormalQuadraticForm n w) (h : e < w) : Run Bool :=
  dispatch (packDiagonal (firstOddDiagonalViewExecute Q h.le h)) fun
    | none => stop false
    | some i => targetRun (activeRead Q h) i

def diagonalResult (P : FormalQuadraticForm n m) : Bool :=
  match firstOddDiagonalExec? P with
  | none => false
  | some i => squareTest (squareTarget P i)

theorem diagonalRun_spec (Q : FormalQuadraticForm n w) (h : e < w) :
    Spec (diagonalRun Q h) (diagonalResult (activeFormAt Q e h.le))
      (92 + 74*n + 116*triangular n + 17*Nat.clog 2 (w-e))
      (3 + 4*n + 8*triangular n) 37 := by
  let P := activeFormAt Q e h.le
  have ha : Spec (packDiagonal (firstOddDiagonalViewExecute Q h.le h))
      (firstOddDiagonalExec? P) (5+14*n) n 15 := by
    obtain ⟨hv,_,_,hs,hp,hl,_⟩ := firstOddDiagonalViewExecute_contract Q h.le h
    rw [firstOddDiagonalExec_eq]
    exact ⟨hv,hs,hl.le,hp⟩
  unfold diagonalRun
  refine Spec.weaken (ha.dispatch
    (d := 79 + 60*n + 116*triangular n + 17*Nat.clog 2 (w-e))
    (k := 3 + 3*n + 8*triangular n) (q := 37) _ ?_) (by omega) (by omega) (by decide)
  change Spec _ (diagonalResult P) _ _ _
  unfold diagonalResult
  cases firstOddDiagonalExec? P with
  | none => exact stop_spec _ (by omega) (by decide)
  | some i =>
    exact targetRun_spec (active_spec Q h)
      (fun j k => (activeViewCoefficientExecute_contract Q h.le h s(j,k)).2.2.1) i

def packCross (t : TriangleRun (Option (Fin n × Fin n))) : Run (Option (Fin n × Fin n)) :=
  ⟨t.value, t.steps, t.reads, t.peak⟩

def activeRun (Q : FormalQuadraticForm n w) (h : e < w) : Run Bool :=
  dispatch (packCross (firstOddCrossViewExecute Q h.le h)) fun
    | none => diagonalRun Q h
    | some (i,j) => crossRun (activeRead Q h) i j

theorem activeRun_spec (Q : FormalQuadraticForm n w) (h : e < w) :
    Spec (activeRun Q h) (primitiveTest (activeFormAt Q e h.le))
      (106 + 85*n + 130*triangular n + 17*Nat.clog 2 (w-e))
      (3 + 4*n + 9*triangular n) 37 := by
  let P := activeFormAt Q e h.le
  have ha : Spec (packCross (firstOddCrossViewExecute Q h.le h))
      (firstOddCrossExec? P) (6+11*n+14*triangular n) (triangular n) 17 := by
    obtain ⟨_,hs,hp,hl,_⟩ := firstOddCrossViewExecute_contract Q h.le h
    rw [firstOddCrossExec_eq]
    exact ⟨firstOddCrossViewExecute_eq_reference Q h.le h (by omega),hs,hl,hp⟩
  unfold activeRun
  refine Spec.weaken (ha.dispatch
    (d := 92 + 74*n + 116*triangular n + 17*Nat.clog 2 (w-e))
    (k := 3 + 4*n + 8*triangular n) (q := 37) _ ?_) (by omega) (by omega) (by decide)
  change Spec _ (primitiveTest P) _ _ _
  unfold primitiveTest
  cases firstOddCrossExec? P with
  | none => exact diagonalRun_spec Q h
  | some ij =>
    obtain ⟨i,j⟩ := ij
    exact (crossRun_spec (active_spec Q h) i j).weaken (by omega) (by omega) (by decide)

def packContent (t : GlobalContentExecution) : Run ℕ :=
  ⟨t.result, t.chargedSteps, t.logicalReads, t.peakAuxWords⟩

end Dyadic.RankOne.RootFree

namespace Dyadic.RankOne

open RootFree

/-- Execute the Boolean decision with charged coefficient reads and control.
No root, inverse, candidate factors or output buffer is computed. -/
def decideRankOneExecute {n w : ℕ} (Q : FormalQuadraticForm n w) : Run Bool :=
  dispatch (packContent (executeFormContent Q)) fun e =>
    if h : e < w then activeRun Q h else stop true

theorem decideRankOneExecute_spec {n w : ℕ} (Q : FormalQuadraticForm n w) :
    Spec (decideRankOneExecute Q) (decideRankOne Q)
      (128 + 96*n + 138*triangular n + 34*Nat.clog 2 w)
      (3 + 4*n + 10*triangular n) 37 := by
  have ha : Spec (packContent (executeFormContent Q)) (formContent Q)
      (14 + 11*n + 8*triangular n + 17*Nat.clog 2 w) (triangular n) 9 := by
    obtain ⟨_,_,_,hl,hs,hp,_⟩ := executeFormContent_contract Q
    rw [triangular_eq]
    exact ⟨executeFormContent_eq_formContent Q,hs,hl.le,hp⟩
  unfold decideRankOneExecute
  refine Spec.weaken (ha.dispatch (d := 106 + 85*n + 130*triangular n + 17*Nat.clog 2 w)
    (k := 3 + 4*n + 9*triangular n) (q := 37) _ ?_) (by omega) (by omega) (by decide)
  by_cases h : formContent Q < w
  · rw [dite_eq_left h]
    simp only [decideRankOne, h.ne, ↓reduceIte]
    have hc := Nat.clog_mono_right 2 (Nat.sub_le w (formContent Q))
    exact (activeRun_spec Q h).weaken (by omega) le_rfl le_rfl
  · have he := le_antisymm (formContent_le_width Q) (le_of_not_gt h)
    rw [dite_eq_right h]
    simp only [decideRankOne, he, ↓reduceIte]
    exact stop_spec _ (by omega) (by decide)

/-- Correctness and cost of the same execution. The storage bound counts
live source words, excluding immutable input and ghost counters. No claim
about compiled allocation, bit complexity or a RAM implementation is made. -/
theorem decideRankOneExecute_contract {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) :
    let r := decideRankOneExecute Q
    r.value = decideRankOne Q ∧
    (r.value = true ↔ IsFormalRankOne Q) ∧
    r.value = (factorRankOne? hn hw Q).isSome ∧
    r.chargedSteps ≤ 128 + 96*n + 138*triangular n + 34*Nat.clog 2 w ∧
    r.chargedSteps ≤ 362 * (n*n + Nat.clog 2 w) ∧
    r.originalReads ≤ 3 + 4*n + 10*triangular n ∧
    r.peakAuxWords ≤ 37 := by
  obtain ⟨hv,hs,hl,hp⟩ := decideRankOneExecute_spec Q
  refine ⟨hv, hv ▸ ?_, hv.trans (decideRankOne_eq_isSome hn hw Q), hs, ?_, hl, hp⟩
  · exact decideRankOne_iff hn hw Q
  · have ht := triangular_le_sq n
    have hn' : n ≤ n*n := by simpa using Nat.mul_le_mul_left n hn
    omega

end Dyadic.RankOne
