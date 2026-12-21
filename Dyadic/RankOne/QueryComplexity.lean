module

public import Dyadic.RankOne.LowerBound
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact deterministic query depth

The upper bound is an oracle loader that reads each dense coefficient once
and then applies the exact rank-one decision function. Its internal decision
function carries no RAM or time-cost claim.
-/

namespace Dyadic.RankOne

namespace QueryTree

variable {ι α β : Type}

/-- Read the listed coordinates, updating a partial oracle before deciding. -/
def readThen [DecidableEq ι] : List ι → (ι → α) → ((ι → α) → β) →
    QueryTree ι α β
  | [], initial, decide => .answer (decide initial)
  | i :: rest, initial, decide =>
      .query i (fun value => readThen rest (Function.update initial i value) decide)

/-- The oracle assembled by the loader after reading the coordinate list. -/
def readUpdates {ι α : Type} [DecidableEq ι] (coordinates : List ι)
    (initial oracle : ι → α) : ι → α :=
  coordinates.foldl (fun current i => Function.update current i (oracle i)) initial

private theorem readUpdates_apply [DecidableEq ι] (coordinates : List ι)
    (initial oracle : ι → α) (i : ι) :
    readUpdates coordinates initial oracle i =
      if i ∈ coordinates then oracle i else initial i := by
  induction coordinates generalizing initial with
  | nil => simp [readUpdates]
  | cons j rest ih =>
      simp only [readUpdates, List.mem_cons]
      change readUpdates rest (Function.update initial j (oracle j)) oracle i = _
      rw [ih]
      by_cases hij : i = j
      · subst i
        by_cases hj : j ∈ rest <;> simp [hj]
      · by_cases hi : i ∈ rest <;> simp [Function.update, hij, hi]

/-- Reading a list and then deciding is equivalent to applying the decision
function to the oracle updated with those reads. -/
theorem run_readThen [DecidableEq ι] (coordinates : List ι)
    (initial oracle : ι → α) (decide : (ι → α) → β) :
    (readThen coordinates initial decide).run oracle =
      decide (readUpdates coordinates initial oracle) := by
  induction coordinates generalizing initial with
  | nil => rfl
  | cons i rest ih =>
      change (readThen rest (Function.update initial i (oracle i)) decide).run oracle =
        decide (readUpdates rest (Function.update initial i (oracle i)) oracle)
      exact ih _

/-- A loader follows its coordinate list on every input. -/
theorem queriedCoordinates_readThen [DecidableEq ι] (coordinates : List ι)
    (initial : ι → α) (decide : (ι → α) → β) (oracle : ι → α) :
    (readThen coordinates initial decide).queriedCoordinates oracle = coordinates := by
  induction coordinates generalizing initial with
  | nil => rfl
  | cons i rest ih =>
      change (i :: QueryTree.queriedCoordinates
        (readThen rest (Function.update initial i (oracle i)) decide) oracle) = i :: rest
      congr 1
      exact ih _

/-- If the coordinate list covers the domain, the loader reconstructs the
oracle exactly. -/
theorem readUpdates_eq_of_covers [DecidableEq ι]
    (coordinates : List ι) (initial oracle : ι → α)
    (hcovers : ∀ i, i ∈ coordinates) :
    readUpdates coordinates initial oracle = oracle := by
  funext i
  rw [readUpdates_apply]
  simp [hcovers i]

end QueryTree

/-- The exact Boolean rank-one decision function, used after all reads. -/
noncomputable def rankOneDecisionFunction (n w : ℕ)
    (Q : FormalQuadraticForm n w) : Bool := by
  classical
  exact if h : IsFormalRankOne Q then true else false

noncomputable def denseCoefficientList (n : ℕ) : List (CoefficientIndex n) :=
  Finset.univ.toList

/-- The dense coordinate list has no repetitions. -/
theorem denseCoefficientList_nodup (n : ℕ) : (denseCoefficientList n).Nodup := by
  classical
  exact Finset.nodup_toList Finset.univ

/-- Read every unordered coefficient once, then apply the exact decision
function. -/
noncomputable def exhaustiveRankOneDecisionTree (n w : ℕ) :
    QueryTree (CoefficientIndex n) (DyadicRing w) Bool := by
  classical
  exact QueryTree.readThen (denseCoefficientList n) (fun _ => 0)
    (rankOneDecisionFunction n w)

/-- The loader's exact output agrees with formal rank one on every input. -/
theorem exhaustiveRankOneDecisionTree_correct (n w : ℕ) :
    (exhaustiveRankOneDecisionTree n w).CorrectForRankOne := by
  classical
  intro Q
  change (QueryTree.readThen (denseCoefficientList n) (fun _ => 0)
      (rankOneDecisionFunction n w)).run Q = true ↔ IsFormalRankOne Q
  rw [QueryTree.run_readThen]
  have hread := QueryTree.readUpdates_eq_of_covers (denseCoefficientList n)
    (fun _ => 0) Q (by intro p; simp [denseCoefficientList])
  rw [hread]
  simp [rankOneDecisionFunction]

/-- The loader reads every coordinate exactly once on every input. -/
theorem exhaustiveRankOneDecisionTree_path (n w : ℕ)
    (Q : FormalQuadraticForm n w) :
    (exhaustiveRankOneDecisionTree n w).queriedCoordinates Q = denseCoefficientList n := by
  classical
  change (QueryTree.readThen (denseCoefficientList n) (fun _ => 0)
    (rankOneDecisionFunction n w)).queriedCoordinates Q = denseCoefficientList n
  exact QueryTree.queriedCoordinates_readThen _ _ _ _

/-- Every coefficient occurs on the loader's execution path. -/
theorem exhaustiveRankOneDecisionTree_readsEvery (n w : ℕ)
    (Q : FormalQuadraticForm n w) :
    (exhaustiveRankOneDecisionTree n w).ReadsEveryCoordinate Q := by
  intro p
  rw [exhaustiveRankOneDecisionTree_path]
  simp [denseCoefficientList]

/-- The exhaustive loader has exactly `n(n+1)/2` actual reads on every input. -/
theorem exhaustiveRankOneDecisionTree_depth (n w : ℕ) :
    (exhaustiveRankOneDecisionTree n w).worstCaseQueryDepth = n * (n + 1) / 2 := by
  classical
  have hlength (Q : FormalQuadraticForm n w) :
      ((exhaustiveRankOneDecisionTree n w).queriedCoordinates Q).length =
        n * (n + 1) / 2 := by
    rw [exhaustiveRankOneDecisionTree_path]
    change (Finset.univ.toList : List (CoefficientIndex n)).length = _
    rw [Finset.length_toList, Finset.card_univ, coefficientIndex_card]
  apply Nat.le_antisymm
  · apply QueryTree.worstCaseQueryDepth_le_of_forall
    intro Q
    exact (hlength Q).le
  · calc
      n * (n + 1) / 2 =
          ((exhaustiveRankOneDecisionTree n w).queriedCoordinates (fun _ => 0)).length :=
            (hlength _).symm
      _ ≤ _ := QueryTree.pathLength_le_worstCaseQueryDepth _ _

/-- Every one-dimensional form is formally rank one. -/
private theorem formalRankOne_of_dimension_one (w : ℕ)
    (Q : FormalQuadraticForm 1 w) : IsFormalRankOne Q := by
  refine ⟨(fun _ => Q s((0 : Fin 1), 0)), (fun _ => 1), ?_⟩
  funext p
  induction p using Sym2.ind with
  | _ i j =>
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i
      subst j
      simp [formalProduct_apply]

/-- A constant-true tree decides the one-dimensional predicate with no reads. -/
noncomputable def oneDimensionalDecisionTree (w : ℕ) :
    QueryTree (CoefficientIndex 1) (DyadicRing w) Bool :=
  .answer true

/-- Exact decision depth is zero when `n = 1`. -/
theorem rankOneDecisionDepth_one (w : ℕ) (_hw : 1 ≤ w) :
    ∃ tree : QueryTree (CoefficientIndex 1) (DyadicRing w) Bool,
      tree.CorrectForRankOne ∧ tree.worstCaseQueryDepth = 0 := by
  refine ⟨oneDimensionalDecisionTree w, ?_, ?_⟩
  · intro Q
    change (true = true ↔ IsFormalRankOne Q)
    constructor
    · intro _
      exact formalRankOne_of_dimension_one w Q
    · intro _
      rfl
  · simp [QueryTree.worstCaseQueryDepth, oneDimensionalDecisionTree,
      QueryTree.queriedCoordinates]

/-- The exact loader attains the decision-depth upper bound, and every correct
tree needs that many reads in the worst case when `n ≥ 2`. -/
theorem rankOneDecisionDepthOptimal (n w : ℕ) (hn : 2 ≤ n) (hw : 1 ≤ w) :
    (∃ tree : QueryTree (CoefficientIndex n) (DyadicRing w) Bool,
      tree.CorrectForRankOne ∧ tree.worstCaseQueryDepth = n * (n + 1) / 2) ∧
    (∀ tree : QueryTree (CoefficientIndex n) (DyadicRing w) Bool,
      tree.CorrectForRankOne → n * (n + 1) / 2 ≤ tree.worstCaseQueryDepth) := by
  constructor
  · exact ⟨exhaustiveRankOneDecisionTree n w,
      exhaustiveRankOneDecisionTree_correct n w,
      exhaustiveRankOneDecisionTree_depth n w⟩
  · intro tree hcorrect
    by_cases hn3 : 3 ≤ n
    · have hdistinct := denseQueryLowerBound hn3 hw tree hcorrect
      exact hdistinct.trans (QueryTree.distinctQueryCount_le_pathLength tree _ |>.trans
        (QueryTree.pathLength_le_worstCaseQueryDepth tree _))
    · have hnEq : n = 2 := by omega
      subst n
      have hreads := adaptive_twoDim_access_lower_bound hw tree hcorrect
      have hdistinct := QueryTree.distinctQueryCount_eq_card_of_readsEvery
        tree (qTwo w) hreads
      have hpath := QueryTree.distinctQueryCount_le_pathLength tree (qTwo w)
      have hworst := QueryTree.pathLength_le_worstCaseQueryDepth tree (qTwo w)
      have hcard : Fintype.card (CoefficientIndex 2) = 3 := by
        rw [coefficientIndex_card]
      have hthree : 3 ≤ tree.worstCaseQueryDepth := by
        calc
          3 = tree.distinctQueryCount (qTwo w) := (hdistinct.trans hcard).symm
          _ ≤ (tree.queriedCoordinates (qTwo w)).length := hpath
          _ ≤ tree.worstCaseQueryDepth := hworst
      simpa using hthree

/-- The factor vectors returned for the single coefficient of a
one-dimensional form. -/
def oneDimensionalFactors (w : ℕ) (a : DyadicRing w) :
    CoeffVector 1 w × CoeffVector 1 w :=
  ((fun _ => 1), (fun _ => a))

/-- A one-read constructive tree for `n = 1`. -/
def oneDimensionalFactorTree (w : ℕ) :
    QueryTree (CoefficientIndex 1) (DyadicRing w)
      (CoeffVector 1 w × CoeffVector 1 w) :=
  .query s((0 : Fin 1), 0) fun a => .answer (oneDimensionalFactors w a)

/-- The one-read tree returns factors for every one-dimensional form. -/
theorem oneDimensionalFactorTree_correct (w : ℕ) :
    (∀ Q : FormalQuadraticForm 1 w,
      formalProduct ((oneDimensionalFactorTree w).run Q).1
        ((oneDimensionalFactorTree w).run Q).2 = Q) := by
  intro Q
  funext p
  induction p using Sym2.ind with
  | _ i j =>
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i
      subst j
      simp [oneDimensionalFactorTree, oneDimensionalFactors, QueryTree.run,
        formalProduct_apply]

/-- On the zero form, the one-dimensional factor tree returns the canonical
factor pair `(1, 0)`. -/
theorem oneDimensionalFactorTree_zero (w : ℕ) :
    (oneDimensionalFactorTree w).run (fun _ => 0) =
      ((fun _ : Fin 1 => 1), fun _ => (0 : DyadicRing w)) := by
  simp [oneDimensionalFactorTree, oneDimensionalFactors, QueryTree.run]

/-- Every correct constructive one-dimensional tree needs a read on some
input; the explicit factor tree attains one read on every input. -/
theorem rankOneConstructiveQueryDepthOptimal (w : ℕ) (hw : 1 ≤ w) :
    (∃ tree : QueryTree (CoefficientIndex 1) (DyadicRing w)
        (CoeffVector 1 w × CoeffVector 1 w),
      (∀ Q, formalProduct ((tree.run Q).1) ((tree.run Q).2) = Q) ∧
        tree.run (fun _ => 0) =
          ((fun _ : Fin 1 => 1), fun _ => (0 : DyadicRing w)) ∧
        tree.worstCaseQueryDepth = 1) ∧
    (∀ tree : QueryTree (CoefficientIndex 1) (DyadicRing w)
        (CoeffVector 1 w × CoeffVector 1 w),
      (∀ Q, formalProduct ((tree.run Q).1) ((tree.run Q).2) = Q) →
        1 ≤ tree.worstCaseQueryDepth) := by
  constructor
  · refine ⟨oneDimensionalFactorTree w, oneDimensionalFactorTree_correct w,
      oneDimensionalFactorTree_zero w, ?_⟩
    apply Nat.le_antisymm
    · apply QueryTree.worstCaseQueryDepth_le_of_forall
      intro Q
      simp [oneDimensionalFactorTree, QueryTree.queriedCoordinates]
    · have hpath :
          ((oneDimensionalFactorTree w).queriedCoordinates (fun _ => 0)).length = 1 := by
        simp [oneDimensionalFactorTree, QueryTree.queriedCoordinates]
      calc
        1 = ((oneDimensionalFactorTree w).queriedCoordinates (fun _ => 0)).length :=
          hpath.symm
        _ ≤ _ := QueryTree.pathLength_le_worstCaseQueryDepth _ _
  · intro tree hcorrect
    cases tree with
    | answer factors =>
        let Qzero : FormalQuadraticForm 1 w := fun _ => 0
        let Qone : FormalQuadraticForm 1 w := fun _ => 1
        have hzero := hcorrect Qzero
        have hone := hcorrect Qone
        have hneq : (0 : DyadicRing w) ≠ 1 := by
          have hmod : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
          intro h
          have hval : ZMod.val (0 : ZMod (2 ^ w)) = ZMod.val 1 :=
            congrArg ZMod.val h
          rw [ZMod.val_zero, @ZMod.val_one (2 ^ w) ⟨hmod⟩] at hval
          exact Nat.zero_ne_one hval
        have hforms : Qzero = Qone := hzero.symm.trans hone
        have hbad : (0 : DyadicRing w) = 1 := by
          exact congrFun hforms s((0 : Fin 1), 0)
        exact (hneq hbad).elim
    | query i next =>
        have hpath :
            1 ≤ ((QueryTree.query i next).queriedCoordinates (fun _ => 0)).length := by
          simp [QueryTree.queriedCoordinates]
        exact hpath.trans
          (QueryTree.pathLength_le_worstCaseQueryDepth (QueryTree.query i next) _)

end Dyadic.RankOne
