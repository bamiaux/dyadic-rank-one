module

public import Dyadic.RankOne.Foundation
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-!
# Deterministic adaptive coefficient queries

The model permits repeated queries, data-dependent continuations, and early
answers. Query counts concern one path through the tree.
-/

namespace Dyadic.RankOne

/-- A deterministic adaptive decision tree. -/
inductive QueryTree (ι α β : Type) where
  | answer : β → QueryTree ι α β
  | query : ι → (α → QueryTree ι α β) → QueryTree ι α β

namespace QueryTree

/-- Evaluate a decision tree against an oracle. -/
def run : QueryTree ι α β → (ι → α) → β
  | .answer b, _ => b
  | .query i next, oracle => run (next (oracle i)) oracle

/-- The sequence of coordinates queried on one execution path. -/
def queriedCoordinates : QueryTree ι α β → (ι → α) → List ι
  | .answer _, _ => []
  | .query i next, oracle => i :: queriedCoordinates (next (oracle i)) oracle

/-- The number of distinct coordinates queried on one path. -/
def distinctQueryCount [DecidableEq ι]
    (tree : QueryTree ι α β) (oracle : ι → α) : ℕ :=
  (queriedCoordinates tree oracle).dedup.length

/-- If two oracles agree on the path taken by the first, the tree returns the
same answer on both. -/
theorem run_eq_of_eq_on_queried
    (tree : QueryTree ι α β) (x y : ι → α)
    (h : ∀ i ∈ queriedCoordinates tree x, y i = x i) :
    run tree y = run tree x := by
  induction tree generalizing x y with
  | answer b => rfl
  | query i next ih =>
      have hi : y i = x i := h i (by simp [queriedCoordinates])
      simp only [run, hi]
      apply ih (x i)
      intro j hj
      exact h j (by simp [queriedCoordinates, hj])

/-- If two oracles agree on the path taken by the first, the tree follows the
same path on both oracles. -/
theorem queriedCoordinates_eq_of_eq_on_queried
    (tree : QueryTree ι α β) (x y : ι → α)
    (h : ∀ i ∈ queriedCoordinates tree x, y i = x i) :
    queriedCoordinates tree y = queriedCoordinates tree x := by
  induction tree generalizing x y with
  | answer b => rfl
  | query i next ih =>
      have hi : y i = x i := h i (by simp [queriedCoordinates])
      simp only [queriedCoordinates, hi]
      congr 1
      apply ih (x i)
      intro j hj
      exact h j (by simp [queriedCoordinates, hj])

/-- Changing an unqueried coordinate does not change the tree's answer. -/
theorem run_eq_of_unqueried_coordinate [DecidableEq ι]
    (tree : QueryTree ι α β) (oracle : ι → α) (j : ι) (value : α)
    (hj : j ∉ queriedCoordinates tree oracle) :
    run tree (Function.update oracle j value) = run tree oracle := by
  apply run_eq_of_eq_on_queried
  intro i hi
  have hij : i ≠ j := by
    intro h
    subst i
    exact hj hi
  simp [Function.update, hij]

/-- A tree decides formal rank one exactly on every dense coefficient input. -/
def CorrectForRankOne
    (tree : QueryTree (CoefficientIndex n) (DyadicRing w) Bool) : Prop :=
  ∀ Q, tree.run Q = true ↔ IsFormalRankOne Q

/-- Every coordinate is queried along this execution path. -/
def ReadsEveryCoordinate (tree : QueryTree ι α β) (oracle : ι → α) : Prop :=
  ∀ i, i ∈ queriedCoordinates tree oracle

/-- A path that reads every element of a finite index type has exactly that
many distinct queries. -/
theorem distinctQueryCount_eq_card_of_readsEvery
    [Fintype ι] [DecidableEq ι]
    (tree : QueryTree ι α β) (oracle : ι → α)
    (h : tree.ReadsEveryCoordinate oracle) :
    tree.distinctQueryCount oracle = Fintype.card ι := by
  unfold distinctQueryCount
  rw [← List.card_toFinset]
  have hfin : (tree.queriedCoordinates oracle).toFinset = Finset.univ := by
    ext i
    simp [h i]
  rw [hfin, Finset.card_univ]

/-- Distinct coordinates on a path never outnumber the actual reads. -/
theorem distinctQueryCount_le_pathLength [DecidableEq ι]
    (tree : QueryTree ι α β) (oracle : ι → α) :
    tree.distinctQueryCount oracle ≤ (tree.queriedCoordinates oracle).length := by
  unfold distinctQueryCount
  exact (List.dedup_sublist _).length_le

/-- The worst-case number of actual reads on a finite oracle domain. -/
noncomputable def worstCaseQueryDepth [Fintype ι] [Fintype α]
    (tree : QueryTree ι α β) : ℕ := by
  classical
  exact Finset.univ.sup fun oracle : ι → α =>
    (tree.queriedCoordinates oracle).length

/-- Every particular path is bounded by the worst-case query depth. -/
theorem pathLength_le_worstCaseQueryDepth [Fintype ι] [Fintype α]
    (tree : QueryTree ι α β) (oracle : ι → α) :
    (tree.queriedCoordinates oracle).length ≤ tree.worstCaseQueryDepth := by
  classical
  change (tree.queriedCoordinates oracle).length ≤
    Finset.univ.sup (fun input : ι → α => (tree.queriedCoordinates input).length)
  exact Finset.le_sup (f := fun input : ι → α =>
    (tree.queriedCoordinates input).length) (Finset.mem_univ oracle)

/-- A uniform path bound is also a worst-case bound. -/
theorem worstCaseQueryDepth_le_of_forall [Fintype ι] [Fintype α]
    (tree : QueryTree ι α β) (bound : ℕ)
    (h : ∀ oracle, (tree.queriedCoordinates oracle).length ≤ bound) :
    tree.worstCaseQueryDepth ≤ bound := by
  classical
  change Finset.univ.sup (fun oracle : ι → α =>
    (tree.queriedCoordinates oracle).length) ≤ bound
  exact Finset.sup_le_iff.mpr fun oracle _ => h oracle

end QueryTree

end Dyadic.RankOne
