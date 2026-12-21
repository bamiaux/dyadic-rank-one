module

public import Dyadic.RankOne.DecisionTree
public import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dense deterministic query lower bound

The witness and sensitivity argument are independent of any solver or cost
semantics. The lower bound is for exact deterministic adaptive coefficient
query trees.
-/

namespace Dyadic.RankOne

/-- The left factor in the dense lower-bound witness. -/
def qStarLeft (n w : ℕ) : CoeffVector n w :=
  fun i => if i.val = 1 ∨ i.val = 2 then 1 else 0

/-- The right factor in the dense lower-bound witness. -/
def qStarRight (n w : ℕ) : CoeffVector n w :=
  fun i => if i.val = 0 ∨ i.val = 1 ∨ i.val = 2 then 1 else 0

/-- The coefficientwise-sensitive rank-one input, used for `n ≥ 3`. -/
def qStar (n w : ℕ) : FormalQuadraticForm n w :=
  formalProduct (qStarLeft n w) (qStarRight n w)

/-- Increment exactly one dense coefficient by one. -/
def addOneAtCoefficient (Q : FormalQuadraticForm n w)
    (p : CoefficientIndex n) : FormalQuadraticForm n w :=
  Function.update Q p (Q p + 1)

@[simp]
theorem addOneAtCoefficient_apply_same (Q : FormalQuadraticForm n w)
    (p : CoefficientIndex n) :
    addOneAtCoefficient Q p p = Q p + 1 := by
  simp [addOneAtCoefficient]

@[simp]
theorem addOneAtCoefficient_apply_ne (Q : FormalQuadraticForm n w)
    {p q : CoefficientIndex n} (h : q ≠ p) :
    addOneAtCoefficient Q p q = Q q := by
  simp [addOneAtCoefficient, h]

/-- The witness is formally rank one. -/
theorem qStar_isFormalRankOne_core (n w : ℕ) :
    IsFormalRankOne (qStar n w) :=
  ⟨qStarLeft n w, qStarRight n w, rfl⟩

-- Substitution Xᵢ ↦ X_{f(i)} collects coefficients along fibres.
private def collect {α β : Type} [Fintype α] [DecidableEq β]
    (f : α → β) (u : α → DyadicRing w) (b : β) : DyadicRing w :=
  ∑ a with f a = b, u a

private theorem collect_comp {α β γ : Type} [Fintype α] [Fintype β]
    [DecidableEq β] [DecidableEq γ] (f : α → β) (g : β → γ)
    (u : α → DyadicRing w) :
    collect g (collect f u) = collect (g ∘ f) u := by
  funext c
  simp only [collect, Finset.sum_filter, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ h
    simp [Ne.symm h]
  · simp

-- The ordered pairs above s(i,j) form a singleton on the diagonal.
-- Collecting before or after substitution therefore handles collisions too.
private theorem product_as_sum (u v : CoeffVector n w) :
    formalProduct u v = collect (fun p : Fin n × Fin n => s(p.1,p.2))
      (fun p => u p.1 * v p.2) := by
  funext p
  induction p using Sym2.ind with
  | _ i j =>
    have hf : (Finset.univ.filter fun p : Fin n × Fin n => s(p.1,p.2) = s(i,j)) =
        {(i,j), (j,i)} := by
      ext ⟨x,y⟩
      simp
    rw [collect, hf, formalProduct_apply]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]

private theorem collect_product {m : ℕ} (f : Fin n → Fin m)
    (u v : CoeffVector n w) :
    collect (Sym2.map f) (formalProduct u v) =
      formalProduct (collect f u) (collect f v) := by
  rw [product_as_sum, collect_comp, product_as_sum]
  have ht : (fun p : Fin m × Fin m => collect f u p.1 * collect f v p.2) =
      collect (Prod.map f f) (fun p : Fin n × Fin n => u p.1 * v p.2) := by
    funext p
    have hf : (Finset.univ.filter fun q : Fin n × Fin n => Prod.map f f q = p) =
        (Finset.univ.filter fun i => f i = p.1) ×ˢ (Finset.univ.filter fun j => f j = p.2) := by
      ext ⟨i,j⟩
      cases p
      simp
    simp only [collect, hf, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [ht, collect_comp]
  rfl

private theorem collect_toggle {m : ℕ} (f : Fin n → Fin m)
    (Q : FormalQuadraticForm n w) (p : CoefficientIndex n) :
    collect (Sym2.map f) (addOneAtCoefficient Q p) =
      addOneAtCoefficient (collect (Sym2.map f) Q) (Sym2.map f p) := by
  have he (q : CoefficientIndex n) : addOneAtCoefficient Q p q =
      Q q + if q = p then 1 else 0 := by
    by_cases h : q = p <;> simp [h]
  funext q
  simp only [collect, he, Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases h : q = Sym2.map f p
  · subst q
    simp [collect]
  · simp [collect, h, Ne.symm h]

private def collapse (i : Fin n) : Fin 3 :=
  if h : i.val < 3 then ⟨i.val, h⟩ else 0

private theorem collapse_supported (hn : 3 ≤ n) (u : CoeffVector n w)
    (hu : ∀ i, 3 ≤ i.val → u i = 0) (j : Fin 3) :
    collect collapse u j = u (Fin.castLE hn j) := by
  unfold collect
  apply Finset.sum_eq_single
  · intro i hi hne
    apply hu
    by_contra! h
    have hij := (Finset.mem_filter.mp hi).2
    simp [collapse, h] at hij
    exact hne (Fin.ext (congrArg (@Fin.val 3) hij))
  · intro h
    exfalso
    apply h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [collapse]⟩

private theorem collapse_star (hn : 3 ≤ n) :
    collect (Sym2.map collapse) (qStar n 1) = qStar 3 1 := by
  unfold qStar
  rw [collect_product]
  have hl : collect collapse (qStarLeft n 1) = qStarLeft 3 1 := by
    funext j
    rw [collapse_supported hn _ (by intro i hi; simp [qStarLeft, show i.val ≠ 1 by omega,
      show i.val ≠ 2 by omega])]
    rfl
  have hr : collect collapse (qStarRight n 1) = qStarRight 3 1 := by
    funext j
    rw [collapse_supported hn _ (by intro i hi; simp [qStarRight, show i.val ≠ 0 by omega,
      show i.val ≠ 1 by omega, show i.val ≠ 2 by omega])]
    rfl
  rw [hl, hr]

private abbrev F₂ := DyadicRing 1

-- Compare the six formal coefficients with (0,1,1,1,1,0).
private def distance3 (a b c d e f : F₂) : ℕ :=
  (if a = 0 then 0 else 1) + (if b = 1 then 0 else 1) +
  (if c = 1 then 0 else 1) + (if d = 1 then 0 else 1) +
  (if e = 1 then 0 else 1) + (if f = 0 then 0 else 1)

private def distanceFromStar (Q : FormalQuadraticForm 3 1) : ℕ :=
  distance3 (Q s(0,0)) (Q s(1,1)) (Q s(2,2)) (Q s(0,1)) (Q s(0,2)) (Q s(1,2))

private theorem three_toggle (i j : Fin 3) (u v : CoeffVector 3 1) :
    formalProduct u v ≠ addOneAtCoefficient (qStar 3 1) s(i,j) := by
  have hp (a b c x y z : F₂) :
      distance3 (a * x) (b * y) (c * z) (a * y + b * x) (a * z + c * x) (b * z + c * y) ≠ 1 := by
    decide +revert
  have ht : ∀ i j : Fin 3, i ≤ j →
        distanceFromStar (addOneAtCoefficient (qStar 3 1) s(i,j)) = 1 := by
    decide
  intro h
  apply hp (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
  change distanceFromStar (formalProduct u v) = 1
  rw [h]
  rcases le_total i j with hij | hji
  · exact ht i j hij
  · rw [Sym2.eq_swap]
    exact ht j i hji

/-- Reduce coefficients from width `w` to width one. -/
private def reduceWidthOne (hw : 1 ≤ w) : DyadicRing w →+* DyadicRing 1 :=
  ZMod.castHom (Nat.pow_dvd_pow 2 hw) _

private def reduceVectorOne (hw : 1 ≤ w) (v : CoeffVector n w) :
    CoeffVector n 1 :=
  fun i => reduceWidthOne hw (v i)

private def reduceFormOne (hw : 1 ≤ w) (Q : FormalQuadraticForm n w) :
    FormalQuadraticForm n 1 :=
  fun p => reduceWidthOne hw (Q p)

private theorem reduceFormOne_formalProduct (hw : 1 ≤ w)
    (u v : CoeffVector n w) :
    reduceFormOne hw (formalProduct u v) =
      formalProduct (reduceVectorOne hw u) (reduceVectorOne hw v) := by
  funext p
  induction p using Sym2.ind with
  | _ i j =>
      by_cases hij : i = j <;>
        simp [reduceFormOne, reduceVectorOne, formalProduct_apply, hij]

private theorem reduceFormOne_qStar (hw : 1 ≤ w) :
    reduceFormOne hw (qStar n w) = qStar n 1 := by
  rw [qStar, reduceFormOne_formalProduct]
  congr 1 <;> funext i <;>
    simp [reduceVectorOne, reduceWidthOne, qStarLeft, qStarRight]

private theorem reduceFormOne_addOneAtCoefficient (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) (p : CoefficientIndex n) :
    reduceFormOne hw (addOneAtCoefficient Q p) =
      addOneAtCoefficient (reduceFormOne hw Q) p := by
  funext q
  by_cases hqp : q = p
  · subst q
    simp only [reduceFormOne, addOneAtCoefficient_apply_same]
    simp
  · simp [addOneAtCoefficient, reduceFormOne, hqp]

-- Collapse every extra variable onto X₀. Even a cross between two
-- extra variables contributes exactly one copy of X₀².
private theorem qStar_single_toggle_not_rank_one_over_F2
    (hn : 3 ≤ n) (i j : Fin n) :
    ¬ IsFormalRankOne (addOneAtCoefficient (qStar n 1) s(i, j)) := by
  rintro ⟨u, v, h⟩
  have he := congrArg (collect (Sym2.map collapse)) h
  rw [collect_product, collect_toggle, collapse_star hn] at he
  exact three_toggle (collapse i) (collapse j) _ _ he

/-- Every single coefficient increment of `qStar` is nonfactorable at every
positive width, since any factorization reduces to width one. -/
theorem qStar_coefficientwise_sensitive
    (hn : 3 ≤ n) (hw : 1 ≤ w) (p : CoefficientIndex n) :
    ¬ IsFormalRankOne (addOneAtCoefficient (qStar n w) p) := by
  rintro ⟨u, v, hfactor⟩
  have hred := congrArg (reduceFormOne hw) hfactor
  rw [reduceFormOne_formalProduct, reduceFormOne_addOneAtCoefficient,
    reduceFormOne_qStar] at hred
  induction p using Sym2.ind with
  | _ i j =>
      exact qStar_single_toggle_not_rank_one_over_F2 hn i j
        ⟨reduceVectorOne hw u, reduceVectorOne hw v, hred⟩

/-- An exact adaptive tree must query every coefficient on `qStar`: an
unqueried coordinate could be incremented without changing the execution. -/
theorem adaptive_dense_access_lower_bound
    (hn : 3 ≤ n) (hw : 1 ≤ w)
    (tree : QueryTree (CoefficientIndex n) (DyadicRing w) Bool)
    (hcorrect : tree.CorrectForRankOne) :
    tree.ReadsEveryCoordinate (qStar n w) := by
  intro p
  by_contra hp
  have hsame := QueryTree.run_eq_of_unqueried_coordinate
    tree (qStar n w) p (qStar n w p + 1) hp
  have hbase : tree.run (qStar n w) = true :=
    (hcorrect (qStar n w)).2 (qStar_isFormalRankOne_core n w)
  have hchanged :
      tree.run (addOneAtCoefficient (qStar n w) p) = true := by
    calc
      tree.run (addOneAtCoefficient (qStar n w) p) =
          tree.run (Function.update (qStar n w) p (qStar n w p + 1)) := rfl
      _ = tree.run (qStar n w) := hsame
      _ = true := hbase
  exact qStar_coefficientwise_sensitive hn hw p
    ((hcorrect (addOneAtCoefficient (qStar n w) p)).1 hchanged)

/-- The number of unordered pairs with repetition on `Fin n`. -/
theorem coefficientIndex_card (n : ℕ) :
    Fintype.card (CoefficientIndex n) = n * (n + 1) / 2 := by
  rw [Sym2.card]
  simp [Nat.choose_two_right, Nat.mul_comm]

/-- The two-dimensional all-one coefficient form. -/
def qTwo (w : ℕ) : FormalQuadraticForm 2 w := fun _ => 1

/-- A factorable neighbor of `qTwo`: zero one diagonal, or raise the cross
coefficient from one to two. -/
noncomputable def qTwoNeighbor (w : ℕ) (p : CoefficientIndex 2) :
    FormalQuadraticForm 2 w :=
  Function.update (qTwo w) p (if p.IsDiag then 0 else 2)

private theorem qTwo_not_rank_one_width_one :
    ¬ IsFormalRankOne (qTwo 1) := by
  rintro ⟨u, v, h⟩
  have bad (a b c d : DyadicRing 1) :
      ¬ (a * b = 1 ∧ c * d = 1 ∧ a * d + c * b = 1) := by decide +revert
  exact bad (u 0) (v 0) (u 1) (v 1)
    ⟨congrFun h s(0,0), congrFun h s(1,1), congrFun h s(0,1)⟩

private theorem qTwo_not_rank_one (hw : 1 ≤ w) :
    ¬ IsFormalRankOne (qTwo w) := by
  rintro ⟨u, v, hfactor⟩
  have hred := congrArg (reduceFormOne hw) hfactor
  have hq : reduceFormOne hw (qTwo w) = qTwo 1 := by
    funext p
    change reduceWidthOne hw 1 = 1
    exact map_one (reduceWidthOne hw)
  rw [reduceFormOne_formalProduct, hq] at hred
  exact qTwo_not_rank_one_width_one
    ⟨reduceVectorOne hw u, reduceVectorOne hw v, hred⟩

/-- Every one-coordinate neighbor of `qTwo` is formally rank one. -/
theorem qTwo_neighbor_isFormalRankOne (w : ℕ) (p : CoefficientIndex 2) :
    IsFormalRankOne (qTwoNeighbor w p) := by
  classical
  induction p using Sym2.ind with
  | _ i j =>
      fin_cases i <;> fin_cases j
      · refine ⟨(fun k => if k.val = 1 then 1 else 0), (fun _ => 1), ?_⟩
        funext q
        induction q using Sym2.ind with
        | _ a b => fin_cases a <;> fin_cases b <;>
          simp [qTwoNeighbor, qTwo, formalProduct_apply, Function.update]
      · refine ⟨(fun _ => 1), (fun _ => 1), ?_⟩
        funext q
        induction q using Sym2.ind with
        | _ a b => fin_cases a <;> fin_cases b <;>
          simp [qTwoNeighbor, qTwo, formalProduct_apply, Function.update] <;> ring
      · refine ⟨(fun _ => 1), (fun _ => 1), ?_⟩
        funext q
        induction q using Sym2.ind with
        | _ a b => fin_cases a <;> fin_cases b <;>
          simp [qTwoNeighbor, qTwo, formalProduct_apply, Function.update] <;> ring
      · refine ⟨(fun k => if k.val = 0 then 1 else 0), (fun _ => 1), ?_⟩
        funext q
        induction q using Sym2.ind with
        | _ a b => fin_cases a <;> fin_cases b <;>
          simp [qTwoNeighbor, qTwo, formalProduct_apply, Function.update]

/-- An exact decision tree must query every coefficient on `qTwo`. -/
theorem adaptive_twoDim_access_lower_bound
    (hw : 1 ≤ w)
    (tree : QueryTree (CoefficientIndex 2) (DyadicRing w) Bool)
    (hcorrect : tree.CorrectForRankOne) :
    tree.ReadsEveryCoordinate (qTwo w) := by
  intro p
  by_contra hp
  have hsame := QueryTree.run_eq_of_unqueried_coordinate
    tree (qTwo w) p (if p.IsDiag then 0 else 2) hp
  have hbase : tree.run (qTwo w) = false := by
    cases hrun : tree.run (qTwo w) with
    | false => rfl
    | true => exact False.elim (qTwo_not_rank_one hw ((hcorrect (qTwo w)).mp hrun))
  have hchanged : tree.run (qTwoNeighbor w p) = true := by
    have hfac := qTwo_neighbor_isFormalRankOne w p
    exact (hcorrect (qTwoNeighbor w p)).2 hfac
  have heq : qTwoNeighbor w p = Function.update (qTwo w) p
      (if p.IsDiag then 0 else 2) := rfl
  rw [heq, hsame] at hchanged
  rw [hbase] at hchanged
  contradiction

/-- Every exact deterministic adaptive coefficient-query tree reads at least
`n(n+1)/2` distinct coefficients on `qStar` when `n ≥ 3` and `w ≥ 1`. -/
theorem denseQueryLowerBound
    (hn : 3 ≤ n) (hw : 1 ≤ w)
    (tree : QueryTree (CoefficientIndex n) (DyadicRing w) Bool)
    (hcorrect : tree.CorrectForRankOne) :
    tree.distinctQueryCount (qStar n w) ≥ n * (n + 1) / 2 := by
  rw [QueryTree.distinctQueryCount_eq_card_of_readsEvery tree (qStar n w)
    (adaptive_dense_access_lower_bound hn hw tree hcorrect)]
  exact (coefficientIndex_card n).ge

end Dyadic.RankOne
