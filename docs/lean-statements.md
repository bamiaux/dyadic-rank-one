# Guide to the Lean statements

Start with [Challenge.lean](../Challenge.lean) for the definitions and statements.
[Solution.lean](../Solution.lean) supplies the proofs. The current
[Comparator configuration](../comparator.json) selects exactly these ten
theorems in `Dyadic.RankOne` and one supplied definition. Each oracle query returns one complete coefficient.
Depth counts repeated queries. The distinct-position bound counts each position once.

1. `qStar_isFormalRankOne` — For any dimension and width, the designated test form is a product. In dimensions at least three its two explicit factors are given in section 7 of the article.
2. `rankOneDecisionLowerBound` — For n ≥ 3 and w ≥ 1, every correct deterministic adaptive decision tree queries at least n(n+1)/2 distinct positions on that same input.
3. `QueryTree.queriedCoordinates_eq_of_eq_on_queried` — For an arbitrary query tree, agreement on the positions queried on one input preserves the entire ordered query list, including repeats.
4. `rankOneDecisionDepthOptimal` — For n ≥ 2 and w ≥ 1, a correct decision tree of worst-case depth n(n+1)/2 exists and every correct tree has at least that depth.
5. `rankOneDecisionDepth_one` — For n = 1 and w ≥ 1, a correct depth-zero decision tree exists. It always answers yes.
6. `rankOneConstructiveQueryDepthOptimal` — In dimension one at positive width, one query suffices to construct factors with the designated zero pair (1,0). Every correct constructor needs at least one query in the worst case, even without that convention.
7. `coupledNewton_iteration_contract` — At width w ≥ 1, let f(t) = At² + Bt + C with B odd. Start t at the low bit of C and u at one. If f(t) is initially even, after ⌈log₂ w⌉ coupled rounds, f(t) = 0 and u f′(t) = 1. The inverse update evaluates f′ at the updated t.
8. `rootFreeCriterion_iff` — The direct coefficient test in `Challenge.lean` accepts exactly the formal rank-one forms. It performs no root or inverse extraction.
9. `constructiveRankOneDecision_spec` — The supplied constructor returns factors exactly on positive instances, rejects exactly impossible forms, and returns `(X₀,0)` on zero.
10. `rootFreeCriterion_agrees` — The explicit Boolean test agrees on every input with the supplied constructor’s success flag.

## Constructor contract

The selected definition is `constructiveRankOneDecision`. Its value is left
unspecified in `Challenge.lean` and supplied in `Solution.lean`. Its exact
signature is paired with `RankOneDecisionSpec`; the theorem constrains it for
every positive dimension, width and input, including zero. Factor pairs need
not be unique, while zero has the specified canonical output. The interface
checks extensional correctness, not a one-candidate strategy or an execution
cost.

## Beyond the comparison

**Additional library guarantees.** The library proves complete one-candidate
factorization and two explicit RAM programs. The
[Boolean algorithm](../Dyadic/RankOne/RootFree.lean) executes neither root
extraction nor inversion; its existence proofs may use both. The
[constructor](../Dyadic/RankOne/Constructive.lean) checks a single proposed pair
before emitting coordinates. RAM bounds and execution traces remain library
results outside the selected declarations.

The two RAM programs take O(n² + log w) instructions with unit-cost w-bit
modular arithmetic and O(log(n+w))-bit control registers. Their 25 writable words
exclude packed input, fixed code and output. They may reread coefficients.
The exact oracle upper bound allows an N-word buffer for N = n(n+1)/2.
We claim neither bit complexity nor a matching lower bound in log w.

See the [claim index](claims-and-costs.md) for the corresponding Lean declarations and assumptions.

## Provenance and review

The manuscript and Lean development jointly present the results. Neither is
an independent prior source for the other. The [literature search](literature-search.md)
found no earlier recognition algorithm with all the guarantees described in
Section 2 among the works examined. Literature novelty and historical priority
remain unknown.

**AI disclosure.** AI systems generated the mathematical arguments, algorithmic constructions, Lean formalizations and manuscript. An AI cross-review checked the root-free criterion, constructor contract and their Challenge/Lean/manuscript correspondence. Benoît Amiaux initiated and coordinated the project, specified its objectives, organized cross-model reviews and required machine verification of the formal results. No independent human mathematical review has been conducted. The coordinator does not claim independent derivation or full mathematical understanding of the proofs.

This disclosure is consistent with the metadata: the human author and maintainer
is Benoît Amiaux; automated systems are credited under `automation`, not as
authors. The model record is partial because earlier session records are
incomplete.
