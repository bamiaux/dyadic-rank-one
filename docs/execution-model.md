# Source execution and resource bounds

The source model counts charged operations, logical coefficient reads and peak
auxiliary words. It allows repeated reads. Write `N(n) = n * (n + 1) / 2` for the
number of unordered coefficient positions. The [RAM proofs](ram-certification.md)
add explicit address arithmetic and instruction traces.

## Root-free decision

`decideRankOne_iff` proves that the Boolean test accepts exactly the formal
products of two linear forms. `decideRankOne_eq_isSome` proves that it agrees
with the constructive solver’s success flag.
The `decideRankOneExecute_contract`
source execution returns only a Boolean: at most
`362 * (n*n + Nat.clog 2 w)` charged steps, `3 + 4*n + 10*N(n)` logical
coefficient reads, and 37 auxiliary words for `n,w ≥ 1`.

## Constructing a factor pair

The constructive regression script checks a nontrivial square modulo 16,
its content-scaled form, positive diagonal square content, residual widths one
and two, and rejection of $X^2+Y^2$ modulo four. Candidate construction retains
the already computed content and branch; coordinate evaluation consumes the
active form without repeating the global content scan. The diagonal square
root path reconstructs directly from diagonal coefficients at residual width
one, uses the canonical root/inverse pair `(1, 1)` at width two, and invokes
an additional coupled Newton execution only at residual widths at least three.
This is separate from inversion of the diagonal pivot.

The odd-cross completeness proof reconstructs factors directly from the
polar row for any root with invertible derivative; it does not normalize a
factor witness. In the even-cross diagonal branch, the centered row satisfies
`2C = L_i • M + M_i • L` and
`C ⊙ C − P[i,i] • P = (M_i • L − C) ⊙ (M_i • L − C)` without cancelling
two. The article gives the coefficient identities and checked examples;
`scripts/constructive_exhaustive.lean` guards those examples.

## Content and trailing zeros

Dense content is computed by one OR-fold over unordered coefficients followed
by bounded CTZ search. The result is proved equal to the valuation-minimum
reference definition. Branch selection and candidate verification use the
same allocation-free triangular traversal; its update count is proved at most
`n²`. The composed end-to-end source execution and its explicit bounds are
certified below.

`Dyadic.RankOne.ctzExecute` provides a separate fuelled CTZ source
execution for an input word `x < 2^w`. Its checked contract equates its result
with `ctzBounded`, bounds its recorded charge by `7 + 17 * Nat.clog 2 w`,
and bounds its phase-composed source accounting by eight words. Search-control
and data intermediates stay within their stated widths; the zero case and
strict midpoint bound avoid shifts by the physical width. The source accounting
assumes reuse of named control and temporary slots. It does not prove a Lean
compiler allocation bound or a machine RAM realization. This component is wired
into the solver's content computation and end-to-end source bound below. A
separate fixed [word-RAM execution](ram-certification.md) is certified separately; neither model prices
bit operations, hardware cycles, or compiled Lean allocation.

`just ctz-check` exhaustively compares the executable CTZ result with its
reference for every word at widths 0, 1, 3, 5, and 8. This regression supplements
the general Lean correctness theorem.

## Triangular traversal

The charged triangular traversal proves exactly `N(n) = n * (n + 1) / 2`
updates, with the same order as `triangleFold`. Its conditional source
contract bounds steps by `6 + 11 * n + (5 + C) * N(n)` and peak storage by
`6 + A + B` words. The update contract supplies the accumulator footprint
bound `A`, step bound `C`, and additional live storage bound `B` including
replacement overlap. It also supplies preservation of the accumulator
invariant and agreement with the mathematical update.

The concrete OR instance proves `N(n)` immutable logical coefficient reads,
at most `6 + 11 * n + 8 * N(n)` source steps, and at most nine live auxiliary
words. These bounds use indexed reads and word OR as source primitives.
Concrete address calculation and host allocation are outside this source model;
the [word-RAM model](ram-certification.md) separately charges its address instructions and
indexed loads.

`executeFormContent` composes that single OR scan with one `ctzExecute` call.
Its source contract proves the result equals `formContentFast` and the
reference content, performs exactly `N(n)` logical reads, uses at most
`14 + 11*n + 8*N(n) + 17*Nat.clog 2 w` charged steps, and peaks at nine
auxiliary words. The added step is an explicit aggregate-to-CTZ handoff.
Triangle-local slots end before CTZ begins, while the aggregate value occupies
CTZ's retained input slot. The proof also carries CTZ's bounded control and
safe-shift trace. These are abstract source bounds, and this phase is
composed into the end-to-end source theorem below. The separate [word-RAM program](ram-certification.md) charges address calculations and indexed input loads at the
instruction level; physical allocation and compiled Lean heap use remain
outside both models.

## Diagonal scans and pivot selection

`DiagonalExecution.lean` defines a reusable ordered one-dimensional diagonal
fold. Its update contract ties the returned accumulator, invariant, charged
steps, temporary-word bound and logical reads to the same callback execution.
For `n` diagonals, `diagonalExecute_spec` proves the ordered fold result,
exactly `n` updates, at most `5 + (4 + C)*n` steps, and peak storage at most
`3 + A + B` words. The control indices stay in `[0,n]` and fit within
`Nat.clog 2 (n+1)` bits.

`executeDiagonalContent_contract` proves one diagonal OR scan followed by one
CTZ search. It returns `diagonalContent`, performs exactly `n` logical reads,
uses at most `13 + 7*n + 17*Nat.clog 2 m` charged steps, and peaks at eight
auxiliary words. The diagonal OR fold is proved equal to `diagonalBits` by
`triangleFold_diagonal` and `diagonalBits_eq_diagonalFold`; off-diagonal
zero contributions leave the accumulator unchanged.

The ordered selectors `firstOddDiagonalExecute_contract` and
`firstMinDiagonalExecute_contract` prove their prefix property: every earlier
index failed the predicate. They use exactly `n` logical reads in this
full-pass implementation. Odd selection costs at most `5 + 10*n` steps and
six words; exact-valuation selection costs at most `5 + 21*n` steps and eight
words, including its retained target valuation. `valuationMatchSafe_eq_fast`
shows the guarded final-bit check preserves `valuationMatchFast`; at `d+1=m`
it tests nonzero instead of shifting by the physical width. The order bridge
`triangleFindDiagonal_eq_diagonalFold` connects both scans to the existing
`triangleFindDiagonal?` reference.

`executeDiagonalContentMinimumPivot_contract` composes one diagonal content
execution with one minimum-valuation scan. It proves exact semantic agreement
with `firstMinDiagonal? S (diagonalContent S)`, exactly `2*n` logical reads,
at most `19 + 28*n + 17*Nat.clog 2 m` charged steps, and peak storage of eight
words. The content word remains live as the selector's target; the selector
contract includes that retained word. These are abstract source-model bounds.
They exclude concrete address calculation and compiled Lean allocation; they
are composed with branch selection, Newton setup and candidate execution in
the end-to-end source theorem below. The word-RAM refinement has a separate
[contract](ram-certification.md), with its own instruction, load, control and footprint bounds.

## Candidate evaluation

`CandidateExecution.lean` certifies candidate verification and emission for a fixed
precomputed `CandidateBranch`. `activeCoefficientExecute_contract` charges
each original input coefficient access and its exact active-width reduction.
`evalLMExecute_contract` proves on-demand coordinate evaluation for the
odd-cross, diagonal-zero, and diagonal-square branches, with at most 57 charged
steps, five original reads, and 20 temporary words per coordinate. The
diagonal-square branch guards exact division at the full residual width, and
the half operation uses the width-safe implementation. The phase requires
`e ≤ w` and `e < w`, which prove that active width `w-e` is positive. Zero-form
dispatch is handled by the composed end-to-end solver below; width-zero
behavior remains outside the positive-width contract.

The local schedule is checkable from its component contracts: active access is
4 steps / 1 read / 2 words; doubled access is at most 6 / 1 / 2; center access
is at most 7 / 1 / 3; and one requested square-target coefficient is at most
30 / 4 / 10. The odd-cross evaluator composes three accesses and its arithmetic
for at most 23 steps / 3 reads / 12 words. The diagonal-zero evaluator is at
most 9 / 1 / 6. The diagonal-square evaluator composes one square-target
access, guarded exact division, cached width setup, conditional doubling or
halving, lifts, and one center access for at most 57 / 5 / 20. The cached
setup charges the three scalar width operations (`w-e`, doubled content, and
residual subtraction) once, plus one residual-width comparison and its
dispatch. On the residual-one path it skips pivot comparison, doubling,
halving, and root multiplication; otherwise it charges each operation that
the selected branch performs. Thus the uniform evaluator contract takes
maxima over the three branches instead of assuming a callback cost.

### Checking before emission

`candidateCheckExecute_contract` reuses that evaluator in the upper-triangular
verification loop. It performs exactly `N(n) = n*(n+1)/2` coefficient checks,
uses at most `11*N(n)` logical input reads, at most
`6 + 11*n + 131*N(n)` charged steps, and peaks at 47 auxiliary words. The
callback frame charges 40 words (32 local evaluator/product temporaries and
eight retained branch/context words); the traversal adds six control words
and one Boolean accumulator. A diagonal update costs at most 69 steps and six
reads; an off-diagonal update costs at most 126 steps and eleven reads. The
eight-step suffix charges branch selection, products/sum, comparison, Boolean
combination and return. `candidateEmitExecute_contract` emits exactly
`n` coordinate pairs in increasing index order, at most five logical reads
and 65 charged steps per coordinate plus five fixed steps, with a 38-word
peak. The loop visits coordinates in descending order and prepends each pair,
which gives the ascending final payload directly; it never materializes
intermediate factor vectors.

The composed `candidatePhaseExecute_contract` runs the verifier once and
emits only after acceptance. For `N(n)` above, it proves exactly `N(n)` checks,
at most `5*n + 11*N(n)` logical input reads, at most
`13 + 76*n + 131*N(n)` charged steps, and at most 47 auxiliary words. The
step bound is the verifier bound plus emission's `5 + 65*n` and two
check/return handoff steps. During successful handoff the decision bit remains
live, so the emitter phase is charged at `38 + 1` words; the maximum with the
47-word verifier phase remains 47. Successful output performs `2*n` logical
writes and contains exactly `n` pairs; rejection emits no pairs. The
`factorRankOne_candidatePhase_bridge` and
`factorRankOne_candidateReject` connect these outcomes with the existing
solver continuation and its eager output sequence while leaving branch
selection and scalar Newton proofs intact.

These are abstract source-model bounds for a supplied branch. They exclude
immutable input and final output storage, and count a bounded ring operation,
indexed coefficient access, and output write as fixed-cost source primitives.
They do not bound bit-operation cost, concrete address calculation, compiled
Lean heap allocation, branch selection, or the Newton work that produces the
branch. The read counter is a logical access count and may count repeated reads
of one coordinate; it is not the number of distinct oracle queries. The input
domain contains only `N(n)` coordinates, while concrete RAM addressing and
physical load costs are outside this source model. Branch selection and Newton
setup are certified separately in `ParameterBranchExecution.lean`, and the
zero-form/active composition is certified in
`ParameterSolverExecution.lean`. See [RAM certification](ram-certification.md) for the machine implementation.

## Parameter selection

`ParameterBranchExecution.lean` certifies the active-width parameter selection
used for `e < w`, with `m = w - e` and `P = activeFormAt Q e he`. The scalar
helpers have unconditional contracts: `inverseScalarExecute_contract` proves
`29 + 56 * Nat.clog 2 m` charged steps (the Newton execution plus one
call/return handoff), peak at most 13, and exactly one Newton call;
`oddCrossNewtonExecute_contract` proves `30 + 56 * Nat.clog 2 m` steps (plus
negating `b`), peak at most 13, and exactly one call; and
`oddSquareDataExecute_cost` proves at most `39 + 56 * Nat.clog 2 m` steps and
peak at most 18, with at most one Newton call (zero at residual widths at
most two). Newton counts are composed from these executed helpers through
branch selection, never reconstructed from a width hypothesis in the parent.
`oddSquareDataExecute_value` and
`oddSquareDataExecute_inverse_heq` tie the computed inverse to the reference
Newton-square data. `computeBranchExecute_value` proves exact `Option`
equality with `computeBranch (activeFormAt Q e he)`, including selected
indices, stored inverses, half-content and residual root inverse.
`computeBranchExecute_resource_bounds` proves at most
`160 + 115*n + 14*N(n) + 129*Nat.clog 2 w` charged steps, at most
`5 + 9*n + N(n)` logical reads, peak at most 39 auxiliary words, and at most
two Newton calls on every path. The control charges are itemized in the
`computeBranchExecute` schedule: option matches and projections, per-call
dispatch, the `d = m` and parity tests, `s := d / 2`, residual-width
arithmetic `m - (s + s)`, branch packing and returns are each charged once
on the path that executes them (odd-cross suffix 10, fall-through setup 8,
diagonal-zero suffix 5, odd-`d` suffix 6, before-minimum setup 7,
minimum-`none` suffix 3, diagonal-square suffix 10); proof terms are not
charged. The diagonal-zero test is performed before the
odd diagonal-content rejection, and the residual-width-small branch avoids a
Newton call. `computeParamsAtExecute_contract` packages the zero-width return
and the active branch to prove exact equality with `computeParamsAt`, at most
`162 + 115*n + 14*N(n) + 129*Nat.clog 2 w` steps, at most `5 + 9*n + N(n)`
reads, peak at most `paramsAtReservedWords = 43`, and at most two Newton calls.

## End-to-end execution

`ParameterSolverExecution.lean` certifies the zero-form emitter and the
end-to-end composition. `zeroEmitExecute_contract` proves the descending
canonical emitter returns exactly `n` ordered pairs, performs `2 + 5*n`
charged steps, reads zero original coefficients, uses at most
`zeroEmitFrameWords = 8` words, performs `2*n` output writes and `n`
iterations. `zeroEmitExecute_eq_orderedPairs` identifies its payload with
`orderedPairs (canonicalFirstBasis n w) 0`, including `n = 1`.
`candidateEmitExpected_eq_orderedPairsPrefix` matches the candidate emitter's
expected payload with the same ordered coordinate encoding.

The branch-by-branch source costs and live-word reservations are:

| Stage or branch | Charged steps | Logical reads | Peak/live auxiliary words |
| --- | --- | --- | --- |
| Form content scan (`executeFormContent_contract`) | `14 + 11*n + 8*N + 17*clog w` | `N` | `9` |
| Zero-form tail `e = w` (`zeroEmitExecute_contract`) | `2 + 5*n` | `0` | emitter `8`; with retained content scalar and 4 dispatch words, `13` |
| Active `computeParamsAtExecute_contract` | `162 + 115*n + 14*N + 129*clog w` | `5 + 9*n + N` | `43`; with retained content scalar and 4 dispatch words, `48` |
| Candidate phase (`candidatePhaseExecute_contract`) | `13 + 76*n + 131*N` | `5*n + 11*N` | `47`; with retained content scalar, 6 branch words and 4 dispatch words, `58` |
| Outer dispatch and handoffs | `2` content dispatch, `2` params call, `2` reject/phase handoff | `0` | included in the path frames above |

For a zero form (`e = w`), the composed charged target is
`(14 + 11*n + 8*N + 17*clog w) + 2 + (2 + 5*n) = 18 + 16*n + 8*N + 17*clog w`
(conservatively bounded by the general bound below), with `N` reads, peak at
most `58` words, and `2*n` output writes. For `e < w`, the checker emits only
after acceptance; rejection performs no writes. Composing content, parameters
and candidate execution gives the single public theorem
`factorRankOneExecute_contract`: the observable result equals
`orderedResultMap (factorRankOne? hn hw Q)`, charged steps are at most
`195 + 202*n + 153*N(n) + 146*Nat.clog 2 w` and also at most
`550 * (n*n + Nat.clog 2 w)`, logical reads are at most
`5 + 14*n + 13*N(n)`, peak auxiliary storage is at most 58 words, rejection
emits `[]` with zero writes, and success emits `n` pairs with `2*n` scalar
writes. The explicit frame-fit lemmas
`solverZeroPath_frame_fit`, `solverParamsPath_frame_fit`,
`solverPhasePath_frame_fit` and `solverZeroTail_frame_fit` justify the reserved
word counts; none replaces the frame fit by an assumed parent peak.

`factorRankOneExecute_sound` and `factorRankOneExecute_complete` derive
soundness and completeness from the existing reference theorems.
`factorRankOneExecute_observable` connects the operational observable to the
reference decision and ordered payload. These are abstract source-model
bounds: they count bounded ring operations, indexed reads, control flow and
output writes as charged primitives; they do not price bit operations,
concrete address calculation, compiled Lean heap allocation or physical memory
loads. The separate [word-RAM theorem](ram-certification.md) charges its fixed instruction
program, indexed input loads and output stores; it does not claim physical
hardware allocation or bit-cost bounds.
