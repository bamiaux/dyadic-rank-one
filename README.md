# Dyadic rank-one factorization modulo powers of two in Lean 4

When does a homogeneous quadratic polynomial over ℤ/(2^w) factor into two
linear forms? Dyadic treats arbitrary positive dimension n and precision w,
including singular forms. Equality means equality of formal coefficients.
For instance, X² and X² + 4Y² modulo eight have the same polar matrix, yet
only the first is a square. The decision test retains the missing information
by checking the square of a scaled row against the full form.

**[Root-Free Decision and One-Candidate Factorization of Quadratic Forms Modulo Powers of Two](paper/main.typ)**
gives proofs, pseudocode, examples and a guide to the Lean statements.
Build the PDF with `just paper`. The [claim index](docs/claims-and-costs.md)
separates oracle, source and RAM results.

The manuscript and formalization were developed together and jointly present
the results; the manuscript is not an independent prior source for this work.
No historical-priority or literature-novelty claim is made.

## Palomar reader's guide

**AI disclosure.** AI systems generated the mathematical arguments, algorithmic constructions, Lean formalizations and manuscript. An AI cross-review checked the root-free criterion, constructor contract and their Challenge/Lean/manuscript correspondence. Benoît Amiaux initiated and coordinated the project, specified its objectives, organized cross-model reviews and required machine verification of the formal results. No independent human mathematical review has been conducted. The coordinator does not claim independent derivation or full mathematical understanding of the proofs.

This disclosure is consistent with the metadata: the human author and maintainer
is Benoît Amiaux; automated systems are credited under `automation`, not as
authors. The model record is partial because earlier session records are
incomplete.

Start with [Challenge.lean](Challenge.lean) for the definitions and statements.
[Solution.lean](Solution.lean) supplies the proofs. The current
[Comparator configuration](comparator.json) selects exactly these ten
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

The selected definition is `constructiveRankOneDecision`. Its value is left
unspecified in `Challenge.lean` and supplied in `Solution.lean`. Its exact
signature is paired with `RankOneDecisionSpec`; the theorem constrains it for
every positive dimension, width and input, including zero. Factor pairs need
not be unique, while zero has the specified canonical output. The interface
checks extensional correctness, not a one-candidate strategy or an execution
cost.

**Additional library guarantees.** The library proves complete one-candidate
factorization and two explicit RAM programs. The
[Boolean algorithm](Dyadic/RankOne/RootFree.lean) executes neither root
extraction nor inversion; its existence proofs may use both. The
[constructor](Dyadic/RankOne/Constructive.lean) checks a single proposed pair
before emitting coordinates. RAM bounds and execution traces remain library
results outside the selected declarations.

The two RAM programs take O(n² + log w) instructions with unit-cost w-bit
modular arithmetic and O(log(n+w))-bit control registers. Their 25 writable words
exclude packed input, fixed code and output. They may reread coefficients.
The exact oracle upper bound allows an N-word buffer for N = n(n+1)/2.
We claim neither bit complexity nor a matching lower bound in log w.

The official Lean toolchain is pinned in `lean-toolchain`; Mathlib is pinned to
the matching `v4.37.0` release in `lakefile.toml` and `lake-manifest.json`.
Ordinary Lake use does not depend on Nix. Nix supplies Elan, Just, Typst, Git,
Ruby, bubblewrap, and curl for a reproducible development shell.

## Commands

Run `just` to list the available recipes. Run `just setup` once to download the
Mathlib cache, `just build` for a full build, `just check Dyadic` for a targeted
module build, `just prek` for repository hygiene checks, `just challenge` to
compile the Palomar Challenge and Solution, `just classifier-contracts` to
compile the supporting specifications, `just constructive-check` to compare
small solver outputs with exhaustive factor enumeration, `just comparator` to
check the Challenge/Solution pair with independent kernels, `just axiom-audit`
to inspect completed proofs,
`just formalization` to validate Palomar metadata and its declared license,
`just palomar-layout-check` to run the offline source-layout preflight and its
boundary regressions,
`just paper` to compile the article, and `just verify` for full local
qualification. `just clean` removes build products.

Use the pinned Nix environment with `nix develop -c just verify`.

Lean warnings are errors during project builds. `just verify` builds the
library, compiles the statement-only Palomar Challenge and proved Solution,
checks the Challenge/Solution correspondence with Comparator's independent
kernels, checks the supporting classifier contracts, validates the Palomar
metadata, runs the source-layout preflight, prints transitive axioms for
completed Rank-One proofs, validates repository hygiene, and compiles the
Typst article. The preflight checks tracked Lean headers and physical line
limits, Challenge limits, repository size, and symlink/exclusion rules. The
exact adaptive oracle-query depth result is algorithm-independent. A constructive
one-candidate factorization procedure is proved sound and complete, including
exact rejection and the canonical zero witness. The coupled scalar Newton
term retains its separate correctness theorem and abstract source-step and
peak-slot bounds. End-to-end source execution of the constructive solver is
certified with explicit charged step, logical read, auxiliary-slot and output
bounds. For the fixed word-RAM programs and their first-terminal guarantees, see the
[claim-to-Lean crosswalk](docs/claims-and-costs.md) and
[reproducibility guide](docs/palomar-readiness.md).

The Palomar preflight is a deterministic check of Git-tracked source and
checkout size. It rejects `/-!` and `/--` documentation comments before a
Lean `module` header while allowing ordinary nested comments. `.lake` Lean
sources are excluded from source-layout rules, but tracked regular `.lake`
files count toward the 500 MiB checkout limit. Run `just palomar-layout-check` for the current inventory.

The evaluator proofs compose zero and generic-square evaluator segments and share the
checker/emitter loop contracts without changing the fixed instruction tables
or the end-to-end resource contract. An optional native runner is
generated from the existing 78 + 28 + 5 VM guards. The native target is
`just ram-check-native`; `just verify` continues to run the VM guards and the
four generic evaluator examples as Lean checks. Native execution is an
optional regression acceleration, not a proof or a replacement for the VM.

The constructive regression script also checks a nontrivial square modulo 16,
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
separate fixed word-RAM execution is certified below; neither model prices
bit operations, hardware cycles, or compiled Lean allocation.

`just ctz-check` exhaustively compares the executable CTZ result with its
reference for every word at widths 0, 1, 3, 5, and 8. This regression supplements
the general Lean correctness theorem.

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
the word-RAM section below separately charges its address instructions and
indexed loads.

`executeFormContent` composes that single OR scan with one `ctzExecute` call.
Its source contract proves the result equals `formContentFast` and the
reference content, performs exactly `N(n)` logical reads, uses at most
`14 + 11*n + 8*N(n) + 17*Nat.clog 2 w` charged steps, and peaks at nine
auxiliary words. The added step is an explicit aggregate-to-CTZ handoff.
Triangle-local slots end before CTZ begins, while the aggregate value occupies
CTZ's retained input slot. The proof also carries CTZ's bounded control and
safe-shift trace. These are abstract source bounds, and this phase is
composed into the end-to-end source theorem below. The separate word-RAM
program below charges address calculations and indexed input loads at the
instruction level; physical allocation and compiled Lean heap use remain
outside both models.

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
contract below, with its own instruction, load, control and footprint bounds.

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
`ParameterSolverExecution.lean`. The separate word-RAM implementation is documented below.

## Certified parameter selection and end-to-end solver execution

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
loads. The separate word-RAM theorem below charges its fixed instruction
program, indexed input loads and output stores; it does not claim physical
hardware allocation or bit-cost bounds.

## Root-free Boolean decision

`decideRankOne_iff` proves that the Boolean test accepts exactly the formal
products of two linear forms. `decideRankOne_eq_isSome` proves that it agrees
with the constructive solver’s success flag.
The `decideRankOneExecute_contract`
source execution returns only a Boolean: at most
`362 * (n*n + Nat.clog 2 w)` charged steps, `3 + 4*n + 10*N(n)` logical
coefficient reads, and 37 auxiliary words for `n,w ≥ 1`.

`ramRootFree_correct` certifies the independent Boolean RAM program. For
`n,w ≥ 1`, it reaches the status at PC 41 or 42 within
`63 + 125*n + 314*N(n) + 22*Nat.clog 2 w` steps and also within
`502 * (n*n + Nat.clog 2 w)`. It loads at most one word per instruction,
performs no stores, preserves the packed input, and uses 25 writable words.
The status `exitZero` (code 2, halt at PC 41) means the input is formally
rank one; `exitActive` (code 3, halt at PC 42) means it is not. The output
remains empty: this execution returns no factor witness. The mathematical
constructive solver and its Newton-based existence proofs remain separate.

`ramRootFree_firstTerminal` repackages the same RAM trace as a positive
first-terminal run, with running status at every strict prefix and the same
step, load, store and safety guarantees. `firstTerminalRun_unique` proves
uniqueness, and `firstTerminalRun_absorbs` proves that execution remains in
the terminal state. `just root-free-check`, `just ram-root-free-check` and
`just ram-root-free-audit` are part of `just verify`; the optional
`just ram-root-free-exhaustive-check` independently compares all 4096 forms
at `(n,w)=(2,4)` and all 4096 at `(3,2)` against an arithmetic packed-product
oracle. The RAM interpreter remains authoritative.

## Concrete word-RAM refinement, packed content and dispatch

`RamMachine.lean` defines a uniform executable word-RAM machine: one fixed
finite program (`ramInstrAt` in `RamProgram.lean`, 71 labels, independent of
`n`, `w` and the input), eight `w`-bit data registers `Fin 8 → BitVec w`, and
sixteen bounded control registers `Fin 16 → ℕ` below
`ctrlBound n w = max 8192 (2 ^ (2 * Nat.clog 2 (n + w + 2) + 2))` (an
`O(log (n + w))`-bit word, at least 13 bits). The instruction set has 25
instructions: input load, output store, data OR/move/add/subtract/multiply/
and/shift-right/shift-left/equality/constant, control constant/move/add/
subtract/multiply/shift-right/less-than/equality, jump, conditional jump,
two halts, and an explicit fault instruction (also fetched beyond the
program). The wraparound data arithmetic instructions are total (no fault)
and each costs one step. Every instruction costs one
step; there is no CTZ, valuation, inversion, triangular-index or
variable-precision primitive. Data shifts by at least `w` fault, while the
control shift-right is an ordinary unbounded Nat shift (its result never
exceeds the shifted word); out-of-range loads/stores,
truncated-subtraction underflow and control overflow are explicit faults, and
the certified program never faults. The writable footprint is 25 words
(8 data + 16 control + one joint program-counter/status word
`ramControlWord = pc * 4 + statusCode`, at most `5043 < 8192` over the final
`progLenSolver = 1261` program by `solverRamControlWord_lt_ctrlBound`; the
smaller 71-label content subprogram remains below 283. `PcBounded` is preserved by every step via
`ramStepAt_pc_lt`/`ramRunStepsAt_pc_lt` and the decidable fetch check
`ramInstrAt_jumpTarget_lt` tying `ramProgLen = 71` to program safety,
including the random-access block); the immutable packed input and the
write-only output are excluded. `RamStorageBounded` packages bounded control
registers, bounded program counter and the joint word bound.

`RamAddressing.lean` certifies the packed layout
`addr(i,j) = triangular n - triangular (n-i) + (j-i)`: row intervals,
injectivity on ordered indices, coverage of `[0, triangular n)`, the
multiplication form `base(i) = i * (2n - i + 1) / 2`, and a 13-step
random-access block (`ramRand_correct`) loading any `Q s(i,j)` through the
bounded multiply, for either index order. `RamScan.lean` implements the
triangular OR scan with a single forward cursor (`ramScan_correct`:
`4 + 9n + 6·triangular n` steps including initialization, loads exactly
`[0, triangular n)` in order, accumulator equal to `aggregateFormBits Q`).
`RamCTZ.lean` implements bounded CTZ by binary search with the two-shift
low-bits test on `w`-bit words (`ramCTZ_correct`: at most
`10 + 11 * Nat.clog 2 w` steps, no loads, `rE = ctzBounded w acc`).
`RamFinish.lean` certifies dispatch: the zero exit emits the canonical
zero-form pairs by indexed stores (exactly `2n` writes, `ramZeroLoop`), and
the active exit returns `rM = w - rE` with no writes
(`ramDispatch_correct`: at most `9n + 7` steps).

The combined theorem `Dyadic.RamSolverContent.ramContent_correct` proves,
for the same trace from `ramInitState n w (packedInput Q)`: no faults,
exactly `triangular n` loads in increasing address order and no other loads,
exact store traces (`storeAddrsAt` analogous to `loadAddrsAt`: the zero exit
stores exactly `List.range (2*n)` in order — no overwrites or skipped slots —
and the active exit and the random-access block store nothing, with the
output write-only throughout), `rE = formContent Q`, at most
`21 + 18n + 6·triangular n + 11·Nat.clog 2 w` steps and at most
`45 * (n*n + Nat.clog 2 w)` steps, and the 25-word footprint. If
`formContent Q = w` the machine halts at the zero exit with output
`zeroScalarPairs n w` (the flattened canonical pairs, related to
`orderedResultMap (factorRankOne? hn hw Q)`); otherwise it halts at the
active exit in the `ActiveEntry` invariant (status and program counter,
packed input, empty output, `rN = n`, `rW = w`, `rE = formContent Q`,
`rM = w - rE`, strict content bound, preserved constants, and all storage
bounds), and `ramActive_continuation` connects that exact register state to
`activeSolverExecute` without executing it. The absorbing `exitActive`
state links to a subsequent RAM block by the explicit one-step handoff of
`ramActive_handoff_state` (restart at label `ramProgLen`, running status,
all registers/data/input/output preserved; charge one entry step in parameter selection,
none is executed here). `ramContent_trace_safe` exports prefix safety tied to that same execution
witness (step bounds, exact load/store traces, exit classification with a
terminal final state — a zero-length running prefix cannot satisfy it): at
every prefix the program counter and joint PC/status word are bounded,
control registers are bounded, the input is preserved, no prefix faults,
and the machine stays running until the terminal transition at the final
step. `ramRand_correct` likewise certifies the 13-step random-access block
stores nothing and preserves the output list exactly, for arbitrary
initial output. These constants are derived
from the RAM program and are independent of the 550/58 source-model
bounds. The parameter program extends the content and dispatch program with total wraparound
`addD/subD/mulD/andD` instructions, the combined program `ramInstrAt2`
(content labels `< 71` unchanged, `progLen2 = 760`), a generic relocation
simulation (`ShiftRel`, `ramRandReloc`), logical-width arithmetic
(`truncBV`, `enc` in `RamWidth.lean`), the coupled Newton block
(`ramNewton_correct`: `14 + 52·clog₂ k` steps agreeing with
`CoupledNewton.execute` at logical width `k`, with tag-dispatched return),
relocated random access with active coefficient access
(`ramRand2_correct`, `ramActiveAccess_correct`), and certified parameter
selection: the block at label 375 scans for
the first odd cross coefficient (`ramCrossDiagScan_correct`), computes the
first Newton inverse and diagonal content (`ramDiagContent_correct`,
exiting at the dispatch head 534), dispatches on `d = diagonalContent`
(diagonalZero / odd rejection / even minimum scan, via
`ramDiagDispatchZero_correct`, `ramDiagDispatchOdd_correct`,
`ramDiagDispatchEven_correct`), finds the first minimizer of the square
target by safe mask tests (`ramMinScan_correct`), and runs the second
coupled Newton or the residual-width SMALL path
(`ramFound2b_correct`), exiting at 496 (both inverses in `dAcc`/`dOne`,
ordered pivots in `rI`/`rRowEnd`, half-content in `rLo`, branch tag in
`rDiff`) or rejecting at 498. `ramD_correct` certifies the whole phase
from 375: exact equality of the decoded registers with
`computeParamsAt`, at most `2000 + 1000n + 500·triangular n +
500·clog₂ w` steps, at most `triangular n + 100n` loads (all triangular
addresses), no stores, running on every proper prefix, and at most two
Newton entries. The count is the ghost counter `newtonEntriesAt`
(`RamTrace.lean`) counting running visits to label 71 over strict
prefixes of the same trace: additive under concatenation, zero on
Newton-free segments (strengthened `∀ q < steps, pc ≠ 71` contracts),
exactly one per Newton execution, branch counts 1 (odd-cross,
diagonal-zero, odd-`d` rejection), 1 or 2 (diagonal-square by residual
width), and `≤ 2` overall on the `ramD_correct` witness itself.
`ramLinked_correct` (`RamLinked.lean`) then executes content dispatch and parameter selection as one continuous run on the linked program `linkedInstrAt2`
(`ramInstrAt2` with the label-40 halt replaced by a jump to 375): the
content trace is split immediately before the halt step, the charged
jump is the only replaced instruction (accounted `(tI − 1) + 1 + tD`),
the zero-form run is unchanged, and the active run reaches the first
496/498 exit with the same decoded result, counts and bounds (total
`≤ 2021 + 1018n + 506·triangular n + 511·clog₂ w` steps, no stores);
the proof does not require the halted-state restart `ramActive_to_D_correct`.
The end-to-end contract is `ramSolver_end_to_end`: at most
`4521 * (n*n + Nat.clog 2 w)` instructions, at most
`8 * triangular n + 105*n` immutable-input loads, at most two Newton
entries, exact `2*n` output words on success, and joint PC/status safety
throughout the same execution. The static potential theorem
`solverFlowPotential_telescope` uses the 1261-label instruction table;
`ramSolver_end_to_end_flow_balance` exports its same-trace
identity `visits(896) + visits(913) = visits(918)`. The fixed writable
footprint is 25 words. The control-word bound is at least 8192, so the
machine uses at least 13 control bits; the proved joint bound for the final
1261-label solver is `4 * pc + status ≤ 5043 < 8192`.
The end-to-end contract also proves the exact PC 913 emission visits: `n` on
nonzero success and zero on the other terminal paths. It does not prove
universal per-path counts for PCs 896 or 918. The regression monitor counts
those PCs on each enumerated interpreter run and checks the expected outcome;
these finite checks are regression evidence, not a theorem for arbitrary
`n`, `w`, and `Q`. `ramSolverFirstTerminalRun` requires the actual run to be
nonempty and terminal, to have PC-bounded nonfaulting prefixes, and to be
running on every strict prefix.
Its existence and uniqueness are exported by
`ramSolverFirstTerminalRun_exists` and `ramSolverFirstTerminalRun_unique`.
The strengthened soundness and completeness contracts are
`ramSolver_end_to_end_soundness`,
`ramSolver_end_to_end_soundness_with_stores`,
`ramSolver_end_to_end_soundness_flow_balance`,
`ramSolver_end_to_end_completeness`, and
`ramSolver_end_to_end_complete_of_factorization`. The combined soundness and
flow theorem gives rejection iff `¬ IsFormalRankOne Q`, exact empty rejection
stores or the successful ordered `List.range (2*n)` store trace, and the flow
identity on the same positive first-terminal run. Mathematical factorability
therefore implies successful execution, including the zero form and `n=1`.
Newton-entry and PC-visit counters reported by `ramSolver_end_to_end` are
ghost trace observations used in proofs and regressions, not machine
registers or charged program state.
`just ram-check` runs the machine regressions (all 14 full-solver `n = 1`
inputs at widths 1–3, exhaustive `n ≤ 2, w ≤ 3` forms for the content program, exhaustive
linked-program differentials
for all 584 `n = 2` forms at `w = 1, 2, 3` — 581 active, 3 zero —
and all 4160 packed `n = 3` forms at `w = 1, 2` —
comparing register-decoded results against `computeParamsAt` with
handoff, Newton counts, bounds and store discipline, targeted
larger-width and arbitrary-`e` forms, reversed/maximum random
accesses, output sentinels, and fault handling).
