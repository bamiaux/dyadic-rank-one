# Word-RAM certification

The [decision program](#decision-without-factor-extraction) returns a Boolean verdict.
The [constructive solver](#factorization-and-output) checks a candidate before writing any output.
Both operate on packed coefficients. See the [claim index](claims-and-costs.md) for the distinction
between machine instructions, [source operations](execution-model.md) and oracle queries.

## Machine and storage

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

## Decision without factor extraction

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

## Packed addressing and content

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

### Dispatch and trace safety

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
bounds.

## Parameter selection

The parameter program extends the content and dispatch program with total wraparound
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

## Factorization and output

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

## Interpreter regressions

`just ram-check` runs the machine regressions (all 14 full-solver `n = 1`
inputs at widths 1–3, exhaustive `n ≤ 2, w ≤ 3` forms for the content program, exhaustive
linked-program differentials
for all 584 `n = 2` forms at `w = 1, 2, 3` — 581 active, 3 zero —
and all 4160 packed `n = 3` forms at `w = 1, 2` —
comparing register-decoded results against `computeParamsAt` with
handoff, Newton counts, bounds and store discipline, targeted
larger-width and arbitrary-`e` forms, reversed/maximum random
accesses, output sentinels, and fault handling).

The evaluator proofs compose zero and generic-square evaluator segments and share the
checker/emitter loop contracts without changing the fixed instruction tables
or the end-to-end resource contract. An optional native runner is
generated from the existing 78 + 28 + 5 VM guards. The native target is
`just ram-check-native`; `just verify` continues to run the VM guards and the
four generic evaluator examples as Lean checks. Native execution is an
optional regression acceleration, not a proof or a replacement for the VM.
