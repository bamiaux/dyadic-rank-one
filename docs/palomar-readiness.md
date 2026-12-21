# Reproducing the dyadic rank-one results

Use a clean Git checkout with Nix flakes enabled and network access for the
pinned packages, Lean toolchain and Mathlib cache. From the repository root run

```sh
nix develop -c just setup
nix develop -c just verify
```

The [toolchain](../lean-toolchain), [Lake manifest](../lake-manifest.json)
and [Nix lock file](../flake.lock) fix the software inputs. The build writes
the article to `paper/main.pdf`. Compare the [mathematical claims](claims-and-costs.md)
with the [reader's guide](../README.md) and [manuscript](../paper/main.typ).
The [metadata](../formalization.yaml) records provenance and AI cross-review.
No independent human mathematical review has occurred. Local checks do not
establish Palomar registration or editorial acceptance.

## What to verify

Run `nix develop -c just verify` at the repository root. This checks the
source layout, Lean build, regressions, Comparator, axiom audit, metadata and
Typst article. Use the actual output for the checkout being evaluated.

- [Challenge.lean](../Challenge.lean) contains the public specification.
  Its intentional proof placeholders are separate from the completed proofs
  in [Solution.lean](../Solution.lean) and the library.
- [comparator.json](../comparator.json) selects ten theorem roots and one
  supplied constructor definition. The criterion and the constructor contract
  cover membership, reconstruction, rejection and the canonical zero witness.
  The source and RAM cost bounds are library results outside this selection.
- `just formalization` checks the local metadata conventions, including the
  source vocabulary, result origin, declaration coverage and source-file
  labels. It cannot establish historical priority, validate citations or
  replace the official verifier. The upstream JSON Schema check is a separate
  validation described below.

## Source layout

`scripts/palomar_layout_preflight.rb` reads the Git-tracked paths locally and does not contact Palomar or GitHub. It checks all included regular tracked Lean sources, including scripts and modules unused by the main library. It rejects Lean symlinks, requires a leading `module` command except in `lakefile.lean`, rejects module/declaration documentation comments before that command, counts LF/CRLF physical lines, and applies the Challenge hard and warning thresholds. Source checks exclude `.git` and `.lake`. Checkout-size accounting includes all tracked regular files including `.lake`, while excluding `.git` and symlink contents. The line counter does not add a blank line for a final LF and counts an unterminated final line.

`just verify` runs `just palomar-layout-check` before the Lean build. That target runs `scripts/palomar_layout_regression.rb` and the tracked-tree check. Boundary regressions cover 10,000/10,001 Lean lines, 1,000/1,001 Challenge lines, 100 KiB/+1 byte, the 300-line and 32 KiB warnings, exactly 500 MiB and 500 MiB plus one byte using a tracked `.lake` file, LF/CRLF and unterminated lines, ordinary nested comments, both prohibited documentation-comment forms before `module`, the `lakefile.lean` exception, symlinks, `.git` exclusion, `.lake` source exclusion with `.lake` byte inclusion, and tracked versus untracked files.

## Decision and execution

The root-free algorithm has a separate Boolean decision path.
`decideRankOne_iff` and `decideRankOne_eq_isSome` connect the
mathematical Boolean to formal rank-one membership and the constructive
factor solver's success flag. `decideRankOneExecute_contract` bounds its
source schedule by `362*(n*n+Nat.clog 2 w)` steps, `3+4*n+10*N(n)` logical
reads and 37 auxiliary words. The RAM theorem `ramRootFree_correct` returns no
factor witness: it halts at PC 41 with `exitZero` (status code 2) exactly for
rank-one inputs, and at PC 42 with `exitActive` (code 3) exactly for rejection.
It is certified within `502*(n*n+Nat.clog 2 w)` instructions, with loads no
greater than steps, no stores, unchanged input and 25 writable words.

The public `Dyadic.RamRootFree.FirstTerminalRun` predicate and
`Dyadic.RamRootFree.ramRootFree_firstTerminal` package run equality, positive
length, terminal verdict, and running strict prefixes with the resource and
safety facts from the same execution witness.
`Dyadic.RamRootFree.firstTerminalRun_unique` compares two such traces by their
strict-prefix conditions; `Dyadic.RamRootFree.firstTerminalRun_absorbs` uses the machine's halted-state
semantics. The library exports
`RootFreeExecution` plus `RamRootFreeCorrect` through `Dyadic.lean`.

For a separate check of repeated instruction sequences, run
`nix develop -c just ram-struct-trial-check` after the build.
[RamStructTrial](../Dyadic/RankOne/RamStructTrial.lean) compiles a structured
coefficient read at each of 30 addresses. The regression compares all 450
instructions with the root-free RAM program. This checks those specific
slices independently of the solver proof.

The regular RAM regression checks its terminal state
at the budget boundary without executing an extra instruction. A separate
optional differential target checks all 4096 arithmetic-packed forms at
`(2,4)` and all 4096 at `(3,2)` against the RAM interpreter; this is regression
evidence, not a proof.

## Metadata

To reproduce the separate upstream-schema check:

```sh
nix-shell -p python3Packages.jsonschema python3Packages.pyyaml --run \
  "python3 -c 'import json, yaml; from urllib.request import urlopen; from jsonschema import Draft7Validator; schema = json.load(urlopen(\"https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json\")); Draft7Validator(schema).validate(yaml.safe_load(open(\"formalization.yaml\")))'"
```

The check is independent of `scripts/check_formalization.rb`; neither check
assesses source-history accuracy, novelty, or literature adequacy.
