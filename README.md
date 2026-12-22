# Dyadic rank-one factorization

Can a quadratic form modulo a power of two be written as a product of two linear forms?
This Lean 4 project gives a direct test and a separate algorithm that constructs the factors.

[Paper (Typst)](paper/main.typ) · [Lean statements](Challenge.lean) · [Proofs](Solution.lean) · [Reproduction guide](docs/palomar-readiness.md)

## Why powers of two are different

Modulo eight, $X^2$ and $X^2 + 4Y^2$ have the same polar form. Only the first is a square,
yet **both factor**. For the second, the key is that $-4 \equiv 4 \pmod{8}$.

$$
X^2 + 4Y^2 = (X + 2Y)(X - 2Y) \quad \text{in } (\mathbb{Z}/8\mathbb{Z})[X,Y].
$$

The test uses the coefficients of the full form to recover information lost in polarization.

## Results

For $n,w \ge 1$, let $Q$ be a homogeneous quadratic polynomial in $n$ variables over
$\mathbb{Z}/2^w\mathbb{Z}$. We require $Q=LM$ coefficient by coefficient.

| Question | Proved result |
| --- | --- |
| [Does it factor?](Dyadic/RankOne/RootFree.lean) | The decision test extracts no roots and computes no modular inverses. |
| [What are the factors?](Dyadic/RankOne/Constructive.lean) | The solver checks at most one candidate pair. For the zero form it returns $(X_0,0)$. |
| [How many coefficient queries?](Dyadic/RankOne/QueryComplexity.lean) | Optimal deterministic worst-case decision depth is $\frac{n(n+1)}{2}$ for $n \ge 2$ and zero for $n=1$. |
| [How much time and space?](docs/ram-certification.md) | Each program uses $O(n^2 + \log w)$ word-RAM instructions and 25 writable words. |

The query bound allows buffering. The RAM programs may reread coefficients and charge
one step for modular multiplication on words of $w$ bits. The 25 words exclude input, output and fixed code.

## Run locally

Clone the repository and enter the pinned environment with [Nix](https://nixos.org/download/) and flakes enabled.

```sh
git clone https://github.com/bamiaux/dyadic-rank-one.git
cd dyadic-rank-one
nix develop
```

| In the Nix shell | What it does |
| --- | --- |
| `just paper` | Build `paper/main.pdf` with Typst. |
| `just setup` | Fetch the Mathlib cache once before building Lean. |
| `just build` | Build the Lean library. |
| `just verify` | Run the full local checks, including the build, regressions, Comparator, axiom audit and paper. |

For a full replay, run `just setup` followed by `just verify`. Run `just` to list all targets.

## What is verified?

[Comparator](comparator.json) checks ten theorem statements and one supplied constructor
definition. The Lean library separately proves the one-candidate strategy and resource bounds.
See the [statement guide](docs/lean-statements.md), [claim index](docs/claims-and-costs.md)
and [source cost model](docs/execution-model.md).

## Authorship and review

Benoît Amiaux initiated and coordinated the project. AI systems generated the mathematical
arguments, algorithms, Lean proofs and manuscript. The work received AI cross-review.
No independent human mathematical review has taken place. The coordinator does not claim
independent derivation or full mathematical understanding of the proofs.

[Provenance and automation](formalization.yaml) · [Literature search](docs/literature-search.md) · [MIT license](LICENSE)
