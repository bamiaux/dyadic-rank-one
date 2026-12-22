# Literature search for the recognition algorithm

**22 December 2026.** Two AI-assisted searches examined whether an earlier result already gives the recognition algorithm in [Section 2 of the manuscript](../paper/main.typ), possibly in different terminology. We found no match for the full combination in the works examined. Literature novelty and historical priority remain unknown.

## What would count as a match?

We looked for a deterministic decision procedure with all three properties below. A mathematically equivalent formulation would count, even without a formal proof, an implementation, a factor-producing algorithm or our explicit constants.

1. It decides formal coefficient equality $Q=LM$ for homogeneous quadratics over $\mathbb Z/2^w\mathbb Z$ for all $n,w\ge 1$. This includes odd mixed coefficients, repeated factors modulo two, and inputs with common powers of two.
2. Recognition requires neither root extraction nor modular inversion. Shifts, including halving an even representative, are allowed.
3. It takes $O(n^2+\log w)$ instructions and $O(1)$ auxiliary words under the assumptions of Section 8. The program can reread input, multiply two $w$-bit words at unit cost modulo $2^w$ and use $O(\log(n+w))$-bit control registers.

We also considered what follows by specialization. A different cost model or an unstated bound leaves a comparison open unless the algorithm itself resolves it. The comparison concerns decision. The constructor can use Newton iteration. We draw no priority conclusions about individual identities, the single-candidate construction, formal verification or the query bound.

## A close special case

For $Q=aX^2+2BXY+cY^2$ with $a$ odd, a scalar square test already decides splitting without computing a root or an inverse. Indeed,

$$
aQ=(aX+BY)^2-(B^2-ac)Y^2.
$$

If $B^2-ac$ is a square, the difference of squares splits and $a$ is a unit. Conversely, in any splitting both coefficients of $X$ are units since their product is $a$. Thus $Q(t,1)=0$ for some $t$, and $(at+B)^2=B^2-ac$. No cancellation of two is needed. This is our elementary reduction to scalar solvability. Compare [Dehnavi, Mirzaee Shamsabad and Mahmoodi Rishakani, Theorem 3.6 and Corollary 3.6.1](https://nntdm.net/papers/nntdm-25/NNTDM-25-1-075-083.pdf) for the scalar problem.

This example rules out treating the mere avoidance of extraction as the contribution. In higher dimension one must also check compatibility across all coefficients. Sections 3–5 do this with a polar identity or a scaled-square identity after removal of common content.

## Comparisons

| Source and scope examined | Relevance to the test |
| --- | --- |
| [Kronenthal and Lazebnik](https://doi.org/10.4169/math.mag.87.1.25), field criterion (published summary) | Directly addresses quadratic factorization over fields of characteristic different from two. Division by two cannot be carried over to this ring. |
| [Conrad, opening discussion of lifting isometries](https://math.stanford.edu/~conrad/249BW17Page/handouts/quadform.pdf) | Lifting a split nonsingular binary plane explains the local step for an odd mixed coefficient. The singular branch has zero residual polar form. |
| [Dubey and Holenstein, Theorem 5](https://arxiv.org/pdf/1409.6199) | Block diagonalization by a basis change applies to integral symmetric matrices. In the convention $X^\top A X$ these give even mixed coefficients. Encoding $2Q$ at higher precision would require a further argument to recover splitting and the stated costs. |
| [Chakrabarti, Dwivedi and Saxena, Theorems 1–2](https://www.cs.columbia.edu/~sayak/files/HNpk_24.pdf) | Equating coefficients gives $n(n+1)/2$ equations in $2n$ unknowns. The efficient regime for the general system fixes the sum of variable count and precision. The factoring application concerns a univariate polynomial with bounded factor degree plus precision. |
| [Dwivedi, Mittal and Saxena on factoring](https://arxiv.org/abs/1901.06628) and [on counting basic-irreducible factors](https://doi.org/10.4230/LIPIcs.CCC.2019.15) | The former treats univariate factoring through the fourth power of a prime. The latter allows arbitrary precision for a different counting problem on univariate input. |
| [FLINT, multivariate factorisation over the integers](https://flintlib.org/doc/algorithms/multivariate/factorisation.html) | The quadratic case uses a polynomial square root over the integers. This gives a useful algorithmic analogy while changing both the coefficient ring and the operation required. |
| [Garibaldi and Petersson, Proposition 3.12](https://arxiv.org/pdf/1002.3280) | A terminology check. Factorization there involves tensor products of forms. The target here is ordinary multiplication of two linear polynomials. |

## How we searched

We used web searches of scholarly pages, preprints, author copies and software documentation, plus an arXiv full-text index. One pass emphasized algorithms, square tests and cost models. The other also searched for equivalent formulations via splitting, polar rank and decomposability. We followed selected references and searched for later work citing the field criterion and the canonical-form algorithm. We compared the input convention, allowed operations and parameter dependence of candidate results.

Representative web queries from the two searches follow. Search rankings and index coverage can change.

~~~text
"quadratic form" "product of two linear forms" "characteristic 2" OR "Z/2" OR "local ring" OR "p-adic"
"factor" "quadratic form" "two linear" "commutative ring" OR "local ring" OR "integral domain" OR "characteristic 2"
"quadratic form" "two linear forms" "characteristic 2" OR "rank" OR "polar" OR "Arf"
"factoring" OR "factorization" "quadratic" "Z/2^" OR "mod 2^n" OR "mod 2^k" OR "mod 2^w" "linear"
"quadratic forms" "factorization" "modulo powers of two" algorithm root-free rank one dyadic
"square roots" polynomials "Galois rings" perfect square polynomial mod 2^k polynomial square testing multivariate
"Computing the p-adic canonical quadratic form" Dubey Holenstein cited OR algorithm "2-adic"
"Chakrabarti" "Dwivedi" "Saxena" "Solving polynomial systems over non-fields"
~~~

The arXiv full-text queries included

~~~text
"quadratic forms" AND "linear factors" AND "prime powers"
"factoring polynomials" AND "modulo" AND "prime powers"
"quadratic forms" AND "product of two linear forms"
~~~

**Limits.** Coverage was primarily English. We did not systematically search MathSciNet, zbMATH, older non-English monographs or decision-tree complexity archives. Some articles were accessible only through abstracts or bibliographic records. For accessible texts we inspected selected statements and arguments. We did not exhaust the citation graph or rule out an equivalent result implicit in a more general theorem. Neither search was an independent human mathematical review.
