#let title = "Root-Free Decision and One-Candidate Factorization of Quadratic Forms Modulo Powers of Two"
#set document(title: title, author: "Benoît Amiaux", keywords: ("Lean 4", "quadratic forms", "factorization modulo powers of two", "dyadic rings", "query complexity"))
#let ink = rgb("#163e53")
#set page(paper: "a4", margin: (x: 25mm, y: 24mm),
  header: context if counter(page).get().first() > 1 {
    set text(size: 8pt, fill: ink)
    smallcaps[Quadratic forms modulo powers of two]
    h(1fr)
    smallcaps[Decision and factorization]
    v(3pt)
    line(length: 100%, stroke: 0.4pt + ink)
  }, numbering: "1")
#set text(size: 11pt, lang: "en")
#set par(justify: true, leading: .64em)
#set heading(numbering: "1.1")
#show heading: set text(fill: ink)
#show link: set text(fill: ink)
#show raw.where(block: false): set text(font: "DejaVu Sans Mono", size: 9pt, tracking: 0.03em, ligatures: false)
#show raw.where(block: true): set text(size: 9pt)
#let thm(name, decls, body) = {
  [#metadata((title: name, lean: decls)) <lean-claim>]
  block(width: 100%, inset: (x: 10pt, y: 7pt), stroke: (left: 1.6pt + ink),
    fill: rgb("#f0f5f6"))[#text(fill: ink, weight: "bold")[#name.] #body]
}
#let rn = "Dyadic.RankOne."
#let root(i, name) = [#metadata(rn + name) <compared> #strong(str(i) + ".")  #raw(name) \ ]
#let rf = rn + "RootFree."
#let rr = "Dyadic.RamRootFree."
#let refitem(id, url, body) = block(above: 6pt, below: 6pt)[#grid(columns: (3.4em, 1fr), link(url)[*#id*], body)]
#align(center)[#text(size: 20pt, weight: "bold", fill: ink)[Root-Free Decision and One-Candidate \
Factorization of Quadratic Forms \
Modulo Powers of Two]]
#align(center)[Project initiator and coordinator: Benoît Amiaux  ·  #emph[Dyadic, Lean 4]]
#v(2pt)
#block(inset: (x: 15pt))[
  #set text(size: 10pt)
  *AI disclosure.* AI systems generated the mathematical arguments, algorithmic constructions, Lean formalizations and manuscript. An AI cross-review checked the root-free criterion, constructor contract and their Challenge/Lean/manuscript correspondence. Benoît Amiaux initiated and coordinated the project, specified its objectives, organized cross-model reviews and required machine verification of the formal results. No independent human mathematical review has been conducted. The coordinator does not claim independent derivation or full mathematical understanding of the proofs.
]
#v(2pt)
#block(inset: (x: 15pt))[
  The manuscript and Lean development jointly present these results. Section 2 reports a limited literature search. Literature novelty and historical priority remain unknown.
]
#v(2pt)
#block(inset: (x: 15pt))[
  *Abstract.* We give a deterministic test for whether a homogeneous quadratic polynomial in $n$ variables over $ℤ \/ 2^w ℤ$ is a product of two linear forms. An identity between polar rows handles an odd mixed coefficient. When every mixed coefficient is even, a second identity tests a scaled square despite the loss of one bit in halving a polar row. The decision program computes neither roots nor modular inverses. A complete, backtrack-free algorithm constructs at most one candidate pair. Both use $O(n^2 + log w)$ instructions and $O(1)$ auxiliary words on a RAM with unit-cost $w$-bit multiplication and $O(log(n+w))$-bit address registers. For $n ≥ 2$ the exact deterministic adaptive coefficient-query complexity of decision is $n(n+1)/2$. We verify the criteria, the algorithms, the query bound and the execution of explicit RAM programs in Lean.
]
= The problem
Consider $X^2 + 4Y^2$ modulo eight. Both diagonal coefficients are squares, yet the polynomial cannot be a square. In a putative square $(u X + v Y)^2$, the diagonal equations force $u$ odd and $v equiv 2$ modulo four. The mixed coefficient would be four modulo eight. In fact the polar matrix is exactly the same as for $X^2$, namely $"diag"(2,0)$ modulo eight. Even adding the information that each diagonal entry is a square cannot distinguish these two forms. Our test retains exactly the compatibility check needed in both situations.

Let $R_w = ℤ \/ 2^w ℤ$, with $n,w ≥ 1$. The input has $N=n(n+1)/2$ coefficients indexed by unordered pairs of indices from zero through $n-1$, allowing repetition. Write
$ Q = sum_i Q_(i i) X_i^2 + sum_(i<j) Q_(i j) X_i X_j. $
We ask for linear forms $L,M$ with $Q=L M$ as formal polynomials. Equivalently, $Q_(i i)=L_i M_i$ and $Q_(i j)=L_i M_j+L_j M_i$ for $i≠j$. Zero is allowed. “Product” below always has this meaning. In particular, $X Y$ qualifies even though its polar matrix has rank two over a field. Lean indexes coefficients by `Sym2 (Fin n)`. Evaluation also determines a homogeneous quadratic here. Values at $e_i$ recover the diagonal, and subtracting the two diagonal values from $Q(e_i+e_j)$ recovers $Q_(i j)$ for $i≠j$. The library calls membership `IsFormalRankOne`.

This question differs from ring reducibility. Over $R_2$, $2(X^2+X Y+Y^2)$ has a nonunit constant factor. By §3 a linear product would split $X^2+X Y+Y^2$ modulo two, which is impossible.

#pagebreak()
#heading(numbering: none)[A reader’s guide to the Lean statements]
The project separates statements in `Challenge.lean` from their proofs in `Solution.lean`. The file `comparator.json` selects exactly the following ten theorems under `Dyadic.RankOne`, in this order, and lists `constructiveRankOneDecision` as its supplied definition. Each theorem item gives the mathematical content to check against its type.

#root(1, "qStar_isFormalRankOne")
The product witness of §7 works for any dimension and width, omitting variables beyond the available indices.

#root(2, "rankOneDecisionLowerBound")
For n ≥ 3 and w ≥ 1, every correct deterministic adaptive decision tree queries at least n(n+1)/2 distinct positions on that same input.

#root(3, "QueryTree.queriedCoordinates_eq_of_eq_on_queried")
For an arbitrary query tree, agreement on the positions queried on one input preserves the entire ordered query list, including repeats.

#root(4, "rankOneDecisionDepthOptimal")
For n ≥ 2 and w ≥ 1, a correct decision tree of worst-case depth n(n+1)/2 exists and every correct tree has at least that depth.

#root(5, "rankOneDecisionDepth_one")
For n = 1 and w ≥ 1, a correct depth-zero decision tree exists. It always answers yes.

#root(6, "rankOneConstructiveQueryDepthOptimal")
In dimension one at positive width, one query suffices to construct factors with the designated zero pair (1,0). Every correct constructor needs at least one query in the worst case, even without that convention.

#root(7, "coupledNewton_iteration_contract")
At width w ≥ 1, let f(t) = At² + Bt + C with B odd. Start t at the low bit of C and u at one. If f(t) is initially even, after ⌈log₂ w⌉ coupled rounds, f(t) = 0 and u f′(t) = 1. The inverse update evaluates f′ at the updated t.

#root(8, "rootFreeCriterion_iff")
The transparent coefficient test in the Challenge accepts exactly the formally rank-one forms. It does not compute roots, inverses or factors.

#root(9, "constructiveRankOneDecision_spec")
The supplied constructor is correct on every positive-width, positive-dimensional input and returns the canonical pair $(X_0,0)$ on zero.

#root(10, "rootFreeCriterion_agrees")
The direct test’s Boolean result agrees on every input with whether the supplied constructor returns factors.

`constructiveRankOneDecision` is a supplied definition root. Its value is unspecified in the Challenge and provided by the Solution. `RankOneDecisionSpec` constrains the implementation on every input under the stated positive dimension and width hypotheses, including zero; factor pairs need not be unique. The roots certify extensional correctness, not a one-candidate strategy or cost. Appendix B maps the article to the library results.

#pagebreak()
= Context and contributions
*Why powers of two?* Over an odd prime power one can recover a quadratic form from its polarization by dividing by two. Here even a single missing high bit can change the answer. Baeza [B] develops the theory over semilocal rings. For the related classification of lattices see Conway and Sloane [CS, ch. 15]. We work at finite precision, including singular reductions. We make no complexity claim for a varying odd prime or a composite modulus with several prime factors.

*Field criteria and local lifting.* Kronenthal and Lazebnik [KL] relate factorization to rank and reduction in the number of variables over fields of characteristic different from two. Over $R_w$, a symmetric integral matrix in the convention $X^top A X$ has even mixed coefficients. It cannot represent every input in our convention. Dubey and Holenstein [DH] compute a change of basis to a $p$-adic canonical form for integral symmetric matrices. Here a pair of rows suffices whenever an odd mixed coefficient exists.

The binary restriction in that case has nonsingular polar matrix modulo two. Its splitting condition has a classical explanation through lifting of residual isometries of nonsingular spaces over henselian local rings [C]. We give an explicit coefficient identity that checks whether the entire polynomial is recovered from this plane. The second branch has zero polar form modulo two and needs a different argument.

*Multivariate lifting.* Lecerf [L] studies lifting and recombination for bivariate polynomials over fields. In our singular branch the primitive reduction is the square of a linear form over $𝔽_2$. The two reduced linear factors coincide, so the usual coprime-factor lifting hypothesis fails.

*Modular factoring.* Sălăgean [S] studies univariate factorization over $ℤ \/ 4ℤ$ and related Galois rings. Dwivedi, Mittal and Saxena [DMS] give a randomized algorithm for univariate factoring modulo $p^k$ for $k ≤ 4$. Chakrabarti, Dwivedi and Saxena [CDS] treat polynomial systems and, as an application, finding a univariate factor of degree $δ$ for bounded $k+δ$. Matching coefficients of $Q=L M$ gives $2n$ unknowns. The efficiency guarantee in [CDS, Thm. 1] then assumes bounded $2n+w$.

*Decision versus extraction.* Scalar quadratic congruences modulo powers of two have explicit solvability criteria [DMR]. Detection and extraction of polynomial powers are also separate algorithmic problems in other settings, including lacunary polynomials over fields [GR]. Here the decisive step is to check a single scaled square at the remaining precision. This works even when no mixed coefficient is a unit.

#thm("Theorem 1 (decision)", (rn+"decideRankOne_iff", rn+"decideRankOne_eq_isSome", rn+"rootFreeSpec_test_eq_decideRankOne", rn+"rootFreeCriterion_iff", rn+"rootFreeCriterion_agrees"))[
  For every $n,w ≥ 1$, Algorithm 1 accepts $Q$ exactly when $Q=L M$. It uses no modular inversion or root extraction. Its answer agrees with success of the constructive algorithm.
]
Sections 3–5 prove the criterion, Section 6 constructs factors and Sections 7–8 analyze costs.

*Literature search.* On 22 December 2026 two AI-assisted searches of web-indexed literature and arXiv examined splitting over fields and local rings, dyadic normal forms, modular factoring and square tests. We checked selected citations. See `docs/literature-search.md` for queries, comparisons and access limits.

Among the works examined, we found no deterministic test for $Q=L M$ over $R_w$ combining all $n,w ≥ 1$ (including singular and nonprimitive inputs), no root extraction or modular inversion, and $O(n^2 + log w)$ instructions with $O(1)$ auxiliary words in the model of Section 8. This limited search leaves priority open. Scalar square tests, simple-root lifting and the sensitivity method are classical.


#pagebreak()
= Removing content and splitting a plane
For $x in R_w$ let $"rep"(x)$ denote its least nonnegative representative, in the interval $[0,2^w)$. Write $ν(x)$ for the number of trailing zero bits, with $ν(0)=w$. For a polynomial or vector take the minimum over its entries. A primitive object has valuation zero.

*Content.* Set $e=ν(Q)$. If $e=w$, return the zero product. Otherwise put $m=w-e$ and form $P$ over $R_m$ by shifting each coefficient of $Q$ right by $e$. Then $Q$ is a product exactly when $P$ is. Indeed, if $Q=L M≠0$, write $r=ν(L)$ and $s=ν(M)$. Necessarily $r+s<w$. After removing these powers of two the factors have nonzero reductions modulo two, and their product is nonzero over the polynomial ring over $𝔽_2$. Hence $e=r+s$, and the shifted factors give $P$. Conversely, lift any factors of $P$ by representatives and multiply the first by $2^e$. Any lift ambiguity vanishes in $R_w$.

== An odd mixed coefficient
Write $D_i=B_P(e_i,X)$ for the polar row, where $B_P(U,V)=P(U+V)-P(U)-P(V)$. Its diagonal entry is $2P_(i i)$. Choose $i≠j$ with $b=P_(i j)$ odd. Set $a=P_(i i)$, $c=P_(j j)$ and $Δ=b^2-4a c$. In particular $Δ$ is a unit.

#thm("Lemma 1 (polar test)", (rf+"crossTest_iff",))[
  The form $P$ is a product if and only if $a c$ is even and
  $ Δ P = b D_i D_j - a D_j^2 - c D_i^2. $ <polar>
]
*Necessity.* If $P=L M$, then $D_i=L_i M + M_i L$ and likewise for $j$. Substituting these identities on the right, the coefficients of $L^2$ and $M^2$ vanish. The multiplier of $L M$ is $(L_i M_j-L_j M_i)^2=Δ$. If $a$ and $c$ were both odd, all four pivot entries would be odd, forcing $b$ even.

*Sufficiency.* Set $f(t)=a t^2-b t+c$. Choose $t_0=0$ if $c$ is even and $1$ otherwise. The gate makes $f(t_0)$ even. Since $f'(t)$ is odd, at each precision $k≥1$ exactly one of $t$ and $t+2^k$ lifts a root to precision~#box[$k+1$]. Thus a root $t$ exists in $R_m$. Put
$ δ=b-2a t, quad E=D_j-t D_i, quad G=δ D_i-a E. $
Expansion gives $E G=b D_i D_j-a D_j^2+(a t^2-b t)D_i^2=Δ P$. Also $δ^2=Δ+4a f(t)=Δ$. Thus $(δ^(-1) E)(δ^(-1) G)=P$. The algorithm checks the gate and identity alone. The root and inverse enter only the existence argument. #h(1fr) $square$

*What a minor would lose.* Modulo two, $b=1$ makes the pivot basis symplectic. Its binary Arf invariant is $a c$, exactly the obstruction in Lemma 1. For a third index $k$, write $u=P_(i k)$, $v=P_(j k)$ and $g=P_(k k)$. Direct expansion gives
$ det mat(2a,b,u; b,2c,v; u,v,2g) = 2(b u v - a v^2 - c u^2 - Δ g). $
The parenthesis is the discrepancy in the $X_k^2$ coefficient of the polar test. A vanishing determinant checks only twice this discrepancy. For instance $X Y+2^(m-1) Z^2$ has the same polarization as $X Y$ in $R_m$, but fails the identity. These observations explain the choice of test and are informal consequences of the formulas.

#pagebreak()
= The singular branch
Assume every mixed coefficient of the primitive form $P$ is even. Some $a=P_(i i)$ is odd. Define #box[$H(x)=floor("rep"(x)/2)$], interpreted back in the current ring. Set
$ C_i=a, quad C_k=H(P_(i k)) space (k≠i), quad S=C^2-a P, $
where $C=sum_k C_k X_k$. We have $2C=D_i$. If $P=L M$, then
$ (M_i L-C)^2=C^2+M_i L(M_i L-2C)=C^2-a P. $
Conversely, $S=Z^2$ implies $P=a^(-1)(C+Z)(C-Z)$. This calculation never cancels two. It reduces product recognition to recognizing a formal square.

*Removing square content.* If $S=0$, accept. Otherwise compute $h=ν(S)$ over all coefficients. A square has $h=2s$ by the content argument of §3. For even $h$, set $r=m-h$ and $T=S/2^h$ over $R_r$, using exact shifts. A square root of $S$ descends after shifting by $s$. Conversely a root of $T$ lifts by representatives followed by scaling by $2^s$. A primitive square must have an odd diagonal, since a primitive linear form has an odd coordinate.

#thm("Lemma 2 (one-bit precision invariance)", (rn+"formalSquare_eq_of_highBit",))[
  Let $r≥2$ and let $Y,Z$ be linear forms over $R_r$. If every coefficient of $Y-Z$ is a multiple of $2^(r-1)$, then $Y^2=Z^2$ in $R_r$.
]
Write $Y=Z+2^(r-1)W$. The mixed correction in the square expansion has a factor $2^r$, and the final term has a factor $2^(2r-2)$. Since $2r-2≥r$, both vanish modulo $2^r$. The Lean proof packages this through the public corollary `formalSquare_eq_of_highBit`, whose proof uses a private two-torsion helper in `Dyadic/RankOne/Constructive.lean`.

#thm("Theorem 2 (scaled square at reduced precision)", (rf+"squarePivot_iff", rf+"primitiveSquare_iff", rf+"squareTest_iff"))[
  Let $T$ over $R_r$ have odd $d=T_(j j)$. For $r=1$ set $K_k=T_(k k)$. For $r≥2$ set $K_k=H(B_T(e_j,e_k))$. Then
  $ T " is a square" quad ⟺ quad "rep"(d) equiv 1 mod 8 quad "and" quad K^2=d T. $
]
*Proof.* The congruence is in the integers on the representative in $[0,2^r)$. At $r=1,2$ it requires that representative to equal one. An odd square has representative one at widths one and two, and is one modulo eight thereafter. Conversely, when $r≥3$ write $"rep"(d)=1+8v$. The polynomial $t^2+t-2v$ has simple root zero modulo two, so it has a lifted root. Then $(1+2t)^2=d$. At widths one and two take the root one. Thus if the tests pass there exists a unit $u$ with $u^2=d$ and $(u^(-1)K)^2=T$.

For necessity let $T=Y^2$. Then $d=Y_j^2$. At width one, $K_k=T_(k k)=Y_k^2=Y_k$, so the diagonal rule gives $K=Y$. For $r≥2$, each entry $B_T(e_j,e_k)=2Y_j Y_k$ is even, and doubling its canonical half recovers it. Thus $2K=2Y_j Y$. In $R_r$, the kernel of multiplication by two consists of multiples of $2^(r-1)$, so Lemma~2 gives $K^2=(Y_j Y)^2=d T$. It also shows why the square is independent of the chosen half-row lift. At $r=1$, the polar row vanishes because $B_T(e_j,e_k)=2 Y_j Y_k=0$ in $R_1$; halving it cannot recover $Y$, which is why the diagonal rule is necessary. #h(1fr) $square$

*Rejecting nonsquares.* For arbitrary input, halving an odd mixed coefficient simply takes the floor. The full identity rejects any incompatible row. In the opening example $K=X$ and $d=1$, so $K^2$ misses $4Y^2$.

#pagebreak()
= Decision without witnesses
The following pseudocode uses views. A reference to a shifted form, a polar row or a product requests just the needed coefficient. Equality compares every unordered pair, including repeated indices. The notation $ν$ always ranges over the full form here.

#block(width: 100%, inset: 10pt, stroke: 0.5pt + ink)[
  *Algorithm 1*   #h(6pt) Decide whether $Q$ is a product over $R_w$
  #v(3pt)
  ```
  e ← content(Q, w)
  if e = w then accept
  m ← w − e
  P ← shift(Q, e)
  if some mixed coefficient of P is odd then
      (i,j) ← first such position
      (a,b,c) ← (Pii, Pij, Pjj)
      if a and c are both odd then reject
      return (b² − 4ac)P = b Di Dj − a Dj² − c Di²
  i ← first odd diagonal of P
  a ← Pii
  C ← centered row at i
  S ← C² − aP
  h ← content(S, m)
  if h = m then accept
  if h is odd then reject
  T ← shift(S, h)
  if T has no odd diagonal then reject
  j ← first odd diagonal of T
  d ← Tjj
  if representative(d) mod 8 ≠ 1 then reject
  K ← diagonal(T) if m − h = 1 else half(polar row j of T)
  return K² = dT
  ```
]
*Proof of Theorem 1.* Content reduction preserves membership. In the first branch Lemma 1 is necessary and sufficient. In the second, primitivity supplies the pivot. The centering identity reduces membership to a square, and square content reduction followed by Theorem 2 decides exactly that predicate. Every test uses coefficient arithmetic, shifts, comparisons or bit operations. In particular, the scalar congruence test reads only the low bits. Section 6 proves agreement with construction. #h(1fr) $square$

*Two precision changes.* Over $R_5$, take $Q=2X^2+24Y^2$. Removing content one gives $P=X^2+12Y^2$ over $R_4$. Centering gives $S=4Y^2$. Its content two leaves $T=Y^2$ over $R_2$. The pivot is one and the scaled-square check succeeds. Lifting gives $Z=2Y$, then $Q=2(X+2Y)(X-2Y)$ modulo 32.

*Why use full content?* Over $R_3$ the target $4X^2+2X Y+4Y^2$ has diagonal minimum two but full minimum one. A decision procedure that discarded two bits before checking divisibility could lose the obstruction. The constructive path has an additional safeguard.

#pagebreak()
= Constructing one candidate
#thm("Theorem 3 (factorization)", (rn+"factorRankOne?_sound", rn+"factorRankOne?_complete_of_factorization", rn+"factorRankOne?_isSome_iff", rn+"factorRankOne?_zero", rn+"constructiveRankOneDecision_spec"))[
  For $n,w ≥ 1$ the constructive procedure returns a pair with formal product $Q$ exactly on positive instances. It constructs at most one candidate pair. For $Q=0$ it returns the canonical pair $(X_0,0)$.
]
The algorithm chooses the same kind of pivot as in Algorithm 1. It computes a fixed set of scalar parameters, defines both factors coordinate by coordinate, and checks their full product at active precision. It restores content by multiplying the first lifted factor by $2^e$. The final check proves soundness even when a scalar routine ran outside its success hypotheses. We prove completeness assuming a product exists.

*Mixed pivot.* Use the root $t$ of §3. With the notation there, expansion for an arbitrary trial value gives
$ E G=δ^2 P+f(t)(D_i^2-4a P). $
Indeed, substitute the polar identity and $δ^2=Δ+4a f(t)$. At a root set $z=-1/f'(t)$, so $z δ=1$. The pair is $z E$ and $D_i-a z E=z G$. Over $R_4$ take coefficients $(a,b,c)=(2,7,3)$. The root $3$ gives derivative $5$, inverse $13$ and $z=3$. The reconstructed vectors $(1,3)$ and $(2,1)$ give exactly $(2,7,3)$.

*Diagonal pivot.* Compute $a^(-1)$ and use the minimum valuation of the diagonal of $S$. On a square this equals its full content, since a root coordinate of minimal valuation attains the minimum on the diagonal after squaring. A zero diagonal therefore implies $S=0$ on a positive input. Take $Z=0$ in this case. Otherwise reject an odd minimum. For an even minimum $d_0$, choose the first minimizing index $j$ and shift every coefficient of $S$ right by $d_0$ to form $T$. Set $d=T_(j j)$ and define $K$ as in Theorem 2 at the residual width. This shift is exact on positive inputs. On negative inputs it may truncate mixed entries. Recover a root of $T$ as its diagonal at width one and as $u^(-1)K$ at higher widths, with $u^2=d$. Lift to $Z$ as in §4 and use $a^(-1)(C+Z), C-Z$. Verification catches any invalid truncation on a negative input. For example, $(1,6,0)$ over $R_3$ has $C=X+3Y$ and $S=Y^2$. One possible $Z$ is $7Y$, giving factors $X+2Y$ and $X+4Y$. #h(1fr) $square$

#thm("Lemma 3 (coupled Newton)", (rn+"coupledNewton_iteration_contract",))[
  Let $w≥1$, $f(t)=A t^2+B t+C$ over $R_w$, and let $B$ be odd. Set $t_0="rep"(C) mod 2$ and $u_0=1$, and assume $f(t_0)$ is even. At each round set $t'=t-u f(t)$ and then $u'=u(2-u f'(t'))$. After $ceil(log_2 w)$ rounds, both $f(t)=0$ and $1-u f'(t)=0$. At $w=1$ the count is zero and the seed already satisfies both equations.
]
*Proof.* Suppose $f(t)$ and $1-u f'(t)$ vanish modulo $2^k$. This holds initially for $k=1$ by compatibility and oddness of $B$. Substituting $t'=t-u f(t)$ gives the exact identity
$ f(t') = f(t)(1-u f'(t)) + A u^2 f(t)^2. $
Thus the new residual vanishes modulo $2^(min(2k,w))$. Since $t'-t$ is divisible by $2^k$, so is $f'(t')-f'(t)=2 A(t'-t)$. Hence $1-u f'(t')$ still vanishes modulo $2^k$. Evaluating the inverse update at this new point gives
$ 1-u' f'(t') = (1-u f'(t'))^2. $
Both precisions therefore double up to the width cap. After $ceil(log_2 w)$ rounds they reach $w$. #h(1fr) $square$

The three applications are the odd-cross quadratic, the linear inverse equation $a t-1$, and the normalized square-root equation $t^2+t-2v$ (the last call is used only when its residual width is at least three). Thus construction performs at most two coupled executions. This is an arithmetic correctness theorem; its source and RAM execution costs are established separately.

#pagebreak()
= Exact coefficient-query complexity
A query specifies one unordered pair and returns its entire coefficient. A deterministic tree may choose the next pair from earlier answers. Its depth counts queries including repetitions. Computation and internal memory are unrestricted. Write $D(n,w)$ for the least worst-case depth of an exact decision tree.

#thm("Proposition 1 (exact depth)", (rn+"rankOneDecisionDepthOptimal", rn+"rankOneDecisionDepth_one", rn+"rankOneConstructiveQueryDepthOptimal"))[
  For every $w≥1$, $D(1,w)=0$ and $D(n,w)=N$ for $n≥2$. Producing a pair in dimension one takes exactly one query in the worst case.
]
*Proof.* The upper bound for $n≥2$ reads the triangle once into a buffer of $N$ coefficients and applies Algorithm 1. The Lean loader instead uses the noncomputable `rankOneDecisionFunction` on the buffered input. Both decide the same predicate and internal computation is free. For the lower bound we use sensitivity [BW]. If each position of one input can individually be changed to reverse the answer, then the path on that input queries them all. Indeed, a change at an unread position preserves every answer and, inductively, the path to the leaf.

*Three or more variables.* Use the positive instance
$ Q_star=(X_1+X_2)(X_0+X_1+X_2). $
Increment any one coefficient by one. It suffices to rule out a product modulo two. For a hypothetical product write $v_i=(L_i,M_i)$ over $𝔽_2$. A diagonal one forces $v_i=(1,1)$, denoted $p$. A mixed coefficient is the determinant of its two vectors. In the unchanged core, $v_1=v_2=p$ and $v_0$ has weight one. Thus the mixed coefficients at $01,02,12$ are $1,1,0$.

- Flipping diagonal zero forces all three vectors to be $p$, contradicting $Q_(0 1)=1$ since #box[$det(p,p)=0$]. Flipping diagonal one forces $v_1≠p$ but its determinant with $v_2=p$ remains zero, so $v_1=0$, contradicting the coefficient at $01$. Diagonal two is symmetric.
- Flipping one mixed core coefficient either separates two equal determinants with $v_0$ or makes the determinant of $p$ with itself one.
- Flipping a new diagonal at $k≥3$ forces $v_k=p$, contradicting the zero entry at $0k$. If a mixed entry involving $k$ changes, at least one of $1k,2k$ stays zero. Hence $v_k$ is parallel to $p$, and its zero diagonal forces $v_k=0$. This also rules out a change between two new indices.

*Two variables.* The negative instance $X^2+X Y+Y^2$ fails modulo two. Setting either diagonal to zero yields a product. Replacing the mixed coefficient by two gives $(X+Y)^2$, even at width one. All three positions are necessary.

*One variable.* Every $a X^2$ equals $X(a X)$. A fixed pair cannot produce both zero and $X^2$, proving the construction bound. #h(1fr) $square$

#pagebreak()
= Cost of the two programs
Let $ell=ceil(log_2 w)$ and $B=n^2+ell$. The input is already packed in upper-triangular row order, one coefficient per word. A load, store, arithmetic instruction, comparison, branch or shift costs one step. Multiplication on data words keeps the low $w$ bits. Address arithmetic uses $O(log(n+w))$-bit control registers.

#thm("Theorem 4 (RAM execution)", (rr+"ramRootFree_correct", rn+"ramSolver_end_to_end"))[
  For $n,w ≥ 1$, from the packed initial state both programs reach a first terminal state without faults, preserve the input and use 25 writable words excluding input and output. Decision takes at most $502 B$ instructions and performs no stores. Factorization takes at most $4521 B$ instructions and $8N+105n$ input loads. It writes exactly $2n$ words on success and none on rejection.
]
*Where the bound comes from.* The start address of row $i$ is $i(2n-i+1)/2$. Adding $j-i$ locates a coefficient in constant time. The bitwise OR of a collection has the minimum trailing-zero count of its entries, using the active width as the count for zero. Binary search on the low zero bits costs $O(1+ell)$ once per aggregate. No per-coefficient valuation loop is needed.

After pivot selection each coefficient of $S$ or a polar product depends on a bounded number of original entries. For example, $S_(k l)$ for $k≠l$ uses $2 C_k C_l-a P_(k l)$. Recomputing both coordinates from the pivot row at each visit replaces a stored vector by a fixed number of loads. A constant number of triangular sweeps costs $O(N)$. Newton is confined to at most two scalar calls in construction. After checking the candidate the program recomputes its coordinates for ordered emission. In detail, checking a mixed cell evaluates the two candidate coordinates at each of its two indices, compares their cross product sum with the input and discards those coordinates. Only the scalar parameters, cursors and accumulated verdict must survive between cells. A separate pass revisits each index once, reconstructs the pair and writes it in order. The output is never a scratch buffer. Rejection performs no stores.

The detailed instruction bounds follow from the segment contracts for the two fixed programs. For instance, decision uses at most $18+9n+6N+11 ell$ steps in the front end, $44+116n+308N+11 ell$ in the active phase and one final halt. Their sum is at most $502B$ because $1≤n≤n^2$ and $N≤n^2$. Appendix A records the machine and proof boundaries.

*Optimality.* A deterministic machine reading one coefficient per input load induces a query tree. Construction also decides membership by its success flag. Proposition 1 therefore forces $Ω(n^2)$ time in the worst case for both tasks. This matches the upper bounds when $log w=O(n^2)$. We have no matching lower bound for the additive $log w$ term. Nor does the oracle loader's exact depth imply that a constant-workspace program reads each input only once.

#pagebreak()
#heading(numbering: none)[Appendix A. Verification and model boundaries]
The Lean development separates the polynomial specification, executable definitions, charged source evaluations and concrete instruction traces. As in earlier verified factoring work [DJTY], bridging representations is part of the proof. Here the last bridge concerns two fixed-register RAM programs with $w$-bit data and $O(log(n+w))$-bit controls. The following entries are upper bounds. Logical reads belong to the source model, loads to the machine trace.

#align(center)[#table(columns: (auto, auto, auto, auto), align: (left, right, right, right), stroke: none, inset: 5pt,
  table.hline(), table.header([*Execution*],[*Steps*],[*Reads or loads*],[*Words*]), table.hline(stroke: 0.5pt),
  [Decision, source], [$362B$], [$3+4n+10N$], [37],
  [Construction, source], [$550B$], [$5+14n+13N$], [58],
  [Decision, RAM], [$502B$], [at most steps], [25],
  [Construction, RAM], [$4521B$], [$8N+105n$], [25], table.hline())]

*Storage.* Eight data registers hold $w$ bits each. Sixteen control registers are bounded by $max(8192,2^(2 ceil(log_2(n+w+2))+2))$. One control word packs the program counter and status. Control words may be wider than data words. Immutable input, fixed code and the output stream are excluded. The model charges indexed memory operations, including instructions used to compute addresses. It gives no bound on bit operations, Lean list traversal time or compiled heap allocation.

*Trace semantics.* Both runs have positive length, running strict prefixes and absorbing terminal states. The decision program uses `exitZero` for acceptance and `exitActive` for rejection. The witness-producing program has a separate output contract. Its trace satisfies $V(896)+V(913)=V(918)$, where $V$ counts visits before the first stop. There are $n$ visits to 913 on nonzero success and zero otherwise. The balance equation alone does not determine individual counts at 896 or 918. Counts seen in finite tests carry no universal quantifier.

*Trace references.*
#block(above: 7pt, below: 8pt)[
  #set par(justify: false, leading: .44em)
  #grid(columns: (10em, 1fr), column-gutter: 10pt, row-gutter: 8pt,
    [`Dyadic.RamRootFree`], [
      `ramRootFree_firstTerminal` \
      `firstTerminalRun_unique` \
      `firstTerminalRun_absorbs`
    ],
    [`Dyadic.RankOne`], [
      `ramSolverFirstTerminalRun` \
      `ramSolverFirstTerminalRun_exists` \
      `ramSolverFirstTerminalRun_unique` \
      `ramSolver_end_to_end_flow_balance` \
      `ramSolver_end_to_end_soundness_flow_balance`
    ],
  )
]

*Checked examples.* The two polar examples in §6 are covered by `ExhaustiveCheck.PolarExamples`. For $f=t^2-3t+2$ at width 16 the coupled routine returns $(2,1)$. Reusing the old derivative can fail even the root equation, as checked by `CoupledNewton.old_derivative_regression_w16_fails`.

*Scope.* The paired Challenge and Solution comparison covers the ten theorem roots and supplied constructor definition listed in the reader’s guide. The separate RAM programs and their cost contracts are library results outside those Comparator roots. Classifier contracts specify further tasks. Local audits and a successful layout preflight do not constitute official Palomar acceptance.

#pagebreak()
#heading(numbering: none)[Appendix B. Proof index]
Each row below is generated from the theorem heading in this manuscript. Names are relative to `Dyadic.RankOne` except where fully qualified. The index identifies proof dependencies. The prose, literature assessment and asymptotic interpretation require mathematical review.

#context {
  for entry in query(<lean-claim>) {
    let v = entry.value
    block(above: 6pt, below: 6pt, breakable: false)[
      #set par(justify: false, leading: .36em)
      #set text(hyphenate: false)
      #grid(
        columns: (40fr, 60fr), column-gutter: 15pt,
        text(size: 9.5pt, weight: "bold", v.title.replace("reduced precision", "reduced\u{a0}precision")),
        stack(dir: ttb, spacing: 3pt,
          ..v.lean.map(x => raw(x.replace("Dyadic.RankOne.", "")))),
      )
    ]
  }
}
Additional source and RAM execution contracts remain library results outside the compared statement list. See `docs/claims-and-costs.md` for the complete claim crosswalk.

#heading(numbering: none)[References]
#set text(size: 9.8pt)
#set par(justify: false)
#set par(leading: .5em)
#refitem("B", "https://doi.org/10.1007/BFb0070341")[R. Baeza. _Quadratic Forms Over Semilocal Rings_. Lecture Notes in Mathematics 655, Springer (1978).]
#refitem("BW", "https://doi.org/10.1016/S0304-3975(01)00144-X")[H. Buhrman and R. de Wolf. Complexity measures and decision tree complexity: a survey. _Theoretical Computer Science_ 288 (2002), 21–43.]
#refitem("C", "https://math.stanford.edu/~conrad/249BW17Page/handouts/quadform.pdf")[B. Conrad. Isomorphisms of quadratic spaces. Stanford Math 249B, course notes.]
#refitem("CDS", "https://doi.org/10.1016/j.jsc.2024.102314")[S. Chakrabarti, A. Dwivedi and N. Saxena. Solving polynomial systems over non-fields and applications to modular polynomial factoring. _Journal of Symbolic Computation_ 125 (2024), 102314.]
#refitem("CS", "https://doi.org/10.1007/978-1-4757-6568-7")[J. H. Conway and N. J. A. Sloane. _Sphere Packings, Lattices and Groups_. 3rd ed., Springer (1999), ch.~15.]
#refitem("DH", "https://arxiv.org/abs/1409.6199")[C. Dubey and T. Holenstein. Computing the $p$-adic canonical quadratic form in polynomial time. arXiv:1409.6199 (2014).]
#refitem("DJTY", "https://doi.org/10.1007/s10817-019-09526-y")[J. Divasón, S. J. C. Joosten, R. Thiemann and A. Yamada. A verified implementation of the Berlekamp–Zassenhaus factorization algorithm. _Journal of Automated Reasoning_ 64 (2020), 699–735.]
#refitem("DMR", "https://doi.org/10.7546/nntdm.2019.25.1.75-83")[S. M. Dehnavi, M. R. Mirzaee Shamsabad and A. Mahmoodi Rishakani. Complete solving the quadratic equation mod $2^n$. _Notes on Number Theory and Discrete Mathematics_ 25(1) (2019), 75–83.]
#refitem("DMS", "https://doi.org/10.1016/j.jsc.2020.10.001")[A. Dwivedi, R. Mittal and N. Saxena. Efficiently factoring polynomials modulo $p^4$. _Journal of Symbolic Computation_ 104 (2021), 805–823.]
#refitem("GR", "https://doi.org/10.1016/j.jsc.2011.08.006")[M. Giesbrecht and D. S. Roche. Detecting lacunary perfect powers and computing their roots. _Journal of Symbolic Computation_ 46(11) (2011), 1242–1259.]
#refitem("KL", "https://doi.org/10.4169/math.mag.87.1.25")[B. G. Kronenthal and F. Lazebnik. When can you factor a quadratic form? _Mathematics Magazine_ 87(1) (2014), 25–36.]
#refitem("L", "https://doi.org/10.1007/s00200-010-0121-5")[G. Lecerf. New recombination algorithms for bivariate polynomial factorization based on Hensel lifting. _Applicable Algebra in Engineering, Communication and Computing_ 21(2) (2010), 151–176.]
#refitem("S", "https://doi.org/10.1016/j.ffa.2004.05.001")[A. Sălăgean. Factoring polynomials over $ℤ \/ 4ℤ$ and over certain Galois rings. _Finite Fields and Their Applications_ 11 (2005), 56–70.]
