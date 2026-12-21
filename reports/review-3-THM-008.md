# Targeted re-check of THM-008 (local rings), corrected version of 2026-12-22

## Scope

File: `research/algebraic/THM-005-010-structure-of-K0.md`, section "THM-008 — Local rings" (lines 56–68): the Statement, the "Preliminary (noncommutative case; corrected 2026-12-22)" steps 1–3, and the "Proof". Context checked: `00-conventions.md` (modules are unital **left** modules; $\mathbf P(R)$ = f.g. projective left modules) and `THM-001-K0-field.md` §4 (the "general form" invoked at the end).

Method: I wrote my own proof first (`/tmp/review3/independent-solution.md`), using only $R\mathfrak m\subseteq\mathfrak m$ until two-sidedness was established (my route: left-invertibility criterion $\to$ $1-a\in R^\times$ for $a\in\mathfrak m$ $\to$ two-sidedness via the idempotent-type identity $(1-rt)r=0$). Then I checked each line of the repository text for use of a property not yet established at that point. The repository uses a different, shorter route to two-sidedness (the map $f_r$); I verified it independently.

Setting throughout: $R$ associative unital, $\mathfrak m$ its unique maximal left ideal, $k=R/\mathfrak m$.

## Findings

**F1 — ok (check (a): first use of $R/\mathfrak m$ as a ring).**
Step 1 uses $R/\mathfrak m$ only as a left $R$-module (explicitly flagged: "here $R/\mathfrak m$ is only a simple **left module**"). Step 2 uses only ring elements of $R$ and the inclusion $\mathfrak m x\subseteq\mathfrak m$ from step 1. The first use of $R/\mathfrak m$ as a ring is step 3 ("Consequently $R/\mathfrak m$ is a division **ring**"), which comes after step 1. Correct ordering; no circularity remains. The circularity described in the correction history (deducing $y\notin\mathfrak m$ from $yx=1$ before knowing $\mathfrak mR\subseteq\mathfrak m$) is genuinely removed: in step 2 the deduction is now explicitly justified "by step 1".

**F2 — ok, with an imprecision (check (b): the map $f_r$).**
Quote: "consider the left-module map $f_r:R\to R/\mathfrak m$, $a\mapsto ar+\mathfrak m$ … If $f_r=0$ its kernel is $R$; otherwise $f_r$ is onto the simple module $R/\mathfrak m$, so $\ker f_r$ is a maximal left ideal".

Verification. Well defined: it is the composite of right multiplication $\rho_r:R\to R$, $a\mapsto ar$, with the quotient map $R\to R/\mathfrak m$; no choice is involved. Left $R$-linear: $f_r(ba)=(ba)r+\mathfrak m=b(ar)+\mathfrak m=b\cdot f_r(a)$, using only associativity and the left module structure of $R/\mathfrak m$ (which needs only that $\mathfrak m$ is a left ideal). $R/\mathfrak m$ is simple because $\mathfrak m$ is a maximal left ideal (correspondence theorem). The image of $f_r$ is a submodule of a simple module, hence $0$ or everything, so the case split is exhaustive. If onto, $R/\ker f_r\cong R/\mathfrak m$ is simple, so $\ker f_r$ is a maximal left ideal, hence $=\mathfrak m$. In both cases $\mathfrak m\subseteq\ker f_r=\{a: ar\in\mathfrak m\}$, i.e. $\mathfrak m r\subseteq\mathfrak m$. Correct and complete.

Imprecision: the word "otherwise … onto" silently uses "a nonzero submodule of a simple module is the whole module". Suggested fix text:
> "The image $f_r(R)$ is a submodule of the simple module $R/\mathfrak m$, so either $f_r=0$ (kernel $R$) or $f_r$ is onto, in which case $R/\ker f_r\cong R/\mathfrak m$ is simple and $\ker f_r$ is a maximal left ideal, hence equal to $\mathfrak m$."

Severity: imprecision.

**F3 — gap (minor) (check (c): units).**
Quote: "If $x\notin\mathfrak m$, then $Rx=R$ … so $yx=1$ … $z=z(yx)=(zy)x=x$ and $xy=1$. So $R\setminus\mathfrak m=R^\times$."

The argument proves $R\setminus\mathfrak m\subseteq R^\times$ correctly: $Rx\neq R$ would force $Rx\subseteq\mathfrak m$ (Zorn), hence $x\in\mathfrak m$; then $y\in\mathfrak m\Rightarrow 1=yx\in\mathfrak mR\subseteq\mathfrak m$ uses step 1 legitimately; and the left-inverse-equals-right-inverse computation is right. The reverse inclusion $R^\times\subseteq R\setminus\mathfrak m$ is not stated. It is a one-liner, but the equality "$=$" is asserted. Fix text, to append:
> "Conversely, if $u\in R^\times\cap\mathfrak m$ then $1=u^{-1}u\in\mathfrak m$, impossible; so $R^\times\subseteq R\setminus\mathfrak m$."

Severity: gap (trivial to close). It does not affect step 3, which only needs $R\setminus\mathfrak m\subseteq R^\times$ plus $1\notin\mathfrak m$.

**F4 — imprecision (step 3).**
Quote: "Consequently $R/\mathfrak m$ is a division **ring** … and $\mathfrak m=J(R)$".
Correct: $k\neq0$ because $1\notin\mathfrak m$; a nonzero class $x+\mathfrak m$ has $x\notin\mathfrak m$, so $x\in R^\times$ and $x^{-1}+\mathfrak m$ is a two-sided inverse; $J(R)$, the intersection of all maximal left ideals, is $\mathfrak m$. The non-triviality $k\neq 0$ is not mentioned. Fix text: "($k\neq0$ since $1\notin\mathfrak m$; the inverse of $x+\mathfrak m\neq0$ is $x^{-1}+\mathfrak m$.)" Severity: imprecision.

**F5 — imprecision (notation clash).**
Quote (Proof): "Let $P\in\mathbf P(R)$ and $r=\dim_k P/\mathfrak mP$". The letter $r$ was used as a ring element in the Preliminary ($f_r$, $\mathfrak mr\subseteq\mathfrak m$). Harmless but avoidable. Fix: rename the rank $n$ (and $s\mapsto n'$). Also "$\mathfrak m=\mathrm{rad}\,R$" in the Proof vs. "$\mathfrak m=J(R)$" in step 3: use one notation. Severity: imprecision.

**F6 — ok, with imprecision (check (d): $P/\mathfrak mP$ as a $k$-module; use of $k\otimes_R-$).**
Quote: "Reducing mod $\mathfrak m$ (i.e. applying $k\otimes_R-$, which preserves $\oplus$)".

Sides. $P$ is a left $R$-module (conventions). For $k\otimes_R P$ to make sense, $k$ must be a **right** $R$-module; the action $(x+\mathfrak m)r=xr+\mathfrak m$ is well defined exactly because $\mathfrak mR\subseteq\mathfrak m$ (Preliminary step 1). Then $k$ is a $(k,R)$-bimodule, $k\otimes_RP$ is a **left** $k$-module, and $k\otimes_RP\cong P/\mathfrak mP$ (right exactness of $-\otimes_RP$ on $0\to\mathfrak m\to R\to k\to0$, with the image of $\mathfrak m\otimes_RP$ equal to $\mathfrak mP$). Independently of the tensor product, $P/\mathfrak mP$ is a left $R$-module annihilated by $\mathfrak m$, hence a left $k$-module once $k$ is a ring (step 3). So the usage is correct and the ordering is correct (it comes after steps 1 and 3). The text does not say that the right $R$-module structure on $k$ depends on step 1; given that the whole point of the 2026-12-22 correction is to track where two-sidedness is used, this is worth one clause. Fix text:
> "Reducing mod $\mathfrak m$, i.e. applying $k\otimes_R-$ (here $k=R/\mathfrak m$ is a $(k,R)$-bimodule, the right $R$-action being well defined by step 1; $k\otimes_RP\cong P/\mathfrak mP$ as left $k$-modules), which preserves finite direct sums:"

Severity: imprecision.

**F7 — ok, with imprecision (check (d): Nakayama and dimension count).**
- "$r=\dim_k P/\mathfrak mP$ (finite)": $P/\mathfrak mP$ is a f.g. left $k$-module, so a finite-dimensional left vector space over the division ring $k$; its dimension is well defined by invariance of dimension over division rings (THM-001, F2, recorded there as holding for division rings). The text does not cite this; suggest "(finite and well defined by THM-001 (F2) for the division ring $k$)".
- "By Nakayama's lemma ($P$ f.g., $\mathfrak m=\mathrm{rad}\,R$) the $x_i$ generate $P$": the form used is "$N+\mathfrak mP=P$, $P$ f.g. $\Rightarrow N=P$", with $N=\sum Rx_i$; $N+\mathfrak mP=P$ holds because the images of the $x_i$ span $P/\mathfrak mP$ over $k$, hence over $R$. Valid for noncommutative $R$ and the Jacobson radical; the needed input ($1-a\in R^\times$ for $a\in\mathfrak m$) follows from step 2 since $1-a\notin\mathfrak m$. Nakayama is cited, not proved, in the repository; acceptable as a standard fact, but a pointer or the three-line proof would make the section self-contained.
- "$K$ is f.g. (a quotient of $R^r$)": correct (direct summand, hence image of the projection).
- "$k^r\cong P/\mathfrak mP\oplus K/\mathfrak mK=k^r\oplus K/\mathfrak mK$, so $K/\mathfrak mK=0$ by dimension count over the division ring $k$": correct. The isomorphism $R^r\cong P\oplus K$ induces an isomorphism of left $k$-modules after reduction (reduction is a functor and commutes with finite $\oplus$). $K/\mathfrak mK$ is a subspace of the finite-dimensional $k^r$, so $\dim$ is finite and additive, giving $r=r+\dim_kK/\mathfrak mK$. The dimension count needs only well-definedness and additivity of $\dim$ over a division ring — both standard and valid noncommutatively.
- "$K=0$ by Nakayama": $K$ f.g. and $K=\mathfrak mK$; correct.

Severity: imprecision (missing citations), no error.

**F8 — ok (check (e): uniqueness of rank).**
Quote: "$R^r\cong R^s\Rightarrow k^r\cong k^s\Rightarrow r=s$". Reduction mod $\mathfrak m$ is functorial ($f(\mathfrak mM)\subseteq\mathfrak mN$ for $R$-linear $f$), and $R^n/\mathfrak mR^n\cong k^n$ as left $k$-modules; then invariance of dimension over the division ring $k$ gives $r=s$. Correct. Suggest citing THM-001 (F2) here too.

**F9 — ok (final step).**
Quote: "Now apply the general form of THM-001 (§4 there: IBN + all f.g. projectives free)." THM-001 §4 records: for any ring with IBN in which every f.g. projective is free, $K_0(R)\cong\mathbb Z$ generated by $[R]$. Uniqueness of rank (F8) is exactly IBN for $R$, and freeness is the main Proof. The conclusion $[R]\mapsto1$ follows. Correct.

**F10 — ok (statement and status line).**
The Statement correctly says "unique maximal left ideal" and the proof uses only that hypothesis. The status table entry ("targeted re-check pending") can be updated once this report has been read; the claim in the correction history about the earlier circularity matches what the earlier text would have needed (closure of $\mathfrak m$ under right multiplication by $x$).

## Comparison with the independent solution

Both proofs establish two-sidedness before using $R/\mathfrak m$ as a ring or deducing $y\notin\mathfrak m$ from $yx=1$. The repository's $f_r$-argument is shorter than mine and needs neither Zorn nor the lemma $1-a\in R^\times$ at that stage; it uses only maximality of $\mathfrak m$ (simplicity of $R/\mathfrak m$) and uniqueness. The remaining steps (units, division ring, Nakayama, splitting, dimension count, rank uniqueness) match my Steps 3–8 in substance. My Step 6 concludes $K/\mathfrak mK=0$ by noting that the induced map $k^n\to P/\mathfrak mP$ is an isomorphism that vanishes on $K/\mathfrak mK$; the repository's dimension count is an equally valid alternative.

## Verdict

**Accepted with minor corrections.** No errors. The 2026-12-22 fix removes the circularity: right closure of $\mathfrak m$ is proved in step 1 by an argument that uses $R/\mathfrak m$ only as a simple left module, and every later use of $\mathfrak mR\subseteq\mathfrak m$ (step 2's $y\in\mathfrak m\Rightarrow yx\in\mathfrak m$; $R/\mathfrak m$ as a ring; $k$ as a right $R$-module in $k\otimes_R-$) comes after it. Corrections to apply: F3 (state the trivial reverse inclusion $R^\times\subseteq R\setminus\mathfrak m$); F2, F4, F6, F7, F8 (one-clause clarifications and citations to THM-001 (F2)); F5 (notation).
