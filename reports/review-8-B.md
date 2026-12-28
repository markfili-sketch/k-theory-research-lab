# Review B: LEM-011, THM-029 to THM-036

**Follow-up (author, 2026-12-28).** All findings were applied. The Lean lemmas added for findings 1, 3 and 5, and `Regular.lean` and `isDedekindDomain_iff_invertible`, written after this review, were not reviewed again. The reviewer is a separate agent of the same model family; it read a copy of commit 6d9bb59.

**This is an AI review, not a human one.** No mathematician has checked it. My own proofs were written first, in `review-8-B-independent-solutions.md`, before I opened the repository.

**Result: no error found, in the mathematics or in the Lean statements.** Every statement is true as written, and every paper proof is complete. I have 7 findings: 3 gaps, all in Lean coverage or its description, and 4 imprecisions of wording. None affects the truth of a numbered statement.

## Verdicts

| Item | Paper proof | Lean | Findings |
|---|---|---|---|
| LEM-011 | correct | faithful | – |
| THM-029 | correct | faithful; the second coordinate and the inverse have no lemma | 1 |
| THM-030 | correct | faithful; one docstring claims more than the code | 5 |
| THM-031 | correct | faithful | – |
| THM-032 (a), (b), (c) | correct | faithful | – |
| THM-033 (Lemmas A, B, C, steps 1–4) | correct | main theorem faithful; Lemma C only partly a declaration | 3 |
| THM-034 | correct | faithful | – |
| THM-035 | correct | faithful | 6 (closing remark only) |
| THM-036 | correct | faithful, up to a harmless convention | 7 |
| `main.tex` §1–4 | correct (cited results excepted) | – | 4 |
| `main.tex` §6 table | – | every listed declaration exists and says what is claimed; the table is incomplete | 2 |

## Findings

Lean paths are relative to `formalization/lean/KTheoryLab/`.

**1. [gap, Lean] The THM-029 isomorphism is not characterized by its lemmas.**
- *Where:* `DualNumbers.lean`, `K1.dualEquiv`; `results.json`, THM-029.
- *Claim:* the note states the map $x\mapsto(x|_{\varepsilon=0},\operatorname{dlog}\det x)$ and the inverse $(y,s)\mapsto\iota_*(y)[1+s\varepsilon]$.
- *Why:* the definition does this. The only lemmas about it are `K1.dualEquiv_fst` and `K1.dualEquiv_ofUnits`, and they do not determine the map. For any homomorphism $\lambda:K_1(S)\to S$, the map $x\mapsto(x_0,\operatorname{dlog}\det x+\lambda(x_0))$ satisfies both. There is also no lemma saying that `dlog` is $b/a$; its body is `snd u.val * fst u.inv`.
- *Fix:* add three lemmas. I compiled all three; the first two are `rfl`.
  - `K1.dualEquiv_snd : (K1.dualEquiv S x).2 = dlog (K1.det S[ε] x)`
  - `K1.dualEquiv_symm_apply : (K1.dualEquiv S).symm p = K1.dualInl S p.1 * K1.ofUnits S[ε] (dualUnit p.2)`
  - `dlog_mul_fst : (dlog v).toAdd * fst v.val = snd v.val`

**2. [gap] The paper's table omits declarations for part of what it lists.**
- *Where:* `main.tex` §6, rows "Corollary (a)" and "Example [nil]".
- *Why:* Corollary (a) asserts "$K_1(R)$ is f.g. iff $(N,+)$ is", but the row lists only the two $SK_1=1$ theorems. The example asserts that $K_1(S[\varepsilon])$ is **not** f.g. for $\mathbb F_p[x]$ and $\mathbb Z[\frac12]$, but the row lists only `K1.dual_fg_iff` and `K1.fg_dual_int`. The missing facts are already in Lean.
- *Fix:* add `K1.fg_iff_of_reduced_euclidean` to the first row, and `bass_torsion`, `bass_denominators` to the second. In the row for Lemma [rad], also add `K1.kerEquiv_apply`: it says that the isomorphism is $u\mapsto[u]$.

**3. [gap, Lean] `exists_specialization` is weaker than Lemma C.**
- *Where:* `Units.lean`; listed in `results.json` for THM-033. The file header says that the units algebraic over `A` "embed in the units of a domain algebraic over `A` (`exists_specialization`)".
- *Why:* the declaration gives only $C$ and an $A$-algebra map $B\to C$. The clause "if $b$ is algebraic over $A$ and $\varphi(b)=1$ then $b=1$" is not in its conclusion. That clause is proved, correctly, inside `UnitsFG.polynomial` (step `h4`), so THM-033 is unaffected.
- *Fix:* extract that step as a lemma, for example `eq_one_of_isAlgebraic_of_map_eq_one` for any `φ : B →ₐ[A] C` with `FaithfulSMul A C` and `B` a domain, or correct the header.

**4. [imprecision] A wrong reading of "the rank is $1$" in the paper.**
- *Where:* `main.tex`, Example [nil]: "It is not f.g. for $S=\mathbb F_p[x]$, …, or for $S=\mathbb Z[\frac12]$, where the rank is $1$ but the denominators are unbounded."
- *Why:* "It" is $K_1(S[\varepsilon])$. But $K_1(\mathbb Z[\frac12][\varepsilon])\cong\{\pm1\}\times2^{\mathbb Z}\times\mathbb Z[\frac12]$ has rank $2$. Rank $1$ is the rank of the factor $(S,+)$, as the THM-030 table says correctly ("this factor has rank 1").
- *Fix:* "… where the factor $(S,+)$ has rank $1$ but unbounded denominators."

**5. [imprecision, docstring] `bass_denominators` claims more than it states.**
- *Where:* `FiniteGeneration.lean`: "contains a copy of the additive group `ℤ[1/2]`, whose elements are all divisible by every power of `2`". The file header adds "rank one, torsion-free, unbounded denominators".
- *Why:* the conclusion has four parts: finite type, not reduced, $K_1$ not f.g., and an injective homomorphism from `ZHalf`. Divisibility, rank and torsion-freeness are not in it. 2-divisibility appears only inside the proof of `zHalf_not_fg`. The facts are true.
- *Fix:* mark them as remarks not stated in Lean, or add the clause `∀ d : ZHalf, ∃ e, 2 • e = d`.

**6. [imprecision] A remark drops the nilradical condition.**
- *Where:* `THM-035-036-SK1.md`, last paragraph: "In degree 1 and for commutative rings finitely generated over $\mathbb Z$, the question is now exactly: is $SK_1$ of the *reduced* ring finitely generated?"
- *Why:* read literally this is false. For $R=\mathbb Z[\frac12][\varepsilon]$, $SK_1(R_{\rm red})=1$ and $K_1(R)$ is not f.g. The theorem and the paper's abstract state both conditions correctly.
- *Fix:* "Apart from the condition on $(N,+)$, the question is now exactly: …"

**7. [imprecision] The Euclidean convention is not stated.**
- *Where:* `THM-035-036-SK1.md` and `main.tex` §4 ("Euclidean domain"); Lean `SK1.eq_bot_of_euclideanDomain`.
- *Why:* Mathlib's `EuclideanDomain` has an extra axiom, `mul_left_not_lt` (roughly $\phi(ab)\ge\phi(a)$ for $b\ne0$), which many texts omit. It also allows any well-founded relation instead of a function to $\mathbb N$. Neither proof uses the extra axiom, and the difference is harmless: $\phi'(a)=\min_{c\ne0}\phi(ac)$ restores it and keeps division with remainder.
- *Fix:* one sentence: "only division with a smaller remainder is used; Lean uses Mathlib's `EuclideanDomain`, whose additional monotonicity axiom is no restriction."

## Points tested that hold

- **THM-031.** In step 3 only the class of $y$ is trivial, and the lift of commutators is right. $D$ is invertible because $D\equiv1$ modulo $I$. The case $n=0$ is handled. If $1\in I$ then $R=0$.
- **THM-032.** The filtration starts at $i\ge1$, as needed. The remark on $\mathbb F_2[x]/(x^3)$ is right: $(1+x)^2=1+x^2\ne1$, so $1+I$ is cyclic of order 4.
- **THM-033, inseparability.** Passing to $u^q$ in Lemma A is correct, because $C$ is taken in the separable closure, where the integral closure is a Dedekind domain. My proof is different: it uses all valuations at infinity and minimal polynomials, with no Lemma C. It reaches the same theorem.
- **THM-033, step 2.** The kernel of $(f_1,f_2)$ need not lie in $A$. Lemma C deals with this, and $\varphi$ is injective on that group because the group contains quotients of its elements.
- **THM-033, circularity.** None. $U(A)\Rightarrow U(A[X])$ applies $U(A)$ to $C$, which is algebraic over $A$.
- **THM-033, zero ring.** There are no minimal primes and the product is empty. I compiled `units_fg_of_isReduced` for a trivial ring.
- **THM-034.** The sequence is written without surjectivity on the right, and surjectivity is not needed.
- **THM-036.** The proof needs neither a Euclidean function on $M^{-1}S$ nor $0\notin M$. In Lean, `M` is arbitrary; I compiled the zero-ring case. $M=\{1\}$ gives the case where $R_{\rm red}$ itself is Euclidean. "A PID is not enough" is a true known fact, and the note says it is not proved there.
- **Lean definitions.** `K1` is the abelianization of the direct limit of $GL_n(R)$ under $A\mapsto\mathrm{diag}(A,1)$; `stabMat_castLE`, `stabMat_of_row` and `stabMat_of_col` characterize the stabilization. `SK1` is `(K1.det R).ker`. `principalUnits I` is $\{u\in R^\times: u-1\in I\}$, which is $1+I$ for $I$ in the radical (`isUnit_of_sub_one_mem`). `UnitsFG` is property $U$.
- **Lean hypotheses.** I found no vacuous hypothesis, and every iff has the claimed direction and content. `HasUniqueDiv` is injectivity of $n\cdot$ for $n\ne0$, that is, torsion-freeness.
- **Existence and axioms.** Every declaration listed in `results.json` for THM-029 to THM-036, in the four notes and in the paper's table exists. I ran `#print axioms` on the main theorems, including every one in the paper's table: only `propext`, `Classical.choice`, `Quot.sound` occur. The library contains no `sorry`, `admit`, `axiom` or `native_decide`.

## Observations, no change required

- **Universes.** `K1.map`, `ColumnReducible.of_isLocalization`, `SK1.eq_bot_of_isLocalization`, `K1.fg_iff_of_reduced_euclidean` and `fg_prod_divisible_iff` need their rings or groups in one universe. The restriction is silent but mathematically harmless.
- **LEM-011.** Torsion-freeness is not needed for "f.g. iff $D=0$", since a f.g. divisible abelian group is $0$. "Same quotient modulo $m$" is stated in Lean as $(f,d)\in m(F\times D)\iff f\in mF$ (`divisible_mem_range`), an equivalent form, not as an isomorphism of quotients.
- **Dual numbers.** The notes define $S[\varepsilon]=S[x]/(x^2)$; Lean uses Mathlib's `DualNumber`, pairs $a+b\varepsilon$. The identification is standard and is not stated in Lean.

## Not checked

- The literature: Weibel's numbering and content, Bass–Milnor–Serre, the curve variant, Roquette, Evertse–Győry. So Corollary (b), (c) was read as a citation only. Claims about Tau Ceti, the search logs and novelty were not checked either.
- §5 of the paper was outside the task. I read it once and saw no problem, but did not verify the cited theorems it uses.
- The GAP computation in `computations/review_k1`: I did not run it. I agree only that the prediction $K_1(R)\cong R^\times$ is right for finite commutative rings.
- Lean tactic proofs were not audited line by line; I rely on the compiled `.olean` files. The reviewed Lean sources are identical to those in the built tree (`diff`), but I did not run `lake build` and did not confirm that the `.olean` files are up to date with them.
- `README.md`, `RESEARCH_STATE.md` and the other modules were not reviewed.
