# Structure of $K_0$: THM-005 – THM-010 (milestone M2)

Conventions: `00-conventions.md`. All results are **known results**. Status per result in the table. Independent reviews (separate agents that wrote their own solutions first): `reports/review-2-A.md` (THM-005–009), `reports/review-2-B.md` (THM-010, LEM-002/005–010, EX-001).

| Id | Statement | Proof | Review | Source (pinpoint checked 2026-12-21) |
|---|---|---|---|---|
| THM-005 | $K_0$ is a functor $\mathbf{Ring}\to\mathbf{Ab}$ | complete | independent (review A, minor corrections applied) | Weibel II §2 (REF-001) |
| THM-006 | $K_0(R_1\times R_2)\cong K_0(R_1)\oplus K_0(R_2)$ | complete | independent (review A, minor corrections applied) | Weibel II §2 p. 6, paragraph on products at the end of the discussion in Ex. 2.1.3 (Karoubi, flasque rings), before Ex. 2.1.4 (corrected 2026-12-22; Ex. 2.1.3 itself is about flasque rings) |
| THM-007 | $K_0(M_n(R))\cong K_0(R)$, $[M_n(R)]\leftrightarrow n[R]$ | complete | independent (review A, minor corrections applied) | Weibel II Cor. 2.7.1, Ex. 2.7.2 |
| THM-008 | $K_0(R)\cong\mathbb Z$ for $R$ local | complete (circular step in the preliminary found by an external reading and fixed 2026-12-22) | independent review A (did not catch the circularity of the fix); targeted re-check 2026-12-22 accepted with minor corrections, applied (`reports/review-3-THM-008.md`) | Weibel II §2, unnumbered paragraph ("for every local ring R by (I.2.2)") |
| THM-009 | $K_0(R)\cong\mathbb Z$ for $R$ a PID | complete | independent (review A, minor corrections applied) | Weibel II §2, same unnumbered paragraph ("and also for every PID") |
| THM-010 | $K_0(R)\cong\mathbb Z\oplus\mathrm{Cl}(R)$ for $R$ Dedekind | complete, self-contained (`THM-010-dedekind.md`) | independent (review B, minor corrections applied) | Weibel II Cor. 2.6.3 ($K_0\cong H_0\oplus\mathrm{Pic}$ for 1-dim. noetherian) |
| EX-001 | $K_0(\mathbb Z[\sqrt{-5}])$ has an element of order $2$ | complete (deduction) | independent (review B, two gaps fixed) | — |
| LEM-002 | $I\oplus J\cong R\oplus IJ$ (Dedekind, nonzero ideals) | complete | independent (review B) | — |
| LEM-005 | f.g. torsion-free over Dedekind $\Rightarrow$ direct sum of ideals | complete | independent (review B) | — |

---

## THM-005 — Functoriality

**Statement.** A ring homomorphism $\varphi:R\to S$ induces $\varphi_*:K_0(R)\to K_0(S)$, $[P]\mapsto[S\otimes_RP]$, with $(\mathrm{id}_R)_*=\mathrm{id}$ and $(\psi\circ\varphi)_*=\psi_*\circ\varphi_*$.

**Proof.** $S\otimes_R-$ preserves finite direct sums and $S\otimes_RR^n\cong S^n$; hence it maps direct summands of $R^n$ to direct summands of $S^n$, and isomorphic modules to isomorphic modules. So it induces a monoid map $V(R)\to V(S)$, and $\varphi_*$ exists by the universal property. For $\psi:S\to T$, $T\otimes_S(S\otimes_RP)\cong T\otimes_RP$ naturally (associativity of $\otimes$ and $T\otimes_SS\cong T$), so the two maps agree on generators $[P]$, hence everywhere. $R\otimes_RP\cong P$ gives the identity. ∎

*Precision (review A, F1).* The isomorphism $T\otimes_S(S\otimes_RP)\cong T\otimes_RP$ is $t\otimes s\otimes p\mapsto t\psi(s)\otimes p$, an isomorphism of left $T$-modules, where $R$ acts on $T$ on the right through $\psi\circ\varphi$; it is natural in $P$.

*Delicate point.* $S$ is regarded as an $(S,R)$-bimodule via $\varphi$; with left modules, $S\otimes_RP$ uses the right $R$-action on $S$.

**Formalization (2026-12-22).** `formalization/lean/KTheoryLab/BaseChange.lean`: for a commutative ring $R$ and an $R$-algebra $A$, `K0.baseChange : K_0(R) →+ K_0(A)`, $[P]\mapsto[A\otimes_RP]$, with $[R]\mapsto[A]$. `Functor.lean` treats a homomorphism $\varphi:R\to S$ of arbitrary rings: $S\otimes_RP$ is built as a quotient of $S\otimes_{\mathbb Z}P$ and used through its universal property. `K0.map` is the induced map, with `K0.map_id`, `K0.map_comp` (functoriality) and `K0.map_algebraMap` (agreement with `K0.baseChange`).

## THM-006 — Finite products

**Statement.** For rings $R_1,R_2$, the projections induce an isomorphism $K_0(R_1\times R_2)\to K_0(R_1)\oplus K_0(R_2)$.

**Proof.** Let $e_1=(1,0)$, $e_2=(0,1)$: central orthogonal idempotents with $e_1+e_2=1$. Every module splits as $M=e_1M\oplus e_2M$ with $e_iM$ an $R_i$-module, functorially in $M$; this is an equivalence $(R_1\times R_2)\text{-Mod}\simeq R_1\text{-Mod}\times R_2\text{-Mod}$. Since $R_1\times R_2=R_1\oplus R_2$ under it, $M$ is a summand of $(R_1\times R_2)^n$ iff each $e_iM$ is a summand of $R_i^n$. So $V(R_1\times R_2)\cong V(R_1)\times V(R_2)$, and group completion commutes with finite products: $G(M_1\times M_2)\cong G(M_1)\times G(M_2)$ by the universal property. The map $V(R_1\times R_2)\to V(R_i)$, $M\mapsto e_iM\cong R_i\otimes_{R_1\times R_2}M$, is the one induced by the projection (THM-005). ∎

*Details (review A, F3–F4).* $e_iM\cong R_i\otimes_{R_1\times R_2}M$: e.g. $R_1\cong(R_1\times R_2)/(R_1\times R_2)e_2$, so $R_1\otimes M\cong M/e_2M\cong e_1M$. If $e_1M\oplus Q_1\cong R_1^{n_1}$ and $e_2M\oplus Q_2\cong R_2^{n_2}$, pad to $N=\max(n_1,n_2)$: $M\oplus(Q_1\oplus R_1^{N-n_1})\oplus(Q_2\oplus R_2^{N-n_2})\cong(R_1\times R_2)^N$.

THM-003 is the special case of fields.

**Formalization (2026-12-22).** `formalization/lean/KTheoryLab/Product.lean`, `K0.prodEquiv`: the isomorphism for arbitrary rings $R_1,R_2$ via $P\mapsto(e_1P,e_2P)$ with the central idempotents, and the three values $[R_1\times R_2]\mapsto([R_1],[R_2])$, $[R_1\times0]\mapsto([R_1],0)$, $[0\times R_2]\mapsto(0,[R_2])$. `Functor.lean`, `K0.prodEquiv_eq_map`: this isomorphism is the pair of maps induced by the two projections, i.e. $e_iP\cong R_i\otimes_{R_1\times R_2}P$.

## THM-007 — Matrix rings (Morita invariance, special case)

**Statement.** Let $R$ be any ring, $n\ge1$, $S=M_n(R)$. The functors
$$\Phi:R\text{-Mod}\to S\text{-Mod},\ P\mapsto P^n\ (\text{columns}),\qquad \Psi:S\text{-Mod}\to R\text{-Mod},\ M\mapsto E_{11}M$$
are mutually inverse equivalences. They induce $K_0(R)\cong K_0(S)$ with $[R]\mapsto[R^n]$ (the column module) and $[S]=[\Phi(R^n)]\leftrightarrow n[R]$.

**Proof.**
* $E_{11}M$ is an $R$-module via $r\cdot x:=(rE_{11})x$; this uses $E_{11}SE_{11}=RE_{11}\cong R$. (Review A, F8:) it is closed under the action since $rE_{11}=E_{11}(rE_{11})$; the axioms follow from $(rE_{11})(sE_{11})=(rs)E_{11}$ and $E_{11}x=x$ for $x\in E_{11}M$; an $S$-linear $f:M\to M'$ restricts to $E_{11}M\to E_{11}M'$ because $f(E_{11}m)=E_{11}f(m)$. Notation: $R^n_{\mathrm{col}}$ denotes $R^n$ as the column $S$-module, to distinguish it from the free left $R$-module $R^n$.
* $\Psi\Phi(P)=E_{11}P^n=\{(p,0,\ldots,0)\}\cong P$, naturally.
* $\Phi\Psi(M)\cong M$: define $\alpha:M\to(E_{11}M)^n$, $m\mapsto(E_{11}m,E_{12}m,\ldots,E_{1n}m)$, and $\beta(x_1,\ldots,x_n)=\sum_iE_{i1}x_i$. Then $\beta\alpha(m)=\sum_iE_{ii}m=m$ and $(\alpha\beta(x))_j=\sum_iE_{1j}E_{i1}x_i=E_{11}x_j=x_j$. $S$-linearity: for $A=(a_{kl})$, $(\alpha(Am))_j=E_{1j}Am=\sum_lE_{1j}AE_{l1}\,E_{1l}m=\sum_l(a_{jl}E_{11})E_{1l}m$, which is the $j$-th entry of $A$ acting on the column $\alpha(m)$. Naturality is clear.
* An equivalence of module categories preserves direct sums, projectivity (a categorical property) and finite generation (for module categories: $M$ f.g. iff $\mathrm{Hom}(M,-)$ commutes with directed unions of submodules, or directly: $\Phi(R^k)=(R^n)^k$ and $\Psi(S^k)=(E_{11}S)^k\cong(R^n)^k$, so summands of free modules go to summands of free modules). So $\Phi,\Psi$ restrict to inverse bijections $V(R)\leftrightarrow V(S)$ preserving $\oplus$, and $K_0(R)\cong K_0(S)$.
* $\Phi(R^n)=(R^n)^n\cong S$ as left $S$-modules (columns of a matrix), so $[S]\leftrightarrow[R^n]=n[R]$. ∎

*Why the column module is projective (precision 2026-12-22).* $\Phi(R)=R^n_{\mathrm{col}}\cong SE_{11}$, a direct summand of $S=\bigoplus_jSE_{jj}$; so a free $R$-module of rank one goes to a f.g. projective $S$-module that is **not free** for $n\ge2$ (e.g. over $M_2(F)$, $\dim_F$ of a free module is a multiple of $4$, while $\dim_FF^2_{\mathrm{col}}=2$).

**Warning (as in THM-004).** The ring map $s:R\to M_n(R)$, $r\mapsto r\cdot I_n$, induces $s_*[R]=[S]=n[R^n]$; composed with the Morita isomorphism it is **multiplication by $n$** on all of $K_0(R)$, not the identity. On an arbitrary $[P]$ (needed since $K_0(R)$ need not be generated by $[R]$): $S=\bigoplus_jSE_{jj}$ as $(S,R)$-bimodules (right $R$-action through $s$), each $SE_{jj}\cong R^n$ as bimodules, so $S\otimes_RP\cong(R^n\otimes_RP)^n\cong\Phi(P)^n$ naturally, hence $\Psi_*s_*[P]=n[P]$.  For $R=F$ this recovers THM-004 and Weibel II Ex. 2.1.2 ("the subgroup … generated by the free modules has index $n$").

**Formalization (2026-12-22).** `formalization/lean/KTheoryLab/Matrix.lean`, `K0.matrixEquiv` ($n\ge1$, any ring): Mathlib's `ModuleCat.matrixEquivalence` restricted to f.g. projectives; $[M_n(R)]\mapsto[R^n]$ and $[R^n_{\mathrm{col}}]\mapsto[R]$. With THM-001, `K0.matrixEquivInt_regular` and `_column` give $n$ and $1$ for a division ring. For a commutative ring $R$, `BaseChange.lean` proves $\mu(s_*x)=nx$ for **every** $x\in K_0(R)$ (`K0.matrixEquiv_baseChange`), through $M_n(R)\otimes_RP\cong(P^n)^n$ as $M_n(R)$-modules and extensionality on generators, so a component swap such as $(a,b)\mapsto(2b,2a)$ on $K_0(F\times F)$ is excluded by the theorem itself.

## THM-008 — Local rings

**Statement.** If $R$ is local (unique maximal left ideal $\mathfrak m$), every f.g. projective $R$-module is free of a unique rank, and $K_0(R)\cong\mathbb Z$, $[R]\mapsto1$.

**Preliminary (noncommutative case; corrected 2026-12-22).** *Correction history:* the version reviewed as "accepted with minor corrections" (review A, F11) and the first fix inserted afterwards were **circular**: they deduced $y\notin\mathfrak m$ from $yx=1$, which multiplies $y$ on the right by $x$, i.e. uses that $\mathfrak m$ is closed under right multiplication, the very property being proved. The statement was not affected. Corrected argument (two-sidedness first, then units):

1. *$\mathfrak m$ is two-sided.* Fix $r\in R$ and consider the left-module map $f_r:R\to R/\mathfrak m$, $a\mapsto ar+\mathfrak m$ (here $R/\mathfrak m$ is only a simple **left module**). The image $f_r(R)$ is a submodule of the simple module $R/\mathfrak m$, so either $f_r=0$ (kernel $R$) or $f_r$ is onto, in which case $R/\ker f_r\cong R/\mathfrak m$ is simple, $\ker f_r$ is a maximal left ideal, hence $=\mathfrak m$ by uniqueness. In both cases $\mathfrak m\subseteq\ker f_r$, i.e. $\mathfrak mr\subseteq\mathfrak m$.
2. *Units.* If $x\notin\mathfrak m$, then $Rx=R$ (every proper left ideal lies in a maximal one, i.e. in $\mathfrak m$), so $yx=1$ for some $y$. Now, by step 1, $y\in\mathfrak m$ would give $1=yx\in\mathfrak m$; so $y\notin\mathfrak m$ and likewise $zy=1$ for some $z$, whence $z=z(yx)=(zy)x=x$ and $xy=1$. So $R\setminus\mathfrak m=R^\times$. Conversely, a unit $u\in\mathfrak m$ would give $1=u^{-1}u\in\mathfrak m$. In particular $1-a$ is a unit for every $a\in\mathfrak m$.
3. Consequently $k:=R/\mathfrak m$ is a division **ring** (first use of $R/\mathfrak m$ as a ring is here, after step 1): $k\neq0$ since $1\notin\mathfrak m$, and $x+\mathfrak m\neq0$ has inverse $x^{-1}+\mathfrak m$. Also $\mathfrak m=J(R)$ (the intersection of the maximal left ideals), so Nakayama's lemma holds for $\mathfrak m$: if $N\subseteq P$, $P$ f.g. and $N+\mathfrak mP=P$, then $N=P$ (standard proof via "$1-a$ invertible for $a\in\mathfrak m$", valid for noncommutative rings).

**Proof.** Let $P\in\mathbf P(R)$ and $n=\dim_k P/\mathfrak mP$ (finite, well defined by THM-001 (F2) over the division ring $k$; $P/\mathfrak mP$ is a left $k$-module because $\mathfrak m$ kills it). Lift a $k$-basis of $P/\mathfrak mP$ to $x_1,\ldots,x_n\in P$. By Nakayama ($P$ f.g., $\mathfrak m=J(R)$) the $x_i$ generate $P$, giving a surjection $\pi:R^n\to P$. It splits since $P$ is projective: $R^n\cong P\oplus K$, and $K$ is f.g. (a quotient of $R^n$). Reducing mod $\mathfrak m$ (i.e. applying $k\otimes_R-$, where $k$ is a $(k,R)$-bimodule, the right $R$-action being well defined by step 1, and $k\otimes_RM\cong M/\mathfrak mM$ as left $k$-modules; this functor preserves finite $\oplus$): $k^n\cong P/\mathfrak mP\oplus K/\mathfrak mK=k^n\oplus K/\mathfrak mK$, so $K/\mathfrak mK=0$ by dimension count over $k$, and $K=0$ by Nakayama. Hence $P\cong R^n$. Uniqueness of $n$: $R^n\cong R^s\Rightarrow k^n\cong k^s\Rightarrow n=s$ (THM-001 (F2)). Now apply the general form of THM-001 (§4 there: IBN + all f.g. projectives free). ∎ *(Precisions from the targeted re-check, `reports/review-3-THM-008.md`, applied.)*

Kaplansky (REF-004) removes "finitely generated": every projective module over a local ring is free. Not needed here.

**Formalization (2026-12-22).** `formalization/lean/KTheoryLab/LocalNC.lean`, `K0.equivIntLocalNC`, for every local ring, commutative or not. The Lean proof is different from the one above: an exchange lemma (if $R\oplus N\cong A\oplus B$, one of the two summands contains a copy of $R$ as a direct summand) and cancellation of $R$ give that a summand of $R^n$ is free of well-defined rank, by induction on $n$. `Local.lean` has the commutative case through Mathlib.

## THM-009 — Principal ideal domains

**Statement.** If $R$ is a PID, $K_0(R)\cong\mathbb Z$ via rank.

**Proof.** Identical to THM-002 with $\mathbb Z,\mathbb Q$ replaced by $R$ and its fraction field $Q(R)$: a submodule of $R^n$ is free of rank $\le n$ (induction, the image of a coordinate projection is a principal ideal, hence $0$ or $\cong R$, and the sequence splits); rank is $\dim_{Q(R)}Q(R)\otimes_RP$. ∎

*Precision (review A, F12).* A PID is an integral domain with $1\neq0$; rank gives a monoid isomorphism $V(R)\to\mathbb N$ (every $P$ is free of finite rank, rank is an isomorphism invariant and additive), and the universal property then gives $K_0(R)\cong\mathbb Z$.

## THM-010 — Dedekind domains

**Statement.** For a Dedekind domain $R$, $K_0(R)\cong\mathbb Z\oplus\mathrm{Cl}(R)$, $[P]\mapsto(\mathrm{rk}\,P,\mathrm{st}(P))$.

The proof, with LEM-002, LEM-005 and the new LEM-006–LEM-010, is in **`THM-010-dedekind.md`**. It is self-contained from the definition "domain in which every nonzero ideal is invertible": it proves factorization, the moving lemma and the Steinitz decomposition, and replaces exterior powers by an elementary determinant ideal $\delta(P)\subseteq K$. (Earlier versions cited Steinitz and facts on $\bigwedge^r$; superseded.)

## EX-001 — Torsion in $K_0$: $R=\mathbb Z[\sqrt{-5}]$

Let $I=(2,1+\sqrt{-5})$. Everything below is verified by hand (deduction, complete):

* $I$ is not principal: if $I=(\alpha)$, then $N(\alpha)$ divides $N(2)=4$ and $N(1+\sqrt{-5})=6$, so $N(\alpha)\in\{1,2\}$. $N(a+b\sqrt{-5})=a^2+5b^2=2$ has no integer solution, and $N(\alpha)=1$ means $I=R$; but $I\neq R$: the map $\varepsilon:R\to\mathbb Z/2$, $a+b\sqrt{-5}\mapsto a+b\bmod2$, is a ring homomorphism (as $ac-5bd+ad+bc\equiv(a+b)(c+d)\pmod2$) killing $2$ and $1+\sqrt{-5}$, so $I\subseteq\ker\varepsilon\neq R$ (review B, F14).
* $I$ is projective: $I^2=(2)$ (next item) gives $I\cdot\tfrac12I=R$, so $I^{-1}=\tfrac12I$ and $I$ is invertible, hence f.g. projective (LEM-006 in `THM-010-dedekind.md`, valid for any invertible ideal of a domain).
* $I^2=(2)$: $I^2=(4,\ 2+2\sqrt{-5},\ (1+\sqrt{-5})^2)=(4,\,2+2\sqrt{-5},\,-4+2\sqrt{-5})=2\,(2,\,1+\sqrt{-5},\,-2+\sqrt{-5})$, and the last ideal contains $(1+\sqrt{-5})-(-2+\sqrt{-5})=3$ and $2$, hence $1$.
* (Review B, F15: proof that avoids the Dedekind hypothesis.) Put $\alpha=\tfrac{1-\sqrt{-5}}2$; then $J:=\alpha I=(1-\sqrt{-5},\,3)\subseteq R$ is isomorphic to $I$, and $I+J\ni3-2=1$. By the comaximal case of LEM-002 (valid in any commutative ring), $I\oplus I\cong I\oplus J\cong R\oplus IJ=R\oplus\alpha I^2=R\oplus(1-\sqrt{-5})R\cong R^2$. So $x:=[I]-[R]$ satisfies $2x=0$. If $x=0$ then $I\oplus R^m\cong R^{m+1}$ for some $m$, and the determinant ideal of LEM-010(1)–(2) (whose proof uses only that $R$ is a domain) gives $I=\lambda R$, contradicting non-principality. Hence $x$ has order exactly $2$, without using THM-010 or that $\mathbb Z[\sqrt{-5}]$ is Dedekind.

Hence (LEM-002, `THM-010-dedekind.md`) $K_0(\mathbb Z[\sqrt{-5}])\supseteq\mathbb Z\oplus\mathbb Z/2$ (equality iff $\mathrm{Cl}\cong\mathbb Z/2$, a classical computation, not reproved here). First example in this repository of a ring whose $K_0$ is **not** detected by rank.

*Three different claims, kept apart:* (i) $2x=0$ (comaximal LEM-002, any commutative ring); (ii) $x\neq0$ (determinant ideal, any domain); (iii) the full group $K_0(\mathbb Z[\sqrt{-5}])\cong\mathbb Z\oplus\mathbb Z/2$, which needs THM-010 **and** $\mathrm{Cl}(\mathbb Z[\sqrt{-5}])\cong\mathbb Z/2$ (classical, not reproved here). Only (i) and (ii) are proved in this repository. Evidence for the cited part: PARI/GP computes and certifies $\mathrm{Cl}\cong\mathbb Z/2$, generated by $[I]$ (EXP-005). The full group, with its ring structure, is formalized in the external library Tau Ceti (`reports/external-checks-2026-12-22.md`).

**Formalization (2026-12-22).** `formalization/lean/KTheoryLab/InvertibleIdeal.lean`, `sqrtNegFive_torsion`: $[I]-[R]$ with $I=(2,1+\sqrt{-5})$ has order exactly $2$. The Lean proof uses $J=(3,1-\sqrt{-5})\cong I$, coprime to $I$, with $IJ=(1-\sqrt{-5})$, so $I\oplus J\cong R\oplus R$ without using that $R$ is Dedekind.
