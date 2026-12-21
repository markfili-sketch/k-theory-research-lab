# Structure of $K_0$: THM-005 – THM-010 (milestone M2)

Conventions: `00-conventions.md`. All results are **known results**. Status per result in the table; "self-review" means reviewed by the agent that wrote the proof.

| Id | Statement | Proof | Review | Source (pinpoint checked 2026-12-21) |
|---|---|---|---|---|
| THM-005 | $K_0$ is a functor $\mathbf{Ring}\to\mathbf{Ab}$ | complete | self-review | Weibel II §2 (REF-001) |
| THM-006 | $K_0(R_1\times R_2)\cong K_0(R_1)\oplus K_0(R_2)$ | complete | self-review | Weibel II Ex. 2.1.3 |
| THM-007 | $K_0(M_n(R))\cong K_0(R)$, $[M_n(R)]\leftrightarrow n[R]$ | complete | self-review | Weibel II Cor. 2.7.1, Ex. 2.7.2 |
| THM-008 | $K_0(R)\cong\mathbb Z$ for $R$ local | complete | self-review | Weibel II §2, unnumbered paragraph ("for every local ring R by (I.2.2)") |
| THM-009 | $K_0(R)\cong\mathbb Z$ for $R$ a PID | complete | self-review | Weibel II §2, same unnumbered paragraph ("and also for every PID") |
| THM-010 | $K_0(R)\cong\mathbb Z\oplus\mathrm{Cl}(R)$ for $R$ Dedekind | complete modulo standard facts on $\bigwedge$ and invertible ideals (LEM-002, LEM-005 proved below) | self-review | Weibel II Cor. 2.6.3 ($K_0\cong H_0\oplus\mathrm{Pic}$ for 1-dim. noetherian) |
| EX-001 | $K_0(\mathbb Z[\sqrt{-5}])$ has an element of order $2$ | complete (deduction) | self-review | — |
| LEM-002 | $I\oplus J\cong R\oplus IJ$ (Dedekind, nonzero ideals) | complete | self-review | — |
| LEM-005 | f.g. torsion-free over Dedekind $\Rightarrow$ direct sum of ideals | complete | self-review | — |

---

## THM-005 — Functoriality

**Statement.** A ring homomorphism $\varphi:R\to S$ induces $\varphi_*:K_0(R)\to K_0(S)$, $[P]\mapsto[S\otimes_RP]$, with $(\mathrm{id}_R)_*=\mathrm{id}$ and $(\psi\circ\varphi)_*=\psi_*\circ\varphi_*$.

**Proof.** $S\otimes_R-$ preserves finite direct sums and $S\otimes_RR^n\cong S^n$; hence it maps direct summands of $R^n$ to direct summands of $S^n$, and isomorphic modules to isomorphic modules. So it induces a monoid map $V(R)\to V(S)$, and $\varphi_*$ exists by the universal property. For $\psi:S\to T$, $T\otimes_S(S\otimes_RP)\cong T\otimes_RP$ naturally (associativity of $\otimes$ and $T\otimes_SS\cong T$), so the two maps agree on generators $[P]$, hence everywhere. $R\otimes_RP\cong P$ gives the identity. ∎

*Delicate point.* $S$ is regarded as an $(S,R)$-bimodule via $\varphi$; with left modules, $S\otimes_RP$ uses the right $R$-action on $S$.

## THM-006 — Finite products

**Statement.** For rings $R_1,R_2$, the projections induce an isomorphism $K_0(R_1\times R_2)\to K_0(R_1)\oplus K_0(R_2)$.

**Proof.** Let $e_1=(1,0)$, $e_2=(0,1)$: central orthogonal idempotents with $e_1+e_2=1$. Every module splits as $M=e_1M\oplus e_2M$ with $e_iM$ an $R_i$-module, functorially in $M$; this is an equivalence $(R_1\times R_2)\text{-Mod}\simeq R_1\text{-Mod}\times R_2\text{-Mod}$. Since $R_1\times R_2=R_1\oplus R_2$ under it, $M$ is a summand of $(R_1\times R_2)^n$ iff each $e_iM$ is a summand of $R_i^n$. So $V(R_1\times R_2)\cong V(R_1)\times V(R_2)$, and group completion commutes with finite products: $G(M_1\times M_2)\cong G(M_1)\times G(M_2)$ by the universal property. The map $V(R_1\times R_2)\to V(R_i)$, $M\mapsto e_iM\cong R_i\otimes_{R_1\times R_2}M$, is the one induced by the projection (THM-005). ∎

THM-003 is the special case of fields.

## THM-007 — Matrix rings (Morita invariance, special case)

**Statement.** Let $R$ be any ring, $n\ge1$, $S=M_n(R)$. The functors
$$\Phi:R\text{-Mod}\to S\text{-Mod},\ P\mapsto P^n\ (\text{columns}),\qquad \Psi:S\text{-Mod}\to R\text{-Mod},\ M\mapsto E_{11}M$$
are mutually inverse equivalences. They induce $K_0(R)\cong K_0(S)$ with $[R]\mapsto[R^n]$ (the column module) and $[S]=[\Phi(R^n)]\leftrightarrow n[R]$.

**Proof.**
* $E_{11}M$ is an $R$-module via $r\cdot x:=(rE_{11})x$; this uses $E_{11}SE_{11}=RE_{11}\cong R$.
* $\Psi\Phi(P)=E_{11}P^n=\{(p,0,\ldots,0)\}\cong P$, naturally.
* $\Phi\Psi(M)\cong M$: define $\alpha:M\to(E_{11}M)^n$, $m\mapsto(E_{11}m,E_{12}m,\ldots,E_{1n}m)$, and $\beta(x_1,\ldots,x_n)=\sum_iE_{i1}x_i$. Then $\beta\alpha(m)=\sum_iE_{ii}m=m$ and $(\alpha\beta(x))_j=\sum_iE_{1j}E_{i1}x_i=E_{11}x_j=x_j$. $S$-linearity: for $A=(a_{kl})$, $(\alpha(Am))_j=E_{1j}Am=\sum_lE_{1j}AE_{l1}\,E_{1l}m=\sum_l(a_{jl}E_{11})E_{1l}m$, which is the $j$-th entry of $A$ acting on the column $\alpha(m)$. Naturality is clear.
* An equivalence of module categories preserves direct sums, projectivity (a categorical property) and finite generation (for module categories: $M$ f.g. iff $\mathrm{Hom}(M,-)$ commutes with directed unions of submodules, or directly: $\Phi(R^k)=(R^n)^k$ and $\Psi(S^k)=(E_{11}S)^k\cong(R^n)^k$, so summands of free modules go to summands of free modules). So $\Phi,\Psi$ restrict to inverse bijections $V(R)\leftrightarrow V(S)$ preserving $\oplus$, and $K_0(R)\cong K_0(S)$.
* $\Phi(R^n)=(R^n)^n\cong S$ as left $S$-modules (columns of a matrix), so $[S]\leftrightarrow[R^n]=n[R]$. ∎

**Warning (as in THM-004).** The ring map $s:R\to M_n(R)$, $r\mapsto r\cdot I_n$, induces $s_*[R]=[S]=n[R^n]$; composed with the Morita isomorphism it is **multiplication by $n$** on all of $K_0(R)$, not the identity. On an arbitrary $[P]$ (needed since $K_0(R)$ need not be generated by $[R]$): $S=\bigoplus_jSE_{jj}$ as $(S,R)$-bimodules (right $R$-action through $s$), each $SE_{jj}\cong R^n$ as bimodules, so $S\otimes_RP\cong(R^n\otimes_RP)^n\cong\Phi(P)^n$ naturally, hence $\Psi_*s_*[P]=n[P]$. (Added after independent review, finding 13.) For $R=F$ this recovers THM-004 and Weibel II Ex. 2.1.2 ("the subgroup … generated by the free modules has index $n$").

## THM-008 — Local rings

**Statement.** If $R$ is local (unique maximal left ideal $\mathfrak m$, residue division ring $k=R/\mathfrak m$), every f.g. projective $R$-module is free of a unique rank, and $K_0(R)\cong\mathbb Z$, $[R]\mapsto1$.

**Proof.** Let $P\in\mathbf P(R)$ and $r=\dim_k P/\mathfrak mP$ (finite). Lift a $k$-basis of $P/\mathfrak mP$ to $x_1,\ldots,x_r\in P$. By Nakayama's lemma ($P$ f.g., $\mathfrak m=\mathrm{rad}\,R$) the $x_i$ generate $P$, giving a surjection $\pi:R^r\to P$. It splits since $P$ is projective: $R^r\cong P\oplus K$, and $K$ is f.g. (a quotient of $R^r$). Reducing mod $\mathfrak m$ (i.e. applying $k\otimes_R-$, which preserves $\oplus$): $k^r\cong P/\mathfrak mP\oplus K/\mathfrak mK=k^r\oplus K/\mathfrak mK$, so $K/\mathfrak mK=0$ by dimension count over the division ring $k$, and $K=0$ by Nakayama. Hence $P\cong R^r$. Uniqueness of $r$: $R^r\cong R^s\Rightarrow k^r\cong k^s\Rightarrow r=s$. Now apply the general form of THM-001 (§4 there: IBN + all f.g. projectives free). ∎

Kaplansky (REF-004) removes "finitely generated": every projective module over a local ring is free. Not needed here.

## THM-009 — Principal ideal domains

**Statement.** If $R$ is a PID, $K_0(R)\cong\mathbb Z$ via rank.

**Proof.** Identical to THM-002 with $\mathbb Z,\mathbb Q$ replaced by $R$ and its fraction field $Q(R)$: a submodule of $R^n$ is free of rank $\le n$ (induction, the image of a coordinate projection is a principal ideal, hence $0$ or $\cong R$, and the sequence splits); rank is $\dim_{Q(R)}Q(R)\otimes_RP$. ∎

## THM-010 — Dedekind domains

**Statement.** Let $R$ be a Dedekind domain with ideal class group $\mathrm{Cl}(R)$. Then
$$K_0(R)\xrightarrow{\ \cong\ }\mathbb Z\oplus\mathrm{Cl}(R),\qquad [P]\mapsto(\mathrm{rk}\,P,\ [\textstyle\bigwedge^{\mathrm{rk}P}P]).$$

**Proof (sketch; depends on cited results).**
1. *(Steinitz, cited.)* Every nonzero $P\in\mathbf P(R)$ of rank $r$ is isomorphic to $R^{r-1}\oplus I$ for a nonzero ideal $I$, and $I\oplus J\cong R\oplus IJ$ for nonzero ideals $I,J$. Nonzero ideals of a Dedekind domain are invertible, hence f.g. projective of rank $1$.
2. *Determinant.* $\det P:=\bigwedge^rP$ is an invertible module and $\det(P\oplus Q)\cong\det P\otimes\det Q$, so $\det:V(R)\to\mathrm{Pic}(R)$ is additive-to-multiplicative; $\mathrm{Pic}(R)\cong\mathrm{Cl}(R)$ for Dedekind $R$. Together with rank this gives a homomorphism $K_0(R)\to\mathbb Z\oplus\mathrm{Cl}(R)$.
3. *Bijectivity.* Surjective: $[R^{r-1}\oplus I]\mapsto(r,[I])$ and subtraction. Injective: if $\mathrm{rk}P=\mathrm{rk}Q=r$ and $\det P\cong\det Q$, then by 1, $P\cong R^{r-1}\oplus I$, $Q\cong R^{r-1}\oplus J$ with $I\cong\det P\cong\det Q\cong J$, so $P\cong Q$; for differences use $[P]-[Q]=[P\oplus Q']-[R^m]$. ∎

Weibel states the more general Cor. 2.6.3: for a 1-dimensional commutative noetherian ring, $K_0(R)\cong H_0(R)\oplus\mathrm{Pic}(R)$; for a Dedekind domain $H_0(R)=\mathbb Z$ (connected spectrum) and $\mathrm{Pic}=\mathrm{Cl}$. The identification "Dedekind ⇒ special case" is our deduction; Weibel does not spell it out on that page.

**Closing the gap (added 2026-12-21).** Step 1 now follows from LEM-005 and LEM-002 below. What remains cited are standard facts: nonzero (fractional) ideals of a Dedekind domain are invertible, unique factorization of ideals, CRT, $\bigwedge^{p+q}(P\oplus Q)\cong\bigwedge^pP\otimes\bigwedge^qQ$ for projectives of ranks $p,q$, and $I\otimes_RJ\cong IJ$ for invertible ideals.

### LEM-005 — f.g. torsion-free modules are sums of ideals

*Statement.* $R$ Dedekind with fraction field $K$, $P$ f.g. torsion-free of rank $r=\dim_KK\otimes_RP$. Then $P\cong I_1\oplus\cdots\oplus I_r$ with nonzero ideals $I_k$.
*Proof.* Induction on $r$; $r=0$ gives $P=0$ (torsion-free). Embed $P\subset K\otimes_RP\cong K^r$ and let $\pi$ be the last coordinate. $\pi(P)$ is a nonzero f.g. $R$-submodule of $K$ (if it were $0$, $P\subset K^{r-1}$ would contradict the rank), i.e. a fractional ideal, isomorphic to an ideal by clearing denominators, hence projective. So $P\cong\ker\pi|_P\oplus\pi(P)$, and $\ker\pi|_P$ is f.g. (a summand), torsion-free, of rank $r-1$. ∎

### LEM-002 — $I\oplus J\cong R\oplus IJ$

*Statement.* For nonzero ideals $I,J$ of a Dedekind domain $R$: $I\oplus J\cong R\oplus IJ$.
*Proof.* (a) *Moving $J$ to be coprime to $I$.* Let $P_1,\ldots,P_k$ be the primes dividing $I$. Since $J^{-1}P_i\subsetneq J^{-1}$, CRT applied to $J^{-1}/J^{-1}P_1\cdots P_k\cong\prod_iJ^{-1}/J^{-1}P_i$ gives $\alpha\in J^{-1}$ with $\alpha\notin J^{-1}P_i$ for all $i$. Then $J':=\alpha J\subseteq R$ is an ideal isomorphic to $J$, and $v_{P_i}(J')=v_{P_i}(\alpha)+v_{P_i}(J)=0$ for every $i$, so $I+J'=R$. Also $IJ'=\alpha IJ\cong IJ$.
(b) *Coprime case.* If $I+J'=R$, the map $I\oplus J'\to R$, $(a,b)\mapsto a+b$, is surjective with kernel $\{(c,-c):c\in I\cap J'\}\cong I\cap J'=IJ'$ (coprime ideals). $R$ is free, so the sequence splits: $I\oplus J'\cong R\oplus IJ'$. With (a): $I\oplus J\cong I\oplus J'\cong R\oplus IJ'\cong R\oplus IJ$. ∎

**Steinitz form (Step 1 of THM-010).** By LEM-005 and repeated LEM-002, every nonzero $P\in\mathbf P(R)$ of rank $r$ satisfies $P\cong R^{r-1}\oplus I_1\cdots I_r$.

## EX-001 — Torsion in $K_0$: $R=\mathbb Z[\sqrt{-5}]$

Let $I=(2,1+\sqrt{-5})$. Everything below is verified by hand (deduction, complete):

* $I$ is not principal: if $I=(\alpha)$, then $N(\alpha)$ divides $N(2)=4$ and $N(1+\sqrt{-5})=6$, so $N(\alpha)\in\{1,2\}$. $N(a+b\sqrt{-5})=a^2+5b^2=2$ has no integer solution, and $N(\alpha)=1$ means $I=R$; but $R/I\cong\mathbb Z/2$ (since $\sqrt{-5}\equiv1$ and $2\equiv0$), so $I\neq R$.
* $I^2=(2)$: $I^2=(4,\ 2+2\sqrt{-5},\ (1+\sqrt{-5})^2)=(4,\,2+2\sqrt{-5},\,-4+2\sqrt{-5})=2\,(2,\,1+\sqrt{-5},\,-2+\sqrt{-5})$, and the last ideal contains $(1+\sqrt{-5})-(-2+\sqrt{-5})=3$ and $2$, hence $1$.
* By LEM-002, $I\oplus I\cong R\oplus I^2\cong R\oplus R$. So $x:=[I]-[R]$ satisfies $2x=0$, while $x\neq0$ because $I\not\cong R$ and (THM-010) the class map is injective.

Hence (LEM-002 now proved above) $K_0(\mathbb Z[\sqrt{-5}])\supseteq\mathbb Z\oplus\mathbb Z/2$ (equality iff $\mathrm{Cl}\cong\mathbb Z/2$, a classical computation, not reproved here). First example in this repository of a ring whose $K_0$ is **not** detected by rank.
