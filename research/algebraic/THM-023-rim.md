# THM-023 — Rim: $K_0(\mathbb Z[C_p])\cong K_0(\mathbb Z[\zeta_p])\cong\mathbb Z\oplus\mathrm{Cl}(\mathbb Z[\zeta_p])$

| Field | Value |
|---|---|
| Kind | known result (Rim); two proofs here: a deduction from a cited theorem (Mayer–Vietoris for Milnor squares) and THM-010, and a direct one (§Second proof) |
| Proof | §Proof is complete modulo three cited inputs; §Second proof does not use C1: (C1) Weibel II Theorem 2.9 (Mayer–Vietoris); (C2) $\mathbb Z[\zeta_p]$ is Dedekind in the sense of THM-010 (every nonzero ideal invertible), via $\mathbb Z[\zeta_p]=\mathcal O_{\mathbb Q(\zeta_p)}$ and the equivalence of the two definitions of Dedekind domain; (C3) $\Phi_p$ is irreducible over $\mathbb Q$ (Eisenstein after $x\mapsto x+1$) |
| Review | AI review: first proof `reports/review-5-THM-023.md`, second proof `reports/review-7-formalization.md`; corrections applied |
| Formalization | compiled, following the second proof (`formalization/lean/KTheoryLab/MilnorSquare.lean`, `Rim.lean`): `K0.map_rim_bijective`, `K0.rimClassGroup`. C2 and C3 are Mathlib's |
| Evidence | EXP-005: $\mathrm{Cl}(\mathbb Z[\zeta_p])$ by PARI/GP for $p\le31$. The check `pari-rim` tests the isomorphism on 45 sample classes ($p\le29$): the class of $(q,g-a)$ in $\mathbb Z[C_p]$ has the same order as its image in $\mathrm{Cl}(\mathbb Z[\zeta_p])$, by an explicit generator |
| Depends on | THM-001, THM-002, THM-010 (LEM-005, LEM-007, LEM-009), LEM-004, C1, C2, C3 |
| Source | Weibel II, §2 Exercises, Exercise 2.9 "Rim squares", pp. 15–16 (the statement and the hint); II Theorem 2.9 (Mayer–Vietoris), subsection "Mayer–Vietoris sequences", p. 13 (C1). Numbers and pages read through an automated extraction of the author's PDF, re-queried twice, not checked by eye; see `literature/search-log.md`, entry 13 |

## Statement

Let $p$ be prime, $G=\langle g\rangle$ cyclic of order $p$, $\zeta=\zeta_p$ a primitive $p$-th root of unity, $S=\mathbb Z[\zeta]$. The ring map $\pi:\mathbb Z[G]\to S$, $g\mapsto\zeta$, induces an isomorphism
$$\pi_*:K_0(\mathbb Z[G])\xrightarrow{\ \cong\ }K_0(S)\cong\mathbb Z\oplus\mathrm{Cl}(S),$$
the last isomorphism being THM-010 (rank, Steinitz class). In particular $\tilde K_0(\mathbb Z[C_p]):=K_0(\mathbb Z[C_p])/\mathbb Z\cdot[\mathbb Z[C_p]]\cong\mathrm{Cl}(\mathbb Z[\zeta_p])$.

## Proof

Write $R=\mathbb Z[G]=\mathbb Z[x]/(x^p-1)$ and $\Phi=1+x+\cdots+x^{p-1}$, so $x^p-1=(x-1)\Phi$. By C3 and Gauss's lemma, $\Phi$ is the minimal polynomial of $\zeta$ over $\mathbb Q$ and is primitive, so $\mathbb Z[x]/(\Phi)\cong\mathbb Z[\zeta]=S$.

1. *The Milnor square.* Let $I=(x-1)R$. Consider
$$\begin{array}{ccc}R&\xrightarrow{\pi}&S\\ \downarrow&&\downarrow\\ R/I=\mathbb Z&\xrightarrow{}&S/\pi(I)=\mathbb F_p.\end{array}$$
   - $R/I=\mathbb Z[x]/(x-1)\cong\mathbb Z$.
   - $S/(\zeta-1)\cong\mathbb Z[x]/(\Phi,x-1)\cong\mathbb Z/\Phi(1)=\mathbb Z/p$.
   - $\pi$ maps $I$ isomorphically onto $(\zeta-1)S$. It is onto because $\pi(x-1)=\zeta-1$. It is injective: let $N=\Phi(x)\in R$, so $\ker\pi=NR$ (by the previous paragraph), and $xN=N$, hence $rN=\varepsilon(r)N$ with $\varepsilon:R\to\mathbb Z$ the augmentation. If $r\in I\cap NR$, write $r=sN=\varepsilon(s)N$; then $0=\varepsilon(r)=\varepsilon(s)\,p$, so $\varepsilon(s)=0$ and $r=0$. (Only $\Phi(1)=p\neq0$ is used here.)

   So the square is a Milnor square in Weibel's sense (an ideal of $R$ mapped isomorphically onto an ideal of $S$).
2. *Mayer–Vietoris (C1).* Weibel II Thm. 2.9 gives the exact sequence
$$GL(\mathbb F_p)\xrightarrow{\partial}K_0(R)\xrightarrow{\Delta}K_0(S)\oplus K_0(\mathbb Z)\xrightarrow{\pm}K_0(\mathbb F_p),$$
   with $\operatorname{im}\partial$ the double coset space $GL(S)\backslash GL(\mathbb F_p)/GL(\mathbb Z)$.
3. *$\partial=0$.* Let $\gamma\in GL_n(\mathbb F_p)$ and $a=\det\gamma\in\mathbb F_p^\times$, $a\equiv i\pmod p$ with $1\le i<p$.
   - The cyclotomic unit $u_i=(\zeta^i-1)/(\zeta-1)=1+\zeta+\cdots+\zeta^{i-1}$ is a unit of $S$: its inverse is $(\zeta-1)/(\zeta^i-1)=(\zeta^{ij}-1)/(\zeta^i-1)$ for $ij\equiv1\pmod p$, a polynomial in $\zeta^i$.
   - The image of $u_i$ in $S/(\zeta-1)=\mathbb F_p$ is $i=a$.
   - So $d=\mathrm{diag}(u_i,1,\ldots,1)\in GL_n(S)$ maps to $\bar d=\mathrm{diag}(a,1,\ldots,1)$.
   - Then $\bar d^{-1}\gamma\in SL_n(\mathbb F_p)=E_n(\mathbb F_p)$ ($\mathbb F_p$ is a field; LEM-004). Every elementary matrix $e_{kl}(\bar c)$ lifts to $e_{kl}(c)\in E_n(\mathbb Z)\subseteq GL_n(\mathbb Z)$, since $\mathbb Z\to\mathbb F_p$ is onto.
   - Hence $\gamma=\bar d\cdot\bar\varepsilon$ with $\bar d$ in the image of $GL(S)$ and $\bar\varepsilon$ in the image of $GL(\mathbb Z)$: there is exactly one double coset, and $\partial=0$.
   - *Independent of the side convention:* elementary matrices also lift to $E_n(S)$, so $GL_n(S)\to GL_n(\mathbb F_p)$ is already onto, and the double coset space is a point whichever group acts on which side.
4. *$\Delta$ is injective with image the kernel of $\pm$.* By exactness, $K_0(R)\cong\ker\bigl(K_0(S)\oplus K_0(\mathbb Z)\to K_0(\mathbb F_p)\bigr)$, $(\xi,m)\mapsto\bar\xi-\bar m$ (up to the sign convention).
   - $K_0(\mathbb Z)\to K_0(\mathbb F_p)$ is the identity of $\mathbb Z$ under the rank isomorphisms of THM-002 and THM-001.
   - $K_0(S)\to K_0(\mathbb F_p)$ is $\mathrm{rk}$, under THM-010 and THM-001. Let $\mathfrak m=(\zeta-1)$, so $S/\mathfrak m=\mathbb F_p$. By LEM-005, $P\cong S^{r-1}\oplus\mathfrak a$ for a nonzero ideal $\mathfrak a$; by LEM-009 and LEM-007 we may replace $\mathfrak a$ by an isomorphic ideal coprime to $\mathfrak m$. Then $\mathfrak a\otimes_S S/\mathfrak m=\mathfrak a/\mathfrak m\mathfrak a$, and $\mathfrak m\mathfrak a=\mathfrak m\cap\mathfrak a$ (coprime ideals), so $\mathfrak a/\mathfrak m\mathfrak a\cong(\mathfrak a+\mathfrak m)/\mathfrak m=S/\mathfrak m=\mathbb F_p$. Hence $\dim_{\mathbb F_p}(P\otimes_S\mathbb F_p)=r=\mathrm{rk}\,P$.
   - So the kernel is $\{(\xi,\mathrm{rk}\,\xi)\}$, and the projection to $K_0(S)$ is an isomorphism. The composite $K_0(R)\to K_0(S)$ is $\pi_*$.
5. *THM-010*, which uses C2, gives $K_0(S)\cong\mathbb Z\oplus\mathrm{Cl}(S)$ with $[S]\mapsto(1,0)$. Since $\pi_*[R]=[S]$, $\tilde K_0(R)=K_0(R)/\mathbb Z[R]\cong\mathrm{Cl}(S)$. ∎

## Second proof (no Mayer–Vietoris)

This is the proof formalized in Lean. It replaces C1 by a direct patching argument, valid in the following generality.

**Proposition.** Let $R=S\times_kZ$ be a fibre product of commutative rings along surjections $p:S\to k$, $q:Z\to k$, with projections $\pi:R\to S$, $\varepsilon:R\to Z$. Assume that $k$ is a field, that $S^\times\to k^\times$ is onto, and that $q_*:K_0(Z)\to K_0(k)$ is injective. Then $\pi_*:K_0(R)\to K_0(S)$ is an isomorphism.

Note that $\pi$ and $\varepsilon$ are onto, since $p$, $q$ are and $R$ is the fibre product; hence $P\to S\otimes_RP$ and $P\to Z\otimes_RP$ are onto for every $P$.

*Lifting.* $GL_n(S)\to GL_n(k)$ is onto: an invertible matrix over $k$ is a product of transvections and an invertible diagonal matrix, and both lift. Hence every surjective $p$-semilinear map $c:S^n\to k^n$ is $p\circ\hat c$ for some $\hat c\in GL_n(S)$.

*Patching.* For an $S$-module $Q$ and a $p$-semilinear $c:Q\to k^r$ put $M(c)=\{(x,z)\in Q\times Z^r: c(x)=q(z)\}$, an $R$-module. If $c=p\circ\hat c$ with $\hat c:Q\cong S^r$, then $M(c)\cong R^r$, because $R$ is the fibre product. Also $M(c\oplus c')\cong M(c)\oplus M(c')$.

*Surjectivity.* Let $Q$ be f.g. projective over $S$, $Q\oplus Q'\cong S^n$, and let $c:Q\to k\otimes Q\cong k^r$, $c':Q'\to k\otimes Q'\cong k^{r'}$ be the canonical maps; $r+r'=n$. By lifting and patching, $M(c)\oplus M(c')\cong R^n$, so $M(c)$ is f.g. projective. The maps $S\otimes_RM(c)\to Q$ and $S\otimes_RM(c')\to Q'$ are onto ($q$ is). Their sum is a surjection between modules isomorphic to $S^n$; $S$ is commutative, so it is injective. So $S\otimes_RM(c)\cong Q$ and $\pi_*[M(c)]=[Q]$.

*Injectivity.* Let $\pi_*x=0$. Then $q_*\varepsilon_*x=p_*\pi_*x=0$, so $\varepsilon_*x=0$. Write $x=[P]-[R^m]$; after adding a free module to $P$ and to $R^m$ (LEM-001) we may assume $S\otimes_RP\cong S^m$ and $Z\otimes_RP\cong Z^m$. Let $b:P\to Z\otimes_RP\cong Z^m$. The map $q\circ b:P\to k^m$ factors through $a:P\to S\otimes_RP$ as $c\circ a$, by the universal property, and $c$ is onto. The map $P\to M(c)$, $u\mapsto(a(u),b(u))$ is
- injective: if $a(u)=0$ and $b(u)=0$, then $\pi(\varphi(u))=0$ and $\varepsilon(\varphi(u))=0$ for every linear form $\varphi:P\to R$, so $\varphi(u)=0$ for all $\varphi$, and $u=0$ since $P$ is projective;
- onto: given $(s,z)$, choose $u$ with $a(u)=s$. Then $z-b(u)\in(\ker q)^m$, so $z_i-b(u)_i=\varepsilon(n_i)$ with $\pi(n_i)=0$ (fibre product). With $b(w_i)=e_i$, the element $u+\sum n_iw_i$ maps to $(s,z)$.

By lifting and patching, $P\cong M(c)\cong R^m$, so $x=0$. ∎

**Application.** $R=\mathbb Z[x]/(x^p-1)$, $S=\mathbb Z[x]/(\Phi)$, $Z=\mathbb Z$, $k=\mathbb F_p$.
- *Fibre product.* If $f(1)\equiv z\pmod p$, then $f+\Phi\cdot(z-f(1))/p$ has the same class in $S$ and value $z$ at $1$. If $\Phi\mid f$ and $f(1)=0$, write $f=\Phi g$; then $p\,g(1)=0$, so $(x-1)\mid g$ and $x^p-1\mid f$.
- *Units.* Let $ij\equiv1\pmod p$ with $i,j\ge1$. In $\mathbb Z[x]$, $(1+x+\cdots+x^{i-1})(1+x^i+\cdots+x^{i(j-1)})=1+x+\cdots+x^{ij-1}$. Modulo $\Phi$ we have $x^p=1$ and $1+\cdots+x^{p-1}=0$, so the right side is $1$. Thus $1+x+\cdots+x^{i-1}$ is a unit of $S$, with image $i$ in $\mathbb F_p$.
- *Injectivity of $q_*$.* $K_0(\mathbb Z)$ is generated by $[\mathbb Z]\mapsto[\mathbb F_p]$, of infinite order (THM-001, THM-002).

So $\pi_*:K_0(R)\cong K_0(\mathbb Z[x]/(\Phi))$, without C1, C2 or C3. Only the identification $\mathbb Z[x]/(\Phi)\cong\mathbb Z[\zeta]$ (C3) and that with $\mathbb Z\oplus\mathrm{Cl}(S)$ needs C2, C3 and THM-010.

## Points that need care

* **Cited inputs.**
  - C1 is a real theorem (Milnor patching), not proved here in general; the second proof avoids it. Its exact hypotheses were read through an automated extraction of Weibel's PDF, not by eye.
  - C2 needs two standard facts: $\mathbb Z[\zeta_p]=\mathcal O_{\mathbb Q(\zeta_p)}$, and a ring of integers (noetherian, integrally closed, of dimension 1) has every nonzero ideal invertible, which is the definition THM-010 uses. No pinpoint has been checked for either.
  - C3 is Eisenstein's criterion, standard.
* **Where $p$ prime is used.** It is used three times:
  - $\Phi$ is irreducible, so $S$ is a domain;
  - $S/(\zeta-1)\cong\mathbb F_p$ is a field, so $SL=E$;
  - the cyclotomic units reach every element of $\mathbb F_p^\times$.

  No claim is made here about composite $n$.
* **Values are not part of the proof.** EXP-005 computes $\mathrm{Cl}(\mathbb Z[\zeta_p])$ with PARI/GP: trivial for $p\le19$ (certified), and, conditionally on GRH, $\mathbb Z/3$, $(\mathbb Z/2)^3$, $\mathbb Z/9$ for $p=23,29,31$. By the theorem these are the groups $\tilde K_0(\mathbb Z[C_p])$.
* **$\mathbb Z$ versus $\mathbb F_p$.** THM-022 treats $\mathbb F_p[C_n]$, where $K_0$ is free. Here $K_0$ can have torsion: the class group.
