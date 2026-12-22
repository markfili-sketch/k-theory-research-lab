# THM-022 — $K_0(\mathbb F_p[C_n])$ for all $n$, in particular the modular case $p\mid n$

| Field | Value |
|---|---|
| Kind | deduction (from THM-005, THM-006, THM-008 and CRT); the statement is standard, the write-up is ours |
| Proof | complete |
| Review | independent (AI reviewer, same model family; own proofs first): `reports/review-4-THM-002-003-022.md`, accepted with minor corrections, applied |
| Formalization | compiled (`formalization/lean/KTheoryLab/CyclicAlgebra.lean`): `K0.cyclicAlgebra` for every field and $n\ge1$, with regular class $(1,\dots,1)$ and cone $\mathbb N^r$; `numFactors_modular`: $X^{p^am}-1$ and $X^m-1$ have the same number of distinct irreducible factors. `K0.cyclicAlgebra_apply` (`Coordinates.lean`): the coordinates are the ranks over the local factors. Not formalized: residue fields and degrees, the count by cyclotomic cosets, the $2^r$ idempotents, non-semisimplicity |
| Evidence | EXP-002 `--modular`: Frobenius identity, Berlekamp count on the non-squarefree $x^n-1$, cosets mod $m$ cross-checked with distinct-degree factorization, brute-force idempotent count |
| Depends on | THM-005, THM-006, THM-008 (THM-011b is the special case $a=0$, not used) |

## Statement

Let $p$ be prime and $n=p^am$ with $a\ge0$, $p\nmid m$ (the new case is $a\ge1$). Let $x^m-1=f_1\cdots f_r$ be its factorization into monic irreducibles over $\mathbb F_p$ (they are pairwise distinct, step 3), $d_i=\deg f_i$, $e=p^a$. Then
$$\mathbb F_p[C_n]\;\cong\;\prod_{i=1}^r L_i,\qquad L_i=\mathbb F_p[x]/(f_i^{\,e}),$$
each $L_i$ is a commutative local ring with residue field $\mathbb F_{p^{d_i}}$ and $\dim_{\mathbb F_p}L_i=e\,d_i$, and the map
$$\rho:K_0(\mathbb F_p[C_n])\to\mathbb Z^r,\qquad [P]\mapsto\bigl(\mathrm{rank}_{L_i}(L_i\otimes P)\bigr)_i$$
(ranks over $L_i$, **not** $\mathbb F_p$-dimensions, which would be $e\,d_i\cdot\mathrm{rank}$) is an isomorphism of ordered groups with order unit:
$$\bigl(K_0(\mathbb F_p[C_n]),\,K_0^+,\,[\mathbb F_p[C_n]]\bigr)\;\cong\;(\mathbb Z^r,\ \mathbb N^r,\ (1,\ldots,1)).$$
Moreover $\mathbb F_p[x]/(x^n-1)$ has exactly $2^r$ idempotents. For $a\ge1$ the ring is not semisimple, while $\mathbb F_p[C_m]$ is, yet their ordered $K_0$ with order unit are isomorphic.

## Proof

1. *Presentation.* Let $g$ generate $C_n$. The $\mathbb F_p$-algebra map $\mathbb F_p[x]\to\mathbb F_p[C_n]$, $x\mapsto g$, is surjective (its image contains the basis $1,g,\ldots,g^{n-1}$) and kills $x^n-1$; the induced map $\mathbb F_p[x]/(x^n-1)\to\mathbb F_p[C_n]$ is a surjection between $n$-dimensional spaces, hence an isomorphism.
2. *Frobenius.* In characteristic $p$, $(u-v)^{p}=u^p-v^p$ for commuting $u,v$; iterating, $(x^m-1)^{e}=x^{me}-1=x^n-1$.
3. *Separability of $x^m-1$.* Its derivative is $mx^{m-1}$ with $m$ a unit in $\mathbb F_p$, so $\gcd(x^m-1,mx^{m-1})=1$ (the only possible common root, $0$, is not a root of $x^m-1$). Hence the $f_i$ are pairwise distinct, so pairwise coprime, and so are the powers $f_i^{e}$.
4. *CRT.* $x^n-1=\prod_i f_i^{\,e}$ with pairwise coprime factors, so $\mathbb F_p[x]/(x^n-1)\cong\prod_i\mathbb F_p[x]/(f_i^{\,e})$.
5. *Each $L_i$ is local.* Ideals of $L_i$ correspond to ideals of the PID $\mathbb F_p[x]$ containing $f_i^{e}$, i.e. to $(h)$ with $h\mid f_i^{e}$, i.e. $(f_i^{j})$, $0\le j\le e$. The unique maximal one is $\mathfrak m_i=(f_i)/(f_i^{e})$, with $\mathfrak m_i^{e}=0$ and quotient $\mathbb F_p[x]/(f_i)\cong\mathbb F_{p^{d_i}}$. $\dim L_i=\deg f_i^{e}=ed_i$.
6. *$K_0$.* THM-008 (local rings: every f.g. projective is free, rank well defined; here $L_i$ is commutative) gives $V(L_i)\cong\mathbb N$, $K_0(L_i)\cong\mathbb Z$ by rank, $[L_i]\mapsto1$. THM-006 (by induction on $r$) gives $V(\prod L_i)\cong\mathbb N^r$, $\langle P\rangle\mapsto(\mathrm{rank}\,e_iP)_i$ with $e_i$ the idempotents of the product, and $e_iP\cong L_i\otimes P$. THM-005 transports along the ring isomorphisms of steps 1 and 4. Since $V\cong\mathbb N^r$, $K_0\cong\mathbb Z^r$, the positive cone (image of $V$) is $\mathbb N^r$ and $[R]\mapsto(1,\ldots,1)$.
7. *Idempotents.* An idempotent of a commutative local ring $L$ is $0$ or $1$: $e(1-e)=0$ and one of $e$, $1-e$ is a unit (they cannot both lie in $\mathfrak m$, since their sum is $1$). Idempotents of $\prod L_i$ are computed componentwise, so there are $2^r$.
8. *Not semisimple for $a\ge1$.* The image of $f_1\cdots f_r$ in $\prod L_i$ is nonzero (as $e\ge2$) and nilpotent (its $e$-th power is $x^n-1$), so the Jacobson radical is nonzero. ∎

## Points that need care

* **Which multiplicity is counted.** $r$ counts *distinct* irreducible factors of $x^n-1$ (equivalently of $x^m-1$), not factors with multiplicity: for $p=2$, $n=4$, $x^4-1=(x+1)^4$ and $K_0=\mathbb Z$. EXP-002 checks this with a Berlekamp count on the non-squarefree polynomial. **Lemma.** $\dim_{\mathbb F_p}\{g\in A: g^p=g\}=r$ for $A=\mathbb F_p[x]/(x^n-1)$. *Proof.* Frobenius $g\mapsto g^p$ is a ring endomorphism, so it commutes with the CRT isomorphism of step 4, and the fixed set is the product of the fixed sets of the $L_i$. In $L=L_i$: the elements $c\cdot1$, $c\in\mathbb F_p$, are fixed. Conversely let $g^p=g$. Then $\bar g\in\mathbb F_{p^{d_i}}$ satisfies $\bar g^p=\bar g$, so $\bar g\in\mathbb F_p$, i.e. $\bar g=\bar c$ for some $c\in\mathbb F_p$. Put $h=g-c\cdot1$; then $h\in\mathfrak m_i$, so $h^{e}=0$, and $h^p=g^p-c^p=g-c=h$, so $h=h^{p^k}=0$ for $p^k\ge e$. Hence the fixed set of $L$ is $\mathbb F_p$ and the total dimension is $r$. ∎
* **$K_0$ does not see the nilpotents.** With $J=\prod\mathfrak m_i$ the Jacobson radical, $A/J\cong\prod\mathbb F_{p^{d_i}}\cong\mathbb F_p[C_m]$ (THM-011b, same $f_i$), and the quotient map sends $[L_i]$ to $[\mathbb F_{p^{d_i}}]$, i.e. the $i$-th basis vector to the $i$-th basis vector; so it induces an isomorphism on $K_0$. What $K_0$ forgets is $e$: the dimensions $ed_i$ of the projective indecomposables. The Cartan matrix ($e\cdot I_r$ here) records it; it is not part of $K_0$.
* **Not a statement about $\mathbb Z[C_n]$.** Over $\mathbb Z$ the answer involves class groups (issue #17); THM-022 is only about $\mathbb F_p$.

## Source

The decomposition is elementary (CRT). The general principle $K_0(A)\cong K_0(A/J)$ for Artinian $A$ (idempotent lifting) is classical; it is not used in the proof above, which relies only on THM-005, THM-006 and THM-008, and no source is cited for it until a pinpoint has been checked.
