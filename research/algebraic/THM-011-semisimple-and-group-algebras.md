# THM-011 — $K_0$ of semisimple algebras and of $\mathbb F_p[C_n]$ (milestone M4)

| Field | Value |
|---|---|
| Kind | known result (11a: Wedderburn–Artin is cited); 11b is a deduction from 11a/THM-003 |
| Proof | complete (Wedderburn–Artin is needed only to apply 11a to an arbitrary semisimple ring, not in the proof) |
| Review | independent: `reports/review-2-C.md` (correct; minor corrections applied) |
| Formalization | compiled: 11a in general (`KTheoryLab/Semisimple.lean`, `K0.semisimple`, and for a given decomposition `K0.semisimpleModel` in `Coordinates.lean`; Wedderburn–Artin from Mathlib); 11b as $K_0(F[C_n])\cong\mathbb Z^r$, $r$ the number of distinct irreducible factors of $X^n-1$ (`KTheoryLab/CyclicAlgebra.lean`, `K0.cyclicAlgebra`). The field factors, their degrees and the count by cyclotomic cosets are not formalized |
| Evidence | EXP-002 (three independent computations agree on 151 cases) |
| Depends on | THM-001, THM-003, THM-006, THM-007, THM-008 |

## THM-011a — Semisimple rings

**Statement.** Let $A\cong M_{n_1}(D_1)\times\cdots\times M_{n_r}(D_r)$ with $D_i$ division rings (Wedderburn–Artin: every semisimple Artinian ring has this form; cited, not proved here). Then
$$K_0(A)\cong\mathbb Z^r,\qquad [A]\mapsto(n_1,\ldots,n_r),\qquad K_0(A)^+=\mathbb N^r,$$
and the classes of the $r$ simple modules $D_i^{n_i}$ form the standard basis.

**Proof.** THM-006 reduces to one factor; THM-007 gives $K_0(M_{n_i}(D_i))\cong K_0(D_i)$ with $[M_{n_i}(D_i)]\mapsto n_i[D_i]$ and the column module $D_i^{n_i}\mapsto[D_i]$; THM-001 (division-ring version, formalized in Lean as `K0.equivInt`) gives $K_0(D_i)\cong\mathbb Z$. Positivity: every module over a semisimple ring is a direct sum of simples, so classes of modules are exactly $\mathbb N^r$. ∎

*Precisions (review C, F2–F4).* THM-006 is applied by induction on $r$, and THM-005 transports $K_0$ along the isomorphism $A\cong\prod M_{n_i}(D_i)$. The simple $A$-modules are exactly the $r$ column modules $D_i^{n_i}$ (with the other factors acting by $0$), and by THM-007 the $i$-th one maps to the $i$-th basis vector. In 11b, a primitive $n$-th root of unity $\zeta$ exists in $\overline{\mathbb F}_p$ because $x^n-1$ is separable, and the minimal polynomial of $\zeta^a$ over $\mathbb F_p$ is $\prod_j(x-\zeta^{ap^j})$ over the Frobenius orbit, so its degree is the orbit size.

**Invariant content (corrected 2026-12-22).** In the basis of the simple classes,
$$(K_0(A),K_0(A)^+,[A])\cong(\mathbb Z^r,\mathbb N^r,(n_1,\ldots,n_r)).$$
* The group alone remembers only $r$.
* The pair (group, regular class) does **not** determine the block sizes when $r\ge2$: for $F\times F$ and $F\times M_2(F)$ the pairs are $(\mathbb Z^2,(1,1))$ and $(\mathbb Z^2,(1,2))$, and $T(x,y)=(x,x+y)$ is a group automorphism with $T(1,1)=(1,2)$. $T$ does not preserve $\mathbb N^2$ ($T^{-1}(1,0)=(1,-1)$).
* With the positive cone the sizes are recovered up to permutation: a monoid automorphism of $\mathbb N^r$ permutes the indecomposable nonzero elements (the standard basis vectors), so the triple determines the multiset $\{n_1,\ldots,n_r\}$. Equivalently: the regular class *written in the basis of simple classes* determines it.
* For one block ($r=1$, THM-004) the pair $(\mathbb Z,n)$ already determines $n$ (up to the sign automorphism).
* Neither determines the $D_i$ (e.g. $\mathbb C$ and $\mathbb H$ as $\mathbb R$-algebras both give $(\mathbb Z,\mathbb N,1)$).
* For a general ring, $K_0(R)^+$ denotes the image of $V(R)$; whether the induced preorder is an order is a separate question (it is for semisimple rings, by the above).

Source: Weibel II Ex. 2.1.4 (semisimple rings), p. 6.

## THM-011b — $\mathbb F_p[C_n]$ with $p\nmid n$

**Statement.** Let $p$ be prime, $p\nmid n$, and $x^n-1=f_1\cdots f_r$ the factorization into monic irreducibles over $\mathbb F_p$, $d_i=\deg f_i$. Then
$$\mathbb F_p[C_n]\cong\prod_{i=1}^r\mathbb F_{p^{d_i}},\qquad K_0(\mathbb F_p[C_n])\cong\mathbb Z^r,\ [\mathbb F_p[C_n]]\mapsto(1,\ldots,1),$$
and $\{d_i\}$ is the multiset of sizes of the orbits of $a\mapsto pa$ on $\mathbb Z/n$ (the $p$-cyclotomic cosets).

**Proof.** $\mathbb F_p[C_n]\cong\mathbb F_p[x]/(x^n-1)$. Since $p\nmid n$, $\gcd(x^n-1,\,nx^{n-1})=1$, so $x^n-1$ is separable, the $f_i$ are pairwise coprime, and CRT gives the product of fields $\mathbb F_p[x]/(f_i)\cong\mathbb F_{p^{d_i}}$. THM-003 gives $K_0$ and $[R]=(1,\ldots,1)$. Coset sizes: the roots of $x^n-1$ in $\overline{\mathbb F}_p$ are $\zeta^a$, $a\in\mathbb Z/n$, for a primitive $n$-th root $\zeta$; Frobenius $\zeta^a\mapsto\zeta^{pa}$ permutes them, and the irreducible factors correspond to Frobenius orbits, with degree = orbit size. ∎

**Non-semisimple contrast ($p\mid n$).** $\mathbb F_p[C_p]\cong\mathbb F_p[x]/(x-1)^p$ is local, so $K_0=\mathbb Z$ by THM-008, although it has a nonzero nilpotent ideal; there $K_0$ does not see the length $p$ of the regular module. In EXP-002 these cases are excluded and the separability test is shown to detect them (`tests/test_exp002.py`).

**Characteristic zero (cited, for comparison).** $\mathbb Q[C_n]\cong\prod_{d\mid n}\mathbb Q(\zeta_d)$ because the cyclotomic polynomials $\Phi_d$ are irreducible over $\mathbb Q$, so $K_0(\mathbb Q[C_n])\cong\mathbb Z^{\tau(n)}$, $\tau(n)$ = number of divisors. (Irreducibility of $\Phi_d$ is a known result, not reproved.)

## EXP-002 summary

See `computations/exp002_group_algebras/exp002.py`. Methods A (Berlekamp rank), B (distinct-degree factorization) and C (cyclotomic cosets, no polynomial arithmetic) were compared for $p\in\{2,3,5,7,11\}$, $1\le n\le40$, $p\nmid n$: **151 cases, 0 disagreements**. Examples: $K_0(\mathbb F_2[C_7])\cong\mathbb Z^3$ (degrees $1,3,3$), $K_0(\mathbb F_2[C_{15}])\cong\mathbb Z^5$ (degrees $1,2,4,4,4$).
