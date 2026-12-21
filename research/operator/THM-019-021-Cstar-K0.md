# $K_0$ of C*-algebras (milestone M7)

**Scope rule.** $K_0^{C^*}(A)$ is defined with *projections* and Murray–von Neumann equivalence. Its relation to algebraic $K_0$ of the underlying ring is a theorem (THM-021), not a definition.

| Id | Statement | Kind | Proof | Source |
|---|---|---|---|---|
| DEF-008 | $K_0^{C^*}(A)=G(\mathcal D(A))$, $A$ unital | definition | — | Rørdam–Larsen–Laustsen (REF-009), Ch. 3 (pinpoint not checked) |
| THM-019 | $K_0^{C^*}(\mathbb C)\cong\mathbb Z$, $K_0^{C^*}(M_n(\mathbb C))\cong\mathbb Z$ with $[1]=n$ | deduction | complete, independently reviewed (review C) | — |
| THM-020 | $K_0^{C^*}(C(X))\cong K^0_{\mathrm{top}}(X)$, $X$ compact Hausdorff | known result | cited | REF-009, REF-010 |
| THM-021 | For unital $A$: $K_0^{C^*}(A)\cong K_0(A)$ (algebraic, underlying ring) | known result | cited | REF-010 (Blackadar), pinpoint not checked |

## DEF-008

$A$ unital C*-algebra. $P_\infty(A)=\bigsqcup_nP_n(A)$, $P_n(A)$ the projections ($p=p^*=p^2$) in $M_n(A)$. $p\sim q$ (Murray–von Neumann) iff $p=v^*v$, $q=vv^*$ for some rectangular $v$. $\mathcal D(A)=P_\infty(A)/\!\sim$ with $[p]+[q]=[\mathrm{diag}(p,q)]$ is a commutative monoid; $K_0^{C^*}(A)$ is its group completion.

## THM-019 (deduction, complete)

For $A=M_n(\mathbb C)$: a projection $p\in M_k(M_n(\mathbb C))=M_{kn}(\mathbb C)$ is Murray–von Neumann equivalent to $q$ iff $\operatorname{rank}p=\operatorname{rank}q$ (polar decomposition / choose orthonormal bases of the ranges to build a partial isometry $v$). So $\mathcal D(M_n(\mathbb C))\cong\mathbb N$ via rank, $K_0^{C^*}\cong\mathbb Z$, and the unit $1\in M_n(\mathbb C)$ has rank $n$; with the normalization $[e_{11}]\mapsto1$ we get $[1]=n$. This matches THM-004 for $F=\mathbb C$ ($[V]=[\mathbb C^n]\leftrightarrow[e_{11}]$, $[R]\leftrightarrow[1]$), **after** identifying the theories via THM-021, and EXP-001's identity $[R^ke]=\operatorname{rk}(e)[V]$. The ordered group with order unit $(\mathbb Z,\mathbb N,n)$ is the invariant that distinguishes $M_n(\mathbb C)$ for different $n$ (Elliott's classification of AF algebras uses exactly this invariant; mentioned for orientation only).

## THM-020, THM-021 (cited)

* THM-020: projections in $M_n(C(X))$ are fiberwise orthogonal projections, whose ranges form vector bundles; this gives $K_0^{C^*}(C(X))\cong K^0_{\mathrm{top}}(X)$ (REF-009/REF-010; compare THM-016).
* THM-021: in a unital C*-algebra every idempotent is similar to a projection, and for projections similarity, unitary equivalence (after stabilization) and Murray–von Neumann equivalence give the same $K_0$; hence the C*-definition agrees with the algebraic $K_0$ of the underlying ring. **This agreement fails for $K_1$:** algebraic $K_1(\mathbb C)\cong\mathbb C^\times$ (THM-012) while $K_1^{C^*}(\mathbb C)=\pi_0(GL_\infty(\mathbb C))=0$, because $GL_n(\mathbb C)$ is connected.

## Comparison table of the three $K_0$'s

| | algebraic $K_0(R)$ | $K^0_{\mathrm{top}}(X)$ | $K_0^{C^*}(A)$ |
|---|---|---|---|
| objects | f.g. projective $R$-modules | complex vector bundles | projections in $M_\infty(A)$ |
| equivalence | module isomorphism | bundle isomorphism | Murray–von Neumann |
| $K_0$ of a point / field | $\mathbb Z$ (THM-001) | $\mathbb Z$ (THM-017) | $\mathbb Z$ (THM-019) |
| bridge | — | THM-016 (Swan): $\cong K_0(C(X))$ | THM-021: $\cong K_0$ of underlying ring; THM-020: $C(X)$ |
| $K_1$ of $\mathbb C$ | $\mathbb C^\times$ | $K^{-1}(\mathrm{pt})=0$ | $0$ |
| periodicity | not for integral $K_*$ (appears with finite coefficients / Bott inverted) | Bott, period 2 | Bott, period 2 |
