# THM-025 – THM-028 — Results added from university questions

University sheets and exams on K-theory (`reports/university-questions-2026-12-26.md`) contain questions that this repository did not answer. The four groups below answer them. The questions are credited there; the statements are known results, and the proofs are written here from the definitions, without copying a solution.

| Id | Statement | Kind | Proof | Review |
|---|---|---|---|---|
| THM-025 | $K_0(\mathrm{End}_K(V))=0$ for $\dim_KV=\aleph_0$; $V(R)\cong\mathbb N\cup\{\infty\}$ | known result | complete | AI review (review 8) |
| THM-026 | $K_0$ commutes with filtered colimits; a ring with $K_0\cong\mathbb Q$; a nonzero commutative ring has $\mathbb Z[R]$ as a direct summand of $K_0$ | known result | complete; existence of a ring with $K_0\cong\mathbb Z/n$ cited | AI review (review 8) |
| THM-027 | the tangent bundle of $S^2$: real, complex and complexified | known result | complete modulo Swan, the hairy ball theorem and homotopy invariance of vector bundles | AI review (review 8) |
| THM-028 | the centre of $E(R)$ is trivial; $K_2(\mathbb F_q)=0$ | known result | complete modulo Matsumoto | AI review (review 8) |

Conventions: `00-conventions.md` (left modules, $R^n$ = row vectors). Formalization: none.

## THM-025 — The ring $\mathrm{End}_K(V)$

**Statement.** Let $K$ be a field, $V$ a $K$-vector space of countably infinite dimension, $R=\mathrm{End}_K(V)$. Then $R\cong R^2$ as left $R$-modules, $V(R)\cong\mathbb N\cup\{\infty\}$ with $\infty+x=\infty$, and $K_0(R)=0$.

**Proof.** For a vector space $W$ of countable dimension let $H(W)=\mathrm{Hom}_K(W,V)$, a left $R$-module by composition. $H(W\oplus W')\cong H(W)\oplus H(W')$, $H(V)=R$, and $W\cong W'$ gives $H(W)\cong H(W')$.

1. $V\cong V\oplus V$, so $R\cong R^2$, hence $R\cong R^k$ for every $k\ge1$.
2. Let $P\in\mathbf P(R)$. It is a direct summand of some $R^k\cong R$, so $P\cong Re$ with $e\in R$ idempotent. Restriction to $eV$ is an isomorphism $Re\cong H(eV)$: an $f\in R$ lies in $Re$ iff $f=fe$, that is, iff $f$ vanishes on $(1-e)V$. Every subspace of $V$ is some $eV$. So $V(R)$ consists of the classes of $H(W)$ with $\dim W\in\mathbb N\cup\{\infty\}$, and $\langle H(W)\rangle+\langle H(W')\rangle=\langle H(W\oplus W')\rangle$ adds dimensions.
3. Different dimensions give different classes. An isomorphism $Rp\cong Rq$ is right multiplication by some $a\in pRq$, with inverse given by $b\in qRp$, $ab=p$, $ba=q$. Then $b$ and $a$ restrict to inverse isomorphisms $pV\rightleftarrows qV$, so $\dim pV=\dim qV$.
4. $P\oplus R\cong H(eV\oplus V)\cong H(V)=R$, because $eV\oplus V\cong V$. Hence $[P]=0$ for every $P$, and $K_0(R)=0$. ∎

*Why it matters here.* This is the example that shows the witness $k$ in DEF-003 is needed: $V(R)$ is not cancellative ($0+\infty=1+\infty$), and without $k$ the relation is not transitive. The map $V(R)\to K_0(R)$ is as far from injective as possible. It also shows that $R$ has no invariant basis number, so $[R]$ can be $0$.

## THM-026 — Filtered colimits, and which groups occur

**(a) Statement.** If $(R_i)$ is a filtered diagram of rings with colimit $R$, then $\mathrm{colim}\,K_0(R_i)\to K_0(R)$ is an isomorphism.

**Proof.** By DEF-001 and DEF-002, $V(R)$ is the set of idempotent matrices over $R$ modulo: $p\sim q$ iff there are $a\in pM_{k\times l}(R)q$ and $b\in qM_{l\times k}(R)p$ with $ab=p$, $ba=q$. (These are the isomorphisms $R^kp\cong R^lq$, written as right multiplications.)

*Surjective on $V$.* A matrix $p=p^2$ over $R$ has finitely many entries, which come from some $R_i$. The finitely many equations $p^2=p$ hold in the colimit, so they hold in some later $R_j$. *Injective on $V$.* If $p,q$ over $R_i$ become equivalent over $R$, the same argument lifts $a,b$ and the equations $pa=a=aq$, $qb=b=bp$, $ab=p$, $ba=q$ to some later $R_j$. So $\mathrm{colim}\,V(R_i)\cong V(R)$ as monoids. Group completion is a left adjoint (DEF-003, universal property), so it commutes with colimits. ∎

**(b) A ring with $K_0\cong\mathbb Q$.** Let $F$ be a field, $R_m=M_{m!}(F)$, and $R_m\to R_{m+1}$ the unital homomorphism $A\mapsto\mathrm{diag}(A,\dots,A)$ with $m+1$ blocks. By THM-004, $K_0(R_m)=\mathbb Zc_m$ with $c_m$ the class of the column module and $[R_m]=m!\,c_m$. The transition map sends $[R_m]$ to $[R_{m+1}]$, so $m!\,c_m\mapsto(m+1)!\,c_{m+1}$ and, $\mathbb Z$ being torsion-free, $c_m\mapsto(m+1)c_{m+1}$. Sending $c_m$ to $1/m!$ identifies the colimit with $\bigcup_m\frac1{m!}\mathbb Z=\mathbb Q$. By (a), $K_0(\mathrm{colim}\,R_m)\cong\mathbb Q$, with $[R]\mapsto1$. ∎

**(c) Commutative rings.** *If $R\ne0$ is commutative, then $\mathbb Z[R]$ is an infinite cyclic direct summand of $K_0(R)$.* Take a maximal ideal $\mathfrak m$. The composite $\mathbb Z\to K_0(R)\to K_0(R/\mathfrak m)\cong\mathbb Z$, $1\mapsto[R]\mapsto[R/\mathfrak m]\mapsto1$, is the identity (THM-005, THM-001). ∎

Hence no commutative ring has $K_0\cong\mathbb Q$ (a homomorphism $\mathbb Q\to\mathbb Z$ is $0$), and none has $K_0\cong\mathbb Z/n$ with $n\ge2$. The zero ring is the only commutative ring with $K_0=0$. *Delicate point.* Commutativity is used only to have a homomorphism to a field; by THM-025 the statement fails without it.

**(d) $\mathbb Z/n$ does occur without commutativity (cited).** For the graph with one node and $n+1$ loops, $n\ge1$, REF-013 (Theorem 3.5) identifies $V$ of its Leavitt path algebra with the graph monoid $\langle v\mid v=(n+1)v\rangle$, so $K_0\cong\mathbb Z/n$. This is the group $\mathrm{coker}(I-M^T)$ of THM-024 for the $1\times1$ matrix $M=(n+1)$.

## THM-027 — The tangent bundle of $S^2$

Write $x\in S^2\subset\mathbb R^3$ as a row vector, $C_{\mathbb R}=C(S^2;\mathbb R)$, $C_{\mathbb C}=C(S^2;\mathbb C)$, $T_x=\{v\in\mathbb R^3:v\cdot x=0\}$. **Cited inputs:** Swan's equivalence (THM-016; Swan's Theorem 2 covers real, complex and quaternionic bundles, and his Example 1 is the tangent bundle of $S^n$, search log entry 34), the hairy ball theorem (no nowhere zero section of $T$), and, for statement 3, that pullbacks of a vector bundle along homotopic maps from a compact Hausdorff space are isomorphic. The last two are standard, with no pinpoint recorded.

**Statement.**
1. $\Gamma(T)$ is a stably free $C_{\mathbb R}$-module that is not free.
2. $J_x(v)=x\times v$ makes $T$ a complex line bundle $L$; $\Gamma(L)$ is a projective $C_{\mathbb C}$-module that is **not** stably free.
3. The complexification $\Gamma(T)\otimes_{\mathbb R}\mathbb C=\Gamma(T\otimes_{\mathbb R}\mathbb C)$ is a **free** $C_{\mathbb C}$-module of rank 2.

**Proof.**
1. $v\mapsto(v-(v\cdot x)x,\;v\cdot x)$ gives $C_{\mathbb R}^3\cong\Gamma(T)\oplus C_{\mathbb R}$. If $\Gamma(T)$ were free, its rank would be 2 (evaluate at a point) and a basis element would be a nowhere zero section of $T$.
2. For $v\perp x$, $x\times(x\times v)=-v$, so $J^2=-1$. If $L\oplus\varepsilon^{n}\cong\varepsilon^{n+1}$, taking the highest exterior power gives $L\cong\Lambda^{n+1}(L\oplus\varepsilon^n)\cong\varepsilon^1$, and $L$ would have a nowhere zero section, which is one of $T$.
3. $T_x\otimes\mathbb C$ is the orthogonal complement of $x$ in $\mathbb C^3$ for the hermitian product. So $T\otimes\mathbb C$ is the restriction to $S^2$ of the bundle $E_z=z^\perp$ on the unit sphere $S^5\subset\mathbb C^3$. $S^2$ misses the point $(i,0,0)$, so it lies in $S^5\setminus\{\mathrm{pt}\}$, which is contractible; bundles on a compact space pulled back along a null-homotopic map are trivial. ∎

*Consequences.* In $K_0(C_{\mathbb R})$, $[\Gamma(T)]=2[C_{\mathbb R}]$ (LEM-001), although $\Gamma(T)\not\cong C_{\mathbb R}^2$: a cancellation failure over a **commutative** ring. In $K_0(C_{\mathbb C})$, $[\Gamma(L)]\ne[C_{\mathbb C}]$, which is consistent with $\tilde K^0(S^2)\cong\mathbb Z$ (THM-018).

*Delicate point.* "The tangent bundle is stably free, not free" is true only with real functions. Over $C_{\mathbb C}$ it fails under both readings: (2) is not stably free, (3) is free.

*Idempotents* (row vectors, conventions). With $v\,X=x\times v$, $p=I-x^{T}x$ gives $\Gamma(T)=C_{\mathbb R}^3p$; $q_\pm=\frac12(p\mp iX)$ are idempotents with $q_++q_-=p$, and $C_{\mathbb C}^3q_+$ is the $+i$-eigenbundle of $J$ on $T\otimes\mathbb C$, isomorphic to $L$. EXP-007 checks these identities exactly at rational points.

## THM-028 — The centre of $E(R)$ and $K_2(\mathbb F_q)$

**(a) Statement.** For every ring $R$, the centre of $E(R)=\bigcup_nE_n(R)$ is trivial.

**Proof.** Let $A\in E(R)$ be central. Choose $n$ with $A\in E_{n-1}(R)$, seen in $GL_n(R)$, so that the last row of $A$ is that of $I$. For $i<n$, $A$ commutes with $I+E_{in}$, so $AE_{in}=E_{in}A$. The left side has the $i$-th column of $A$ as its last column and zeros elsewhere. The right side has the last row of $A$ as its $i$-th row, so it is $E_{in}$. Hence the $i$-th column of $A$ is that of $I$ for every $i<n$, and $A=I$. ∎

**(b) Statement.** $K_2(\mathbb F_q)=0$. This is the case $i=1$ of the even part of THM-015, with a direct proof from a smaller input.

**Cited input (Matsumoto).** For a field $F$, $K_2(F)\cong F^\times\otimes_{\mathbb Z}F^\times/\langle a\otimes(1-a):a\ne0,1\rangle$. Write $\{a,b\}$ for the class of $a\otimes b$, multiplicatively. The theorem is standard (Weibel III; the number was not found, search log entry 8); its proof was not read.

**Proof.**
1. $\{a,-a\}=1$. For $a=1$ this is clear. For $a\ne1$, $-a=(1-a)/(1-a^{-1})$, so $\{a,-a\}=\{a,1-a\}\{a,1-a^{-1}\}^{-1}=\{a^{-1},1-a^{-1}\}=1$.
2. $\{a,b\}\{b,a\}=1$: expand $1=\{ab,-ab\}=\{a,-a\}\{a,b\}\{b,a\}\{b,-b\}$.
3. Let $g$ generate $\mathbb F_q^\times$. The group is generated by $s=\{g,g\}$, and $s^2=1$ by step 2, $s^{q-1}=1$.
4. If $q$ is even, $q-1$ is odd and $s=1$.
5. If $q$ is odd, there is a non-square $u$ with $1-u$ a non-square. Otherwise $u\mapsto1-u$ would inject the $\frac{q-1}2$ non-squares into the squares different from $0$ and $1$, and there are only $\frac{q-1}2-1$ of these. Then $u=g^i$, $1-u=g^j$ with $i,j$ odd, and $1=\{u,1-u\}=s^{ij}=s$. ∎

EXP-007 recomputes the quotient for the primes $q\le200$ from discrete logarithms: it is cyclic of order $\gcd(q-1,\ \log u\cdot\log(1-u)\ (u\ne0,1))$, and this is $1$ every time.
