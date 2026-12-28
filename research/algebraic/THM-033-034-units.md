# THM-033, THM-034 — units of finitely generated commutative rings, and $K_1$

**Question.** THM-032 reduces the finite generation of $K_1(R)$, $R$ commutative noetherian, to the reduced ring $R/\mathrm{nil}(R)$ and the additive group of the nilradical. What remains for reduced rings? For $R$ commutative, $K_1(R)\cong R^\times\times SK_1(R)$ with $SK_1(R)=\ker\det$. This note settles the factor $R^\times$.

| Id | Statement | Kind | Proof | Review |
|---|---|---|---|---|
| THM-033 | $R$ reduced commutative, f.g. as a ring: $R^\times$ is a f.g. group | known result | complete | AI review (review 8) |
| THM-034 | $R$ commutative, f.g. as a ring: $R^\times$ is f.g. iff $(\mathrm{nil}(R),+)$ is; $K_1(R)$ is f.g. iff $SK_1(R)$ and $(\mathrm{nil}(R),+)$ are | deduction | complete | AI review (review 8) |

"f.g. as a ring" means finitely generated as a $\mathbb Z$-algebra; "f.g. group" means finitely generated abelian group.

**Sources.** THM-033 for domains is a theorem of Roquette (REF-017; statement taken from REF-018, the paper itself was not read). The proof below was written for this repository so that it uses only what Mathlib has; it is not claimed to be new. Tau Ceti (REF-011) has the $S$-unit theorem for number fields and for function fields of one variable over a finite field, which are the cases of dimension 1; the general statement was not found there, in Mathlib or in quillen-k-theory by text search. Search log entries 28 and 29.

**Formalization.** `KTheoryLab/Units.lean`.

## Three lemmas

**Lemma A (finitely many valuations).** Let $D$ be a Dedekind domain, $K$ a finite extension of $\operatorname{Frac}(D)$, $0\ne g\in D$. There is a homomorphism $f:K^\times\to\mathbb Z^r$ such that every $u\in\ker f$ which is integral over $D[1/g]$ is integral over $D$.

*Proof.* Let $L\subseteq K$ be the separable closure of $\operatorname{Frac}(D)$ in $K$; there is a power $q$ of the characteristic exponent with $a^q\in L$ for all $a\in K$. The integral closure $C$ of $D$ in $L$ is a Dedekind domain (separability is used here). Let $v_1,\dots,v_r$ be the finitely many primes of $C$ that contain $g$ and $f(u)=(v_i(u^q))_i$. If $f(u)=0$ and $g^Nu$ is integral over $D$, then $v(u^q)\ge0$ at each $v_i$ by hypothesis, and at any other $v$ because $(g^Nu)^q\in C$ and $v(g)=0$. So $u^q\in C$, and $u$ is integral over $D$. ∎

**Lemma B (constants).** Let $k\subseteq K$ be fields and $0\ne x\in K$. If $u\in K$ is integral over $k[x]$ and over $k[x^{-1}]$, then $u$ is algebraic over $k$.

*Proof.* Suppose not. Then $u^{-1}$ is not a unit of $k[u^{-1}]$, so there is a valuation ring $V$ of $K$ containing $k[u^{-1}]$ in which $u^{-1}$ is not a unit; so $u\notin V$. But $V$ contains $x$ or $x^{-1}$, hence $k[x]$ or $k[x^{-1}]$, and $V$ is integrally closed, so $u\in V$. ∎

**Lemma C (specialization).** Let $A\subseteq B$ be domains, $B$ of finite type over $A$. There are a domain $C\supseteq A$, of finite type and *algebraic* over $A$, and a homomorphism of $A$-algebras $\varphi:B\to C$. If $b\in B$ is algebraic over $A$ and $\varphi(b)=1$, then $b=1$.

*Proof.* Let $k=\operatorname{Frac}(A)$ and $S=k\cdot B\subseteq\operatorname{Frac}(B)$, a $k$-algebra of finite type. For a maximal ideal $\mathfrak m$ of $S$, $S/\mathfrak m$ is finite over $k$ (Zariski's lemma); let $C$ be the image of $B$ in it. If $b\ne1$, the element $b-1\neq0$ of the domain $B$ is algebraic over $A$, so it divides some $0\ne a\in A$; then $\varphi(b-1)=0$ gives $a=0$ in $C$, a contradiction. ∎

## THM-033

Say that a domain $A$ has property $U$ if $B^\times$ is f.g. for every domain $B\supseteq A$ of finite type and algebraic over $A$.

**Step 1. $\mathbb Z$ and $\mathbb F_p$ have $U$.** Over $\mathbb F_p$, $B$ is a finite field. Over $\mathbb Z$, $K=\operatorname{Frac}(B)$ is a number field and $B$ is integral over $\mathbb Z[1/g]$ for some $g\ne0$ (a common denominator of the generators). Take $f$ from Lemma A with $D=\mathbb Z$. If $u\in B^\times$ and $f(u)=0$, then $u$ and $u^{-1}$ are integral over $\mathbb Z$, so $u\in\mathcal O_K^\times$, which is f.g. by Dirichlet's unit theorem. So $B^\times$ is an extension of f.g. groups.

**Step 2. If $A$ has $U$, so does $A[X]$.** Let $B\supseteq A[X]$ be a domain of finite type and algebraic over $A[X]$; $k=\operatorname{Frac}(A)$, $K=\operatorname{Frac}(B)$, $x\in K$ the image of $X$. $B$ is integral over $A[X][1/g]$ for some $g\ne0$.
- Lemma A with $D=k[x]$ and $g$ gives $f_1$: if $u\in B^\times$ and $f_1(u)=0$, then $u$ is integral over $k[x]$.
- Lemma A with $D=k[x^{-1}]$ and $x^{-1}$ in the place of $g$ gives $f_2$. An element integral over $k[x]$ is integral over $k[x^{-1}][1/x^{-1}]\ni x$. So if also $f_2(u)=0$, $u$ is integral over $k[x^{-1}]$.
- By Lemma B, a unit $u$ with $f_1(u)=f_2(u)=0$ is algebraic over $k$, hence over $A$. By Lemma C, $\varphi$ is injective on the group of these units, with values in $C^\times$, which is f.g. because $A$ has $U$.

So $B^\times$ is an extension of a subgroup of $\mathbb Z^{r}$ by a subgroup of a f.g. abelian group.

**Step 3. Domains.** Let $A$ have $U$ and $B=A[y_1,\dots,y_n]$ be a domain. Induction on $n$; $n=0$ is clear. If $y_1$ is transcendental over $A$, $A[y_1]\cong A[X]$ has $U$ by Step 2. If it is algebraic, $A[y_1]$ has $U$ because "of finite type and algebraic" is transitive. So $A[y_1]$ has $U$ and $B$ needs $n-1$ generators over it. Starting from the image of $\mathbb Z$ in $B$, every domain f.g. as a ring has f.g. units.

**Step 4. Reduced rings.** $R$ is noetherian, so it has finitely many minimal primes $\mathfrak p_i$, and $\bigcap\mathfrak p_i=0$. So $R^\times$ is a subgroup of $\prod(R/\mathfrak p_i)^\times$, which is f.g. by Step 3. ∎

*Delicate points.* (i) $k$ need not be perfect, so $K/k(x)$ can be inseparable; this is why Lemma A passes to $u^q$. (ii) In Step 2 the kernel of $(f_1,f_2)$ consists of units of $B$ algebraic over $A$, and these need not lie in $A$: Lemma C moves them to a ring for which $U$ is known, without enlarging $A$.

## THM-034

$R$ is noetherian, so $N=\mathrm{nil}(R)$ is nilpotent, and $1\to1+N\to R^\times\to(R/N)^\times$ is exact. $(R/N)^\times$ is f.g. by THM-033, so $R^\times$ is f.g. iff $1+N$ is, iff $(N,+)$ is (THM-032 (a)). The determinant $K_1(R)\to R^\times$ is split surjective with kernel $SK_1(R)$, so $K_1(R)$ is f.g. iff $SK_1(R)$ and $R^\times$ are. ∎

**What it says and does not say.** In degree 1 and for commutative rings f.g. over $\mathbb Z$, only two things can fail: the nilradical, which is elementary, and $SK_1$. Nothing is proved here about $SK_1(R)$ for reduced or regular $R$; that is the part of Bass's question in degree 1 that this leaves open in this repository. Nothing is claimed for $K_n$, $n\ge2$.

## Check of THM-029 to THM-032 on finite rings

`computations/review_k1/k1.g` (GAP) computes $GL_n(R)^{\mathrm{ab}}$ from generators, for ten finite commutative rings ($\mathbb Z/4$, $\mathbb Z/8$, $\mathbb Z/9$, $\mathbb Z/12$, $\mathbb F_q[\varepsilon]$ for $q=2,3,5$, $\mathbb F_2[x]/x^3$, $\mathbb F_3[x]/x^3$, $\mathbb F_2[x,y]/(x,y)^2$), with $n=3$ when $2$ is not a unit and $n=2$ otherwise, and compares it with $R^\times$. THM-031, with $K_1$ of a finite product of fields, predicts $K_1(R)\cong R^\times$ for them. All ten agree (`results.txt`). This compares the group at a finite level $n$ with the stable prediction; it is a check, not a proof.
