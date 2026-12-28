# THM-029, THM-030 — $K_1$ of the dual numbers, and finite generation

**Question.** Bass's conjecture: if $R$ is a *regular* ring, finitely generated as a $\mathbb Z$-algebra, then every $K_n(R)$ is a finitely generated abelian group. It is open in general and is neither proved nor tested here. This note answers two smaller questions, in degree 1 only: what can go wrong when "regular" is dropped, and what has to be excluded when a $K$-group is a finite group plus a divisible one.

| Id | Statement | Kind | Proof | Review |
|---|---|---|---|---|
| LEM-011 | $F$ finite, $D$ torsion-free divisible: $F\oplus D$ is f.g. iff $D=0$, although $F\oplus D$ and $F$ have the same quotient modulo every $m\ge1$ | known result | complete | AI review (review 8) |
| THM-029 | $K_1(S[\varepsilon])\cong K_1(S)\oplus S$ for $S$ commutative | known result | complete | AI review (review 8) |
| THM-030 | three f.g. non-reduced rings whose $K_1$ has infinite rank, infinite torsion, unbounded denominators | deduction | complete | AI review (review 8) |

Conventions: `00-conventions.md`, DEF-006 ($K_1(R)=GL(R)^{\mathrm{ab}}$). Rings have $1$; $S$ is commutative, $S[\varepsilon]=S[x]/(x^2)$. $K_1$ is written multiplicatively, $S$ additively.

**Sources.** Weibel III Lemma 2.4 ($K_1(R,I)=1+I$ for $R$ commutative and $I$ a radical ideal) and Ex. 2.7 (splitting of $K_1$ for a split quotient) contain THM-029; the proof below is direct and uses neither. Search log entry 23. In Lean, Tau Ceti already has the relative statement $K_1(R,I)\cong1+I$ for $I$ in the Jacobson radical, from which THM-029 follows by the splitting (search log entry 27, a correction of entry 24).

**Formalization.** `KTheoryLab/DualNumbers.lean` (functoriality of $K_1$, THM-029) and `KTheoryLab/FiniteGeneration.lean` (LEM-011, THM-030). In Lean, "torsion-free" is Mathlib's `HasUniqueDiv`: multiplication by every $m\ge1$ is injective, the same thing for abelian groups.

## LEM-011

**Proof.** If $D=0$, $F\oplus D$ is finite. Conversely, if $F\oplus D$ is finitely generated, so is its quotient $D$; being torsion-free, $D\cong\mathbb Z^r$. If $r\ge1$, a basis element is not divisible by $2$, a contradiction. For the last claim, $(f,d)\in m(F\oplus D)$ iff $f\in mF$, because $mD=D$. ∎

*Use.* When a $K$-group is known to be (finite) $\oplus$ (uniquely divisible), finite generation is exactly the vanishing of the divisible part, and no computation modulo $m$ can detect it. The hypothesis on the shape of the $K$-group is an input; it is not proved here for any $K_n$.

## THM-029

**Statement.** Let $S$ be commutative. The map
$$K_1(S[\varepsilon])\to K_1(S)\times S,\qquad x\mapsto\bigl(x|_{\varepsilon=0},\ \operatorname{dlog}\det x\bigr),\qquad \operatorname{dlog}(a+b\varepsilon)=b/a,$$
is an isomorphism, with inverse $(y,s)\mapsto \iota_*(y)\,[1+s\varepsilon]$, $\iota:S\to S[\varepsilon]$ the inclusion.

**Proof.**
1. $\operatorname{dlog}:S[\varepsilon]^\times\to S$ is a homomorphism: $(a+b\varepsilon)(a'+b'\varepsilon)=aa'+(ab'+ba')\varepsilon$, and $(ab'+ba')/aa'=b'/a'+b/a$. It sends $1+s\varepsilon$ to $s$ and $S^\times$ to $0$.
2. For $M\in M_n(S)$ let $u(M)=I+\varepsilon M$. Since $\varepsilon^2=0$, $u(M)u(N)=u(M+N)$, so $M\mapsto[u(M)]$ is a homomorphism $M_n(S)\to K_1(S[\varepsilon])$. On $cE_{ij}$ with $i\ne j$ it is $[e_{ij}(c\varepsilon)]=1$ (LEM-003). On $cE_{ii}$ it is the class of a diagonal matrix with one entry $1+c\varepsilon$ and the others $1$, that is, $[1+c\varepsilon]$. The homomorphism $M\mapsto[1+\varepsilon\operatorname{tr}M]$ has the same values on these generators, so $[I+\varepsilon M]=[1+\varepsilon\operatorname{tr}M]$ for all $M$.
3. Let $x=[A]$ with $x|_{\varepsilon=0}=1$ in $K_1(S)$, and let $A_0=A|_{\varepsilon=0}$, seen in $GL_n(S[\varepsilon])$. Then $[A_0]=\iota_*(x|_{\varepsilon=0})=1$, and $AA_0^{-1}$ is $I$ modulo $\varepsilon$, so it is $u(M)$ for some $M$. By step 2, $x=[1+s\varepsilon]$ with $s=\operatorname{tr}M$.
4. For any $x$, apply step 3 to $x\cdot\iota_*(x|_{\varepsilon=0})^{-1}$: $x=\iota_*(x|_{\varepsilon=0})\,[1+s\varepsilon]$. Applying $\operatorname{dlog}\det$ and step 1, $s=\operatorname{dlog}\det x$. This is one composition; the other is immediate from step 1. ∎

*Delicate points.* In step 3 the matrix $A_0$ need not be $I$: only its class is trivial. Commutativity is used for $\det$ and for the class of a diagonal matrix; for noncommutative $S$ the second factor would have to be replaced by a quotient of $S$ (not treated here).

## THM-030

**Statement.** The following rings $R$ are finitely generated over $\mathbb Z$ and not reduced, hence not regular, and $K_1(R)$ is not finitely generated:

| $R$ | direct factor of $K_1(R)$ | what fails |
|---|---|---|
| $\mathbb Z[x][\varepsilon]$ | $\mathbb Z[x]\cong\bigoplus_{\mathbb N}\mathbb Z$ | the rank is infinite |
| $\mathbb F_p[x][\varepsilon]$ | $\mathbb F_p[x]\cong\bigoplus_{\mathbb N}\mathbb Z/p$ | the torsion is infinite |
| $\mathbb Z[\tfrac12][\varepsilon]$ | $\mathbb Z[\tfrac12]$ | the denominators are unbounded: this factor has rank 1 and no torsion |

**Proof.** By THM-029 the additive group $S$ is a direct factor, so a quotient, of $K_1(S[\varepsilon])$, and quotients of finitely generated groups are finitely generated. $\mathbb Z[x]$ and $\mathbb F_p[x]$ are not finitely generated groups: finitely many polynomials have bounded degree. $\mathbb Z[\frac12]$ is torsion-free, nonzero and $2$-divisible, so it is not finitely generated by the argument of LEM-011. Finally $\varepsilon\ne0$ and $\varepsilon^2=0$, and a regular commutative ring is reduced (below). ∎

**Regular rings are reduced.** Being reduced is local, so it is enough that a regular local ring $(R,\mathfrak m)$ is a domain. Induction on $d=\dim R$. If $d=0$, $\mathfrak m=0$. If $d\ge1$, prime avoidance gives $x\in\mathfrak m$ outside $\mathfrak m^2$ and outside the minimal primes. Then $\mathfrak m/(x)$ needs $d-1$ generators and $\dim R/(x)\ge d-1$, so $R/(x)$ is regular of dimension $d-1$, a domain by induction, and $(x)$ is prime. Let $P\subseteq(x)$ be a minimal prime. If $xr\in P$ then $r\in P$, as $x\notin P$; so $P=xP$, and $P=0$ by Nakayama. ∎ (Classical; also in Tau Ceti.)

*What it says and does not say.* The three failures are independent ways of not being finitely generated, and each one occurs already in $K_1$ of a finitely generated commutative ring. So regularity cannot be removed from the conjecture, even in degree 1. Nothing follows about regular rings. "Regular implies reduced" is in `KTheoryLab/Regular.lean` (`isReduced_of_isRegularRing`, `dual_not_isRegularRing`), with Mathlib's definition: noetherian, and every localization at a prime is a regular local ring.
