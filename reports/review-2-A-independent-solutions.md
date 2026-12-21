# Independent solutions (written before reading the repository text)

Conventions: rings associative and unital, not necessarily commutative; modules are unital **left** modules; $\mathcal P(R)$ = f.g. projective left $R$-modules; $V(R)$ = isomorphism classes with $\oplus$; $K_0(R)=V(R)^{\mathrm{gp}}$. We use the universal property: every monoid hom $V(R)\to A$ into an abelian group factors uniquely through $V(R)\to K_0(R)$. In particular two group homs out of $K_0(R)$ agreeing on all $[P]$ are equal, since the $[P]$ generate $K_0(R)$.

**Lemma 0.** A functor $F:\mathcal P(R)\to\mathcal P(S)$ that preserves isomorphisms and finite direct sums (up to iso) induces a monoid hom $V(R)\to V(S)$, hence a group hom $K_0(R)\to K_0(S)$. An additive functor on module categories preserves finite direct sums.

---

## THM-005 (functoriality)

Let $\varphi:R\to S$ be a ring hom. Make $S$ an $(S,R)$-bimodule: $s'\cdot s\cdot r := s's\varphi(r)$. For a left $R$-module $P$, $S\otimes_R P$ is a left $S$-module via the left factor. $P\mapsto S\otimes_R P$ is an additive functor $R\text{-Mod}\to S\text{-Mod}$.

*Preserves $\mathcal P$.* $S\otimes_R R\cong S$ via $s\otimes r\mapsto s\varphi(r)$ (inverse $s\mapsto s\otimes1$), an iso of left $S$-modules. Hence $S\otimes_R R^n\cong S^n$. If $P\oplus Q\cong R^n$ then $(S\otimes_RP)\oplus(S\otimes_RQ)\cong S^n$, so $S\otimes_RP\in\mathcal P(S)$.

By Lemma 0 we get $\varphi_*:K_0(R)\to K_0(S)$, $[P]\mapsto[S\otimes_RP]$, $\varphi_*[R]=[S]$.

*Functoriality.* $(\mathrm{id}_R)_*=\mathrm{id}$ because $R\otimes_RP\cong P$ naturally. For $\psi:S\to T$: $T\otimes_S(S\otimes_RP)\cong(T\otimes_SS)\otimes_RP$ (associativity), and $T\otimes_SS\cong T$ as $(T,R)$-bimodules via $t\otimes s\mapsto t\psi(s)$, where $T$ is a right $R$-module through $\psi\varphi$: indeed $(t\otimes s)r=t\otimes s\varphi(r)\mapsto t\psi(s)\psi(\varphi(r))$. Hence $\psi_*\varphi_*[P]=(\psi\varphi)_*[P]$ for all $P$; by uniqueness in the universal property $\psi_*\varphi_*=(\psi\varphi)_*$. $\square$

---

## THM-006 (products)

$R=R_1\times R_2$, $e_1=(1,0)$, $e_2=(0,1)$: central orthogonal idempotents with $e_1+e_2=1$; $\pi_i:R\to R_i$ projections, $\pi_i$ identifies $R_i\cong Re_i$ and $R_i\cong R/Re_j$ ($j\ne i$).

*Step 1: $R_i\otimes_R M\cong e_iM$.* $R_i\otimes_RM\cong (R/Re_j)\otimes_RM\cong M/e_jM$, and $M=e_1M\oplus e_2M$ (as $R$-modules, using centrality), so $M/e_jM\cong e_iM$, with $R_i$ acting on $e_iM$ by $(r_1,r_2)$-components. Hence $\pi_{i*}[P]=[e_iP]$.

*Step 2: inverse.* For $P_i\in\mathcal P(R_i)$, regard $P_1$ as the $R$-module $P_1\times0$ ($R$ acting through $\pi_1$). It is f.g. projective over $R$: if $P_1\oplus Q_1\cong R_1^n$, then $(P_1\times0)\oplus(Q_1\times0)\oplus(0\times R_2^n)\cong R^n$. This gives monoid homs $V(R_i)\to V(R)$, hence $\iota:K_0(R_1)\oplus K_0(R_2)\to K_0(R)$, $([P_1],[P_2])\mapsto[P_1\times0]+[0\times P_2]=[P_1\times P_2]$.

*Step 3: inverse compositions.* $(\pi_{1*},\pi_{2*})\iota([P_1],[P_2])=([e_1(P_1\times P_2)],[e_2(P_1\times P_2)])=([P_1],[P_2])$. Conversely, for $P\in\mathcal P(R)$, $P=e_1P\oplus e_2P\cong (e_1P)\times(e_2P)$, so $\iota(\pi_{1*},\pi_{2*})[P]=[P]$. Both compositions are group homs that are the identity on generators, hence identities. $\square$

---

## THM-007 (Morita invariance for $M_n(R)$), $R$ arbitrary

Let $S=M_n(R)$, $E_{ij}$ matrix units, $rE_{ij}$ = matrix with $r$ in position $(i,j)$. Rules: $E_{ij}E_{kl}=\delta_{jk}E_{il}$, $(rE_{ij})(sE_{kl})=\delta_{jk}\,rs\,E_{il}$.

**$F$.** For $P\in R$-Mod, $F(P)=P^n$ (columns), $(a\cdot x)_i=\sum_ja_{ij}x_j$. This is a left $S$-module: $((ab)x)_i=\sum_k\sum_j a_{ij}b_{jk}x_k=(a(bx))_i$ (uses only that $P$ is a left $R$-module). On maps $F(f)=f^{\oplus n}$, $S$-linear since $f$ is $R$-linear.

**$G$.** For $M\in S$-Mod, $G(M)=E_{11}M$ with $r\cdot m:=(rE_{11})m$. Closed: $(rE_{11})E_{11}m=E_{11}(rE_{11})m\in E_{11}M$. Unital: $1\cdot E_{11}m=E_{11}E_{11}m=E_{11}m$. Associative: $(rE_{11})(sE_{11})=(rs)E_{11}$. On maps $G(g)=g|_{E_{11}M}$.

**$GF\cong\mathrm{id}$.** $E_{11}P^n=\{(x,0,\dots,0)^T\}$, and $rE_{11}(x,0,\dots,0)^T=(rx,0,\dots,0)^T$; so $x\mapsto(x,0,\dots,0)^T$ is a natural $R$-iso $P\to GF(P)$.

**$FG\cong\mathrm{id}$.** Define $\theta_M:(E_{11}M)^n\to M$, $\theta(x_1,\dots,x_n)^T=\sum_iE_{i1}x_i$, and $\psi_M:M\to(E_{11}M)^n$, $\psi(m)=(E_{11}m,E_{12}m,\dots,E_{1n}m)^T$ (note $E_{1k}m=E_{11}E_{1k}m\in E_{11}M$).
- $\theta\psi(m)=\sum_iE_{i1}E_{1i}m=\sum_iE_{ii}m=m$.
- $\psi\theta(x)_k=E_{1k}\sum_iE_{i1}x_i=E_{11}x_k=x_k$.
- $S$-linearity of $\theta$: for $a=\sum a_{ij}E_{ij}$, $(a\cdot x)_i=\sum_j(a_{ij}E_{11})x_j$, so
 $\theta(ax)=\sum_{i,j}E_{i1}(a_{ij}E_{11})x_j=\sum_{i,j}(a_{ij}E_{i1})x_j$, while
 $a\,\theta(x)=\sum_j aE_{j1}x_j=\sum_j\big(\sum_i a_{ij}E_{i1}\big)x_j$. Equal. ($aE_{j1}$ = matrix whose first column is column $j$ of $a$.)
- Naturality is clear.

**Projectives.** $F(R)=R^n$ (columns) $\cong SE_{11}$, and $S=\bigoplus_jSE_{jj}$ with $SE_{jj}\cong SE_{11}$ (right multiplication by $E_{j1}$, inverse by $E_{1j}$). So $F(R^m)\cong(SE_{11})^m$ is a summand of $S^m$, and since $F$ is additive, $F(\mathcal P(R))\subseteq\mathcal P(S)$. $G(S)=E_{11}S$ = first row $\cong R^n$ as left $R$-module (since $(rE_{11})\cdot$row $= r\cdot$row); so $G(\mathcal P(S))\subseteq\mathcal P(R)$. Thus $F,G$ restrict to inverse equivalences $\mathcal P(R)\simeq\mathcal P(S)$ preserving $\oplus$, giving $V(R)\cong V(S)$ and $K_0(R)\cong K_0(S)$, with $G_*[S]=[R^n]=n[R]$ (equivalently $F_*[R]=[SE_{11}]$ and $n[SE_{11}]=[S]$).

**The diagonal map.** $\iota:R\to S$, $r\mapsto rI_n$. Then $G(S\otimes_RP)=E_{11}(S\otimes_RP)\cong(E_{11}S)\otimes_RP$, because left multiplication by $E_{11}$ is right-$R$-linear on $S$ (right action via $\iota$), so $S=E_{11}S\oplus(1-E_{11})S$ as right $R$-modules and $\otimes$ commutes with $\oplus$. Now $E_{11}S$ = rows $(a_1,\dots,a_n)$, left $R$-action $r\cdot a=(ra_j)$ (via $rE_{11}$), right action $a\cdot r=a\,(rI_n)=(a_jr)$. So $E_{11}S\cong R^n$ as $(R,R)$-bimodules, and $(E_{11}S)\otimes_RP\cong P^n$ via $a\otimes x\mapsto(a_jx)_j$ (balanced: $(a r)\otimes x$ and $a\otimes rx$ both go to $(a_jrx)_j$; left $R$-linear; inverse $(x_j)\mapsto\sum_je_j\otimes x_j$). Hence $G_*\iota_*[P]=[P^n]=n[P]$ for every $P\in\mathcal P(R)$; as $G_*\iota_*$ and $n\cdot\mathrm{id}$ are group homs agreeing on generators, $G_*\circ\iota_*=n\cdot\mathrm{id}_{K_0(R)}$ on all of $K_0(R)$. No commutativity used. $\square$

---

## THM-008 (local rings)

$R$ has a unique maximal left ideal $\mathfrak m$.

*(a) $\mathfrak m=J(R)$ is two-sided and $R\setminus\mathfrak m=R^\times$.* $J(R)$ = intersection of maximal left ideals = $\mathfrak m$; $J(R)$ is two-sided (it is the intersection of annihilators of simple left modules). If $x\notin\mathfrak m$ then $Rx=R$ (else $Rx$ lies in a maximal left ideal, i.e. in $\mathfrak m$), so $yx=1$. If $y\in\mathfrak m$ then $1=yx\in\mathfrak m$ (two-sided), impossible; so $y\notin\mathfrak m$ and likewise $zy=1$; then $z=z(yx)=x$, so $xy=1$: $x$ is a unit. Hence $D:=R/\mathfrak m$ is a **division ring** (not necessarily a field).

*(b) Nakayama.* If $M$ f.g. and $N+\mathfrak mM=M$ then $N=M$ (uses $\mathfrak m=J(R)$, $M$ f.g.).

*(c) Freeness.* Let $P\in\mathcal P(R)$. $P/\mathfrak mP$ is a left $D$-vector space (needs $\mathfrak m$ two-sided), f.g., so of finite dimension $n$. Lift a basis to $x_1,\dots,x_n\in P$, $f:R^n\to P$, $e_i\mapsto x_i$. Then $f(R^n)+\mathfrak mP=P$, so $f$ is onto by (b). $P$ projective $\Rightarrow$ $R^n\cong P\oplus K$, $K=\ker f$ f.g. (a quotient of $R^n$). Reducing mod $\mathfrak m$: $D^n\cong P/\mathfrak mP\oplus K/\mathfrak mK$, so $\dim_DK/\mathfrak mK=0$ (dimension over a division ring is well defined), i.e. $K=\mathfrak mK$, so $K=0$ by Nakayama. Thus $P\cong R^n$.

*(d) Unique rank.* $R^n\cong R^m\Rightarrow D\otimes_RR^n\cong D\otimes_RR^m$, i.e. $D^n\cong D^m$ as left $D$-spaces $\Rightarrow n=m$.

*(e)* rank: $V(R)\to\mathbb N$ is a monoid iso (additive, bijective), so $K_0(R)\cong\mathbb Z$, $[P]\mapsto\operatorname{rank}P$. $\square$

---

## THM-009 (PIDs)

$R$ a PID (commutative domain, $R\neq0$, all ideals principal).

*(a) Submodules of $R^n$ are free of rank $\le n$.* Induction on $n$. $n=0$ trivial. For $N\subseteq R^n$, let $p:R^n\to R$ be the last coordinate; $p(N)=(a)$ is principal. If $a=0$, $N\subseteq R^{n-1}$. Otherwise $p(N)\cong R$ (domain), free, so $N\cong (N\cap R^{n-1})\oplus R$, and $N\cap R^{n-1}$ is free of rank $\le n-1$ by induction.

*(b)* $P\in\mathcal P(R)$ is a submodule (summand) of some $R^n$, hence free of finite rank.

*(c) IBN.* $R^n\cong R^m\Rightarrow K^n\cong K^m$ with $K=\operatorname{Frac}R$ ($K\otimes_R-$), so $n=m$.

*(d)* $V(R)\cong\mathbb N$ via rank, $K_0(R)\cong\mathbb Z$. (Alternatively THM-009 follows from the general fact that commutative rings have IBN plus (a).) $\square$
