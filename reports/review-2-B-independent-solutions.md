# Independent solutions (written before reading the repository text)

**Conventions.** $R$ is a Dedekind domain in the sense: an integral domain, not a field, in which every nonzero ideal $I$ is *invertible*, i.e. $IJ=R$ for some $R$-submodule $J\subseteq K=\operatorname{Frac}R$. A *fractional ideal* is a nonzero $R$-submodule $M\subseteq K$ with $dM\subseteq R$ for some $d\in R\setminus\{0\}$. $\operatorname{Cl}(R)$ is the group of invertible fractional ideals modulo principal ones $xR$, $x\in K^\times$. $K_0(R)$ is the Grothendieck group of isomorphism classes of finitely generated projective modules under $\oplus$.

External inputs used: linear algebra over the field $K$ (dimension, determinants, Leibniz formula, $\det(gA)=\det g\det A$); exactness and additivity of $K\otimes_R-$ (localization at $(0)$); existence of maximal elements in nonempty sets of ideals of a noetherian ring (ACC + dependent choice). Nothing about integral closure, unique factorization in $R$, or exterior powers is used.

---

## S1. Invertible ideals; morphisms between fractional ideals

**S1.1 (the inverse is unique and equals $(R:I)$).** If $IJ=R$ with $J\subseteq K$, then $J=(R:I):=\{x\in K: xI\subseteq R\}$. Indeed $J\subseteq(R:I)$ by definition, and $(R:I)=(R:I)\,IJ\subseteq RJ=J$. Write $I^{-1}:=(R:I)$.

**S1.2 (invertible $\Rightarrow$ f.g. projective).** Let $M\subseteq K$ be an $R$-submodule with $MM^{-1}=R$. Write $1=\sum_{i=1}^n a_ib_i$ with $a_i\in M$, $b_i\in M^{-1}$. For $x\in M$: $x=\sum_i (xb_i)a_i$ with $xb_i\in R$. Hence $M=\sum Ra_i$ is f.g., and $\pi:R^n\to M$, $e_i\mapsto a_i$, has the $R$-linear section $s(x)=(xb_1,\dots,xb_n)$: $\pi s(x)=\sum xb_ia_i=x$. So $M$ is a direct summand of $R^n$, i.e. f.g. projective.

**S1.3 (fractional ideals are invertible).** If $M$ is a fractional ideal, $dM\subseteq R$ is a nonzero ideal, hence invertible, and $M\cdot d(dM)^{-1}=R$. Every nonzero f.g. submodule $M=\sum R\,(r_i/s_i)$ of $K$ is fractional ($d=\prod s_i$). In particular, in a Dedekind domain every nonzero ideal is f.g., so **$R$ is noetherian** (the zero ideal is trivially f.g.).

**S1.4 (Hom between submodules of $K$).** Let $R$ be any domain, $M,N\subseteq K$ submodules, $M\ne0$, $f:M\to N$ $R$-linear. Then there is a unique $\lambda\in K$ with $f(x)=\lambda x$ for all $x\in M$.
*Proof.* Let $a,b\in M\setminus\{0\}$, $a=r/s$, $b=t/u$ ($r,s,t,u\in R$, $s,u\ne0$). Then $sua=ru\in R$ and $sub=st\in R$, and the element $c:=ru\,b=st\,a=su\,ab$ lies in $M$ in two ways. So $ru\,f(b)=f(c)=st\,f(a)$; dividing by $su\neq0$ gives $a f(b)=b f(a)$, i.e. $f(a)/a=f(b)/b=:\lambda$, independent of $a$. Uniqueness is clear. $\square$
Consequences: $M\cong N$ iff $N=\lambda M$ for some $\lambda\in K^\times$; so $\operatorname{Cl}(R)$ = isomorphism classes of fractional ideals; and every fractional ideal is isomorphic to an integral ideal ($M\cong dM$).

## S2. Factorization; primes

**S2.1 (cancellation).** If $IJ=IJ'$ with $I$ invertible then $J=J'$ (multiply by $I^{-1}$). In particular for a maximal ideal $\mathfrak m$ and nonzero $I$, $I\mathfrak m\neq I$ (else $\mathfrak m=R$), and $\mathfrak m^{e}\ne\mathfrak m^{e+1}$.

**S2.2 (key step).** Let $0\ne I\subseteq \mathfrak m$, $\mathfrak m$ maximal. Then $J:=I\mathfrak m^{-1}$ is an ideal with $I\subsetneq J$ and $I=J\mathfrak m$.
*Proof.* $J\subseteq \mathfrak m\mathfrak m^{-1}=R$. Since $1\in\mathfrak m^{-1}$ (as $\mathfrak m\subseteq R$), $I\subseteq J$. If $J=I$ then by cancellation $\mathfrak m^{-1}=R$, so $\mathfrak m=\mathfrak m\mathfrak m^{-1}=R$, absurd. Finally $J\mathfrak m=I\mathfrak m^{-1}\mathfrak m=I$. $\square$

**S2.3 (factorization).** Every nonzero proper ideal $I$ is a finite product of maximal ideals.
*Proof (noetherian induction, using S1.3).* Let $\mathcal S$ be the set of nonzero proper ideals that are not such products. If $\mathcal S\neq\varnothing$ it has a maximal element $I$. $I$ is contained in some maximal ideal $\mathfrak m$ (again a maximal element of the nonempty set of proper ideals containing $I$), and $I\neq\mathfrak m$ since $\mathfrak m\notin\mathcal S$. Put $J=I\mathfrak m^{-1}\supsetneq I$. If $J=R$ then $I=J\mathfrak m=\mathfrak m$, excluded. So $J$ is nonzero proper and strictly larger than $I$, hence $J\notin\mathcal S$, $J=\mathfrak m_1\cdots\mathfrak m_k$ and $I=\mathfrak m_1\cdots\mathfrak m_k\mathfrak m$, contradiction. $\square$

**S2.4 (nonzero primes are maximal; uniqueness).** If $\mathfrak p\ne0$ is prime, $\mathfrak p=\mathfrak m_1\cdots\mathfrak m_k$, so $\mathfrak p\supseteq\mathfrak m_i$ for some $i$ and $\mathfrak p=\mathfrak m_i$. (Note $\mathfrak p\ne R$.) If $\mathfrak m_1\cdots\mathfrak m_k=\mathfrak n_1\cdots\mathfrak n_l$, then $\mathfrak m_1\supseteq\mathfrak n_j$ for some $j$, so $\mathfrak m_1=\mathfrak n_j$; cancel (S2.1) and induct. Moreover, the maximal ideals containing a nonzero proper $I=\prod\mathfrak m_i$ are exactly the $\mathfrak m_i$ (a maximal $\mathfrak n\supseteq\prod\mathfrak m_i$ contains some $\mathfrak m_i$). Uniqueness is not needed below; only this finiteness statement is.

**S2.5 (CRT idempotent-like elements).** Let $\mathfrak p_1,\dots,\mathfrak p_n$ be distinct maximal ideals. Then $\mathfrak p_i+\prod_{j\ne i}\mathfrak p_j=R$ (a maximal ideal containing the sum equals $\mathfrak p_i$ and contains some $\mathfrak p_j$, $j\neq i$, so $\mathfrak p_j=\mathfrak p_i$, absurd). Hence there are $e_i\in\prod_{j\neq i}\mathfrak p_j$ with $e_i\equiv 1\pmod{\mathfrak p_i}$.

## S3. Moving lemma

**Lemma.** For nonzero ideals $I,J$ there is $\alpha\in K^\times$ with $\alpha J\subseteq R$ and $\alpha J+I=R$.

*Proof.* If $I=R$, take $\alpha=1$. Otherwise let $\mathfrak p_1,\dots,\mathfrak p_n$ be the distinct maximal ideals containing $I$ (finitely many by S2.3–S2.4).
(a) Reduction. For $\alpha\in J^{-1}$ we have $\alpha J\subseteq R$, and $\alpha J\subseteq\mathfrak p_i\iff\alpha\in\mathfrak p_iJ^{-1}$ ($\Rightarrow$: $\alpha\in\alpha JJ^{-1}\subseteq \mathfrak p_iJ^{-1}$; $\Leftarrow$: $\alpha J\subseteq \mathfrak p_iJ^{-1}J=\mathfrak p_i$). If $\alpha J\not\subseteq\mathfrak p_i$ for all $i$, then $\alpha J+I=R$: otherwise $\alpha J+I$ lies in a maximal ideal containing $I$, i.e. some $\mathfrak p_i$.
(b) Choose $0\ne d\in J$; then $L:=dJ^{-1}\subseteq JJ^{-1}=R$ is a nonzero ideal. It suffices to find $\beta\in L$ with $\beta\notin\mathfrak p_iL$ for all $i$, and put $\alpha=\beta/d$ ($\alpha\in J^{-1}$, and $\alpha\in\mathfrak p_iJ^{-1}\iff\beta\in\mathfrak p_iL$).
(c) By cancellation $\mathfrak p_iL\neq L$; choose $x_i\in L\setminus\mathfrak p_iL$. With $e_i$ from S2.5 put $\beta=\sum_j e_jx_j\in L$. For $j\neq i$, $e_j\in\mathfrak p_i$, so $e_jx_j\in\mathfrak p_iL$; and $e_ix_i-x_i=(e_i-1)x_i\in\mathfrak p_iL$. Hence $\beta\equiv x_i\not\equiv0\pmod{\mathfrak p_iL}$. In particular $\beta\neq0$, so $\alpha\in K^\times$. $\square$

## S4. $I\oplus J\cong R\oplus IJ$

**Lemma (any commutative ring).** If $A,B$ are ideals with $A+B=R$, then $A\cap B=AB$ and $A\oplus B\cong R\oplus AB$.
*Proof.* $AB\subseteq A\cap B=(A\cap B)(A+B)\subseteq BA+AB=AB$. The map $A\oplus B\to R$, $(a,b)\mapsto a+b$, is onto with kernel $\{(c,-c):c\in A\cap B\}\cong A\cap B$; it splits because $R$ is free. $\square$

**Proposition.** For fractional ideals $I,J$: $I\oplus J\cong R\oplus IJ$.
*Proof.* By S1.4 replace $I,J$ by isomorphic integral ideals ($I\cong dI$, and $IJ\cong (dI)(d'J)$). By S3 pick $\alpha$ with $\alpha J\subseteq R$, $\alpha J+I=R$. Then $I\oplus J\cong I\oplus\alpha J\cong R\oplus\alpha IJ\cong R\oplus IJ$. $\square$

## S5. Structure of f.g. projectives

**S5.1 (rank, torsion-freeness).** Let $P$ be f.g. projective, $P\oplus Q=R^n$. Since $K\otimes_R-$ commutes with $\oplus$, the map $\iota_P:P\to K\otimes_RP$, $p\mapsto1\otimes p$, is the restriction to the summand $P$ of $R^n\to K^n$, which is injective; hence $\iota_P$ is injective. Put $\operatorname{rk}P=\dim_K K\otimes_RP\le n$; it is additive on $\oplus$ and an isomorphism invariant. $\iota_P(P)$ spans $K\otimes P$ over $K$. If $\operatorname{rk}P=0$ then $P=0$. For a fractional ideal $M$, $K\otimes_RM\to K$, $x\otimes m\mapsto xm$, is an isomorphism (exactness of localization: $M\hookrightarrow K$ stays injective, and it is onto since $M\neq0$), so $\operatorname{rk}M=1$.

**S5.2 (splitting off ideals).** Let $P$ be f.g. projective of rank $r\ge1$; identify $P$ with $\iota_P(P)\subseteq V:=K\otimes P$. Choose a $K$-linear $\varphi:V\to K$ with $\varphi(P)\ne0$ (possible as $P$ spans $V\neq0$). $M:=\varphi(P)$ is a nonzero f.g. submodule of $K$, hence a fractional ideal (S1.3), hence projective (S1.2). So $\varphi|_P:P\twoheadrightarrow M$ splits: $P\cong P'\oplus M$ with $P'=P\cap\ker\varphi$ f.g. projective, and $\operatorname{rk}P'=r-1$ by additivity. Induction gives $P\cong M_1\oplus\cdots\oplus M_r$ with fractional ideals $M_i$.

**S5.3 (normal form).** Applying S4 repeatedly, $M_1\oplus\cdots\oplus M_r\cong R^{r-1}\oplus M_1\cdots M_r$. Hence every f.g. projective of rank $r\ge1$ is $\cong R^{r-1}\oplus I$ with $I$ a fractional (equivalently, after scaling, integral nonzero) ideal.

## S6. A class invariant in $\operatorname{Cl}(R)$ (no exterior powers)

**Definition.** Let $P$ be f.g. projective of rank $r\ge1$ and $f:K\otimes_RP\xrightarrow{\ \sim\ }K^r$ a $K$-isomorphism. Let
$$d_f(P):=\sum_{p_1,\dots,p_r\in P}R\cdot\det\big(f(p_1),\dots,f(p_r)\big)\subseteq K$$
(determinant of the $r\times r$ matrix with these columns; $p_i$ means $1\otimes p_i$).

**(i) Change of $f$.** Any other $f'$ equals $g\circ f$ with $g:=f'f^{-1}\in GL_r(K)$ (composition of two $K$-isomorphisms $K^r\to K^r$). Since $\det(gv_1,\dots,gv_r)=\det g\cdot\det(v_1,\dots,v_r)$, $d_{f'}(P)=\det(g)\,d_f(P)$ with $\det g\in K^\times$.

**(ii) Isomorphism invariance.** If $h:P\to P'$ is an isomorphism and $f'$ is a trivialization of $K\otimes P'$, then $f'\circ(K\otimes h)$ trivializes $K\otimes P$, and $d_{f'\circ (K\otimes h)}(P)=d_{f'}(P')$ since $h$ is a bijection $P\to P'$. With (i): the $K^\times$-orbit of $d_f(P)$ depends only on the isomorphism class of $P$.

**(iii) Computation on a direct sum of ideals.** Let $P=M_1\oplus\cdots\oplus M_r$ (fractional ideals) and $f$ the standard identification $K\otimes P=K^r$ (S5.1). A column $f(p_j)=(v_{1j},\dots,v_{rj})^T$ has $v_{ij}\in M_i$. By Leibniz,
$\det(v_{ij})=\sum_{\sigma\in S_r}\operatorname{sgn}\sigma\prod_{j}v_{\sigma(j)j}$, and $\prod_jv_{\sigma(j)j}\in M_{\sigma(1)}\cdots M_{\sigma(r)}=M_1\cdots M_r$ (each $i$ occurs exactly once as $\sigma(j)$). So $d_f(P)\subseteq M_1\cdots M_r$. Conversely, taking $p_j=a_je_j$ ($a_j\in M_j$) gives the diagonal determinant $a_1\cdots a_r$, and such products generate $M_1\cdots M_r$. So $d_f(P)=M_1\cdots M_r$.

**Definition of the class.** By S5.2, every $P$ of rank $r\ge1$ is isomorphic to such a sum, so by (ii)–(iii) $d_f(P)$ is a fractional ideal for every $f$, and $c(P):=[d_f(P)]\in\operatorname{Cl}(R)$ is well defined and an isomorphism invariant. Put $c(0)=[R]=0$. Examples: $c(R^{r-1}\oplus I)=[I]$, $c(R^n)=0$.

**(iv) Additivity.** If $P\cong\bigoplus_{i\le r}M_i$ and $P'\cong\bigoplus_{j\le s}M'_j$, then $P\oplus P'\cong\bigoplus M_i\oplus\bigoplus M'_j$ and (iii) gives $c(P\oplus P')=[\prod M_i\prod M'_j]=c(P)+c(P')$ (also trivially when one of them is $0$).

**Corollary.** $R^{r-1}\oplus I\cong R^{s-1}\oplus J$ ($r,s\ge 1$) iff $r=s$ and $[I]=[J]$. (Necessity: rank and $c$; sufficiency: $J=\lambda I\cong I$.)

## S7. THM-010: $K_0(R)\cong\mathbb Z\oplus\operatorname{Cl}(R)$

Define $\Theta([P])=(\operatorname{rk}P,c(P))$. Both components are additive on $\oplus$ and iso-invariant, so by the universal property of the Grothendieck group $\Theta:K_0(R)\to\mathbb Z\oplus\operatorname{Cl}(R)$ is a homomorphism.

*Surjective.* $\Theta([R])=(1,0)$ and $\Theta([I])=(1,[I])$ for a fractional ideal $I$ (projective by S1.2). So $(n,[I])=\Theta([I])+(n-1)\Theta([R])$ for all $n\in\mathbb Z$.

*Injective.* Every element of $K_0(R)$ is $[P]-[Q]$; choosing $Q'$ with $Q\oplus Q'\cong R^m$, it equals $[P\oplus Q']-[R^m]$. So write $x=[P]-[R^m]$. If $\Theta(x)=0$ then $\operatorname{rk}P=m$ and $c(P)=0$. If $m=0$, $P=0$ and $x=0$. If $m\ge1$, $P\cong R^{m-1}\oplus I$ with $[I]=c(P)=0$, so $I=\lambda R\cong R$ and $P\cong R^m$, $x=0$. $\square$

(The inverse is $(n,[I])\mapsto[I]+(n-1)[R]$.)

## S8. EX-001: $R=\mathbb Z[\sqrt{-5}]$, $I=(2,1+\sqrt{-5})$

Write $\omega=\sqrt{-5}$, $N(x+y\omega)=x^2+5y^2$ (multiplicative).

**$I\ne R$.** Elements of $I$ are $2(a+b\omega)+(1+\omega)(c+d\omega)=(2a+c-5d)+(2b+c+d)\omega$; the sum of the two coordinates is $2a+2b+2c-4d$, even. As $1$ has coordinate sum $1$, $1\notin I$.

**$I$ non-principal.** If $I=(\gamma)$ then $N(\gamma)\mid N(2)=4$ and $N(\gamma)\mid N(1+\omega)=6$, so $N(\gamma)\in\{1,2\}$. $x^2+5y^2=2$ has no integer solution; $N(\gamma)=1$ forces $\gamma=\pm1$ and $I=R$, excluded.

**$I^2=(2)$.** $I^2=(4,\ 2+2\omega,\ (1+\omega)^2)=(4,\ 2+2\omega,\ -4+2\omega)$. All generators lie in $2R$, so $I^2\subseteq(2)$; and $(2+2\omega)-(-4+2\omega)=6$, $6-4=2\in I^2$. So $I^2=(2)$. Hence $I\cdot\tfrac12 I=R$: $I$ is invertible, $I^{-1}=\tfrac12I$.

**$2([I]-[R])=0$ (without assuming $R$ Dedekind).** Let $\alpha=\tfrac{1-\omega}{2}\in\tfrac12I=I^{-1}$. Then $J:=\alpha I=(1-\omega,\ \tfrac{(1-\omega)(1+\omega)}2)=(1-\omega,3)\subseteq R$, and $J\ni 3$, $I\ni 2$, so $I+J=R$. By S4 (valid in any ring) and S1.4 (any domain): $I\oplus I\cong I\oplus J\cong R\oplus IJ=R\oplus\alpha I^2=R\oplus(1-\omega)R\cong R^2$. Thus $2[I]=2[R]$.

**$[I]-[R]\ne0$.** If $[I]=[R]$ in $K_0(R)$, then $I\oplus Q\cong R\oplus Q$ for some f.g. projective $Q$, and adding a complement $Q'$ with $Q\oplus Q'\cong R^m$ gives $I\oplus R^m\cong R^{m+1}$. The determinant construction S6(i)–(iii) is valid over any domain (it only uses linear algebra over $K$ and S5.1): $d(I\oplus R^m)=I\cdot R^m=I$ and $d(R^{m+1})=R$ for the standard trivializations, so $I=\lambda R$ for some $\lambda\in K^\times$, i.e. $I=(\lambda)$ principal with $\lambda\in I\subseteq R$ — contradiction.

Hence $[I]-[R]$ has order exactly $2$ in $K_0(R)$. Remark: this argument needs neither THM-010 nor the (true, standard) fact that $\mathbb Z[\sqrt{-5}]$ is Dedekind. If one instead deduces EX-001 from THM-010, one needs that fact as an extra input (e.g. $\mathbb Z[\sqrt{-5}]$ is the ring of integers of $\mathbb Q(\sqrt{-5})$, or $I\bar I=(N(I))$ for every nonzero ideal), and also that $[I]$ has order $2$ in $\operatorname{Cl}(R)$, which is exactly "non-principal" plus "$I^2$ principal".
