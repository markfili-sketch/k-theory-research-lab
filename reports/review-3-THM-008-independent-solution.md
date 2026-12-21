# Independent solution: rings with a unique maximal left ideal

**Setting.** $R$ associative, unital, with a unique maximal left ideal $\mathfrak m$. Since $\mathfrak m$ exists and is proper, $1\notin\mathfrak m$ and $R\neq 0$. Until Step 2 is complete, the only closure properties of $\mathfrak m$ used are: $\mathfrak m$ is an additive subgroup and $R\mathfrak m\subseteq\mathfrak m$ (left ideal). Closure under right multiplication, $\mathfrak mR\subseteq\mathfrak m$, is first used in Step 3.

## Step 0. Left invertibility
**Claim.** $x\in R$ has a left inverse $\iff x\notin\mathfrak m$.

($\Rightarrow$) If $yx=1$ and $x\in\mathfrak m$, then $1=yx\in R\mathfrak m\subseteq\mathfrak m$, contradiction.

($\Leftarrow$) If $x$ has no left inverse then $Rx$ is a proper left ideal ($1\notin Rx$). By Zorn's lemma (the union of a chain of proper left ideals is proper because it omits $1$), $Rx$ lies in a maximal left ideal, which must be $\mathfrak m$; so $x=1\cdot x\in\mathfrak m$. $\square$

## Step 1. $1-a$ is a unit for $a\in\mathfrak m$
$1-a\notin\mathfrak m$ (else $1=(1-a)+a\in\mathfrak m$), so by Step 0 there is $u$ with $u(1-a)=1$. Then $u=1+ua$, and $ua\in\mathfrak m$ (left ideal). Hence $u\notin\mathfrak m$ (else $1=u-ua\in\mathfrak m$), so by Step 0 there is $v$ with $vu=1$. Then
$$v=v\,u(1-a)=(vu)(1-a)=1-a,$$
so $(1-a)u=vu=1$. Thus $1-a\in R^\times$. $\square$

## Step 2. $\mathfrak m$ is two-sided
Let $a\in\mathfrak m$, $r\in R$, and suppose $ar\notin\mathfrak m$. By Step 0 there is $s$ with $s(ar)=1$. Put $t:=sa\in\mathfrak m$ (left ideal), so $tr=1$. Then $rt\in R\mathfrak m\subseteq\mathfrak m$, so by Step 1 $1-rt$ is a unit. But
$$(1-rt)\,r=r-r(tr)=r-r=0,$$
so $r=(1-rt)^{-1}(1-rt)r=0$, whence $1=tr=0$, contradicting $R\neq0$. Hence $\mathfrak m R\subseteq\mathfrak m$. $\square$

(No step up to here used $\mathfrak m R\subseteq\mathfrak m$.)

## Step 3. $R\setminus\mathfrak m=R^\times$
If $u\in R^\times\cap\mathfrak m$ then $1=u^{-1}u\in\mathfrak m$ (left ideal); impossible. Conversely let $x\notin\mathfrak m$; by Step 0, $yx=1$ for some $y$. If $y\in\mathfrak m$ then $1=yx\in\mathfrak m R\subseteq\mathfrak m$ by Step 2; impossible. So $y\notin\mathfrak m$ and $zy=1$ for some $z$; then $z=z(yx)=(zy)x=x$, so $xy=1$ and $x\in R^\times$. $\square$

## Step 4. $k:=R/\mathfrak m$ is a division ring and $\mathfrak m=J(R)$
By Step 2, $\mathfrak m$ is a two-sided ideal, so $k$ is a ring; $k\neq0$ since $1\notin\mathfrak m$. A nonzero class $x+\mathfrak m$ has $x\notin\mathfrak m$, so $x\in R^\times$ by Step 3 and $x^{-1}+\mathfrak m$ is a two-sided inverse. $J(R)$ is the intersection of all maximal left ideals, so $J(R)=\mathfrak m$. $\square$

## Step 5. Nakayama
**Lemma.** If $M$ is a finitely generated left $R$-module with $\mathfrak mM=M$, then $M=0$. Consequently, if $N\le M$, $M$ f.g., and $N+\mathfrak mM=M$, then $N=M$.

*Proof.* If $M\neq0$, pick a generating set $m_1,\dots,m_s$ with $s\ge1$ minimal. Since $m_s\in\mathfrak mM$, $m_s=\sum_i a_im_i$ with $a_i\in\mathfrak m$, so $(1-a_s)m_s=\sum_{i<s}a_im_i$. By Step 1, $1-a_s$ is a unit, so $m_s\in\sum_{i<s}Rm_i$, contradicting minimality. For the consequence apply this to $M/N$, which is f.g., and $\mathfrak m(M/N)=(\mathfrak mM+N)/N=M/N$. $\square$

## Step 6. F.g. projectives are free
Let $P$ be a f.g. projective left $R$-module. $\bar P:=P/\mathfrak mP$ is a left $R$-module killed by $\mathfrak m$, hence (since $k$ is a ring, Step 4) a left $k$-module via $(x+\mathfrak m)\bar p=\overline{xp}$; it is f.g., hence a finite-dimensional left $k$-vector space; let $n=\dim_k\bar P$ (well defined by Step 7). Equivalently $\bar P\cong k\otimes_R P$, where $k$ is regarded as a $(k,R)$-bimodule; the right $R$-action $(x+\mathfrak m)r=xr+\mathfrak m$ is well defined precisely because $\mathfrak m R\subseteq\mathfrak m$ (Step 2), and $k\otimes_R P\cong (R/\mathfrak m)\otimes_RP\cong P/\mathfrak mP$ by right exactness of $-\otimes_RP$ applied to $0\to\mathfrak m\to R\to k\to0$.

Choose $p_1,\dots,p_n\in P$ whose images form a $k$-basis of $\bar P$ and let $\varphi:R^n\to P$, $e_i\mapsto p_i$. Then $\operatorname{im}\varphi+\mathfrak mP=P$ (because the images span $\bar P$ over $k$, hence over $R$), so $\varphi$ is onto by Step 5. As $P$ is projective, $\varphi$ splits: $R^n=K\oplus P'$ with $K=\ker\varphi$ and $\varphi|_{P'}:P'\xrightarrow{\sim}P$. $K$ is a direct summand, hence a quotient, of $R^n$, hence f.g. Reducing modulo $\mathfrak m$ (which commutes with finite direct sums: $\mathfrak m(A\oplus B)=\mathfrak mA\oplus\mathfrak mB$):
$$k^n=R^n/\mathfrak mR^n\cong K/\mathfrak mK\ \oplus\ P'/\mathfrak mP'.$$
The induced map $\bar\varphi:k^n\to\bar P$ sends the standard basis to a basis, so it is an isomorphism; it vanishes on the summand $K/\mathfrak mK$, so $K/\mathfrak mK=0$, i.e. $K=\mathfrak mK$, and $K=0$ by Step 5. Hence $P\cong R^n$.

## Step 7. Uniqueness of rank
Over a division ring any two bases of a left vector space have the same cardinality (the Steinitz exchange argument works verbatim, using only left scalar multiplication and inverses of nonzero scalars). If $R^n\cong R^{n'}$ as left $R$-modules, then applying $P\mapsto P/\mathfrak mP$ (a functor, since a module map $f$ sends $\mathfrak mP$ into $\mathfrak mQ$) gives $k^n\cong k^{n'}$ as left $k$-modules, so $n=n'$.

## Step 8. $K_0(R)\cong\mathbb Z$
By Steps 6–7, $[P]\mapsto\operatorname{rk}P$ is a well-defined bijection from the monoid of isomorphism classes of f.g. projective left $R$-modules to $\mathbb N$, additive because $R^a\oplus R^b\cong R^{a+b}$. The group completion of $(\mathbb N,+)$ is $\mathbb Z$, so $K_0(R)\cong\mathbb Z$ with $[R]\mapsto1$. $\square$
