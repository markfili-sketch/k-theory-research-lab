# Independent solutions (written before opening any repository file)

Conventions: rings associative with $1$, possibly noncommutative, possibly zero; modules are unital left modules; ring homomorphisms preserve $1$. $R^k$ = row vectors unless said otherwise; $k\ge 0$, $R^0=0$. "f.g.p." = finitely generated projective.

## A. $V(R)$

**A0. Characterisation.** $P$ is f.g.p. iff $P\oplus Q\cong R^k$ for some $k$, $Q$.
If $P$ is f.g., pick a surjection $\pi:R^k\to P$; projectivity gives $s:P\to R^k$ with $\pi s=1$, so $R^k=s(P)\oplus\ker\pi\cong P\oplus\ker\pi$. Conversely, a direct summand of $R^k$ is a quotient of $R^k$ (so f.g.) and projective: free modules lift against surjections, and for a summand with $i:P\to R^k$, $p:R^k\to P$, $pi=1$, a lift of $gp$ composed with $i$ is a lift of $g$. The complement $Q$ is f.g.p. too, by symmetry.

**A1. Which side.** Let $e=e^2\in M_k(R)$.
- Row vectors carry the left action $r(x_1,\dots,x_k)=(rx_1,\dots,rx_k)$, and $r(xe)=(rx)e$ by associativity. So $R^ke=\{xe\}$ is a **left** submodule of $R^k$.
- For columns $v$, $e(vr)=(ev)r$, so $eR^k$ is a **right** $R$-module. It is in general not closed under left multiplication: with $R=M_2(F)$, $k=1$, $e=E_{11}$, $E_{21}\cdot E_{11}=E_{21}\notin eR$. For commutative $R$ both make sense.

**A2.** Left-linear endomorphisms of the row module $R^k$ are exactly right multiplications $\rho_a:x\mapsto xa$, $a\in M_k(R)$ (the rows of $a$ are the images of the basis vectors), and $\rho_a\rho_b=\rho_{ba}$. If $e^2=e$ then $R^k=R^ke\oplus R^k(1-e)$, because $x=xe+x(1-e)$ and $xe=y(1-e)$ gives, after multiplying by $e$, $xe=0$. So $R^ke$ is f.g.p. Conversely, if $P\oplus Q\cong R^k$, the projection of $R^k$ onto the image of $P$ along that of $Q$ is an idempotent endomorphism, thus $\rho_e$ with $\rho_{e^2}=\rho_e^2=\rho_e$, so $e^2=e$, and $P\cong\operatorname{im}\rho_e=R^ke$.

**A3. Set.** $\mathrm{Idem}(R)=\bigsqcup_{k\ge0}\{e\in M_k(R):e^2=e\}$ is a set. Define $e\approx f$ iff $R^ke\cong R^lf$. By A2 every isomorphism class meets $\{R^ke\}$, so $V(R):=\mathrm{Idem}(R)/\!\approx$ is a set in bijection with isomorphism classes. (The f.g.p. modules themselves form a proper class, and so does a single nonzero isomorphism class; "indexed by" means a surjection from idempotents, not a bijection.)

**A4. Monoid.** $[P]+[Q]=[P\oplus Q]$. Sum is f.g.p.: $(P\oplus P')\oplus(Q\oplus Q')\cong R^{k+l}$. Well defined: isomorphisms $\alpha,\beta$ give $\alpha\oplus\beta$. Associativity, commutativity and unit $[0]$ come from the canonical isomorphisms. On idempotents, $e+f$ is $\mathrm{diag}(e,f)$.

## B. $G(M)$

**B1. Equivalence relation.** Reflexive: $a+b=b+a$, $k=0$. Symmetric: $a+d+k=b+c+k$ rewrites as $c+b+k=d+a+k$. Transitive: let $a+d+k=b+c+k$ and $c+f+l=d+e+l$. Put $m=c+d+k+l$ — or more economically $m=d+k+l$:
$$a+f+(d+k+l)=(a+d+k)+f+l=(b+c+k)+f+l=b+k+(c+f+l)=b+k+(d+e+l)=b+e+(d+k+l).$$
So $(a,b)\sim(e,f)$.

**B2. Congruence.** If $a+d+k=b+c+k$ and $a'+d'+k'=b'+c'+k'$, adding gives $(a+a')+(d+d')+(k+k')=(b+b')+(c+c')+(k+k')$.

**B3. Group.** The quotient of the commutative monoid $M\times M$ by a congruence is a commutative monoid with zero $[0,0]$. $[a,b]+[b,a]=[a+b,a+b]=[0,0]$ since $(a+b)+0=(a+b)+0$. Hence an abelian group with $-[a,b]=[b,a]$. The map $\iota(a)=[a,0]$ is a monoid homomorphism, and $[a,b]=\iota(a)-\iota(b)$.

**B4. Universal property.** Let $A$ be an abelian group and $f:M\to A$ a monoid homomorphism. *Existence:* $\bar f[a,b]=f(a)-f(b)$. *Well defined:* $a+d+k=b+c+k$ gives $f(a)+f(d)+f(k)=f(b)+f(c)+f(k)$; cancel $f(k)$ in $A$: $f(a)-f(b)=f(c)-f(d)$. Additive since $A$ is abelian, and $\bar f\iota=f$ as $f(0)=0$. *Uniqueness:* a homomorphism $g$ with $g\iota=f$ has $g[a,b]=g\iota(a)-g\iota(b)=f(a)-f(b)$. (For a target group that is not abelian the same holds, as the image of $f$ generates an abelian subgroup.)

**B5. Injectivity.** $\iota(a)=\iota(b)\iff\exists k:\ a+k=b+k$. So $\iota$ is injective iff $a+k=b+k\Rightarrow a=b$ for all $a,b,k$, i.e. iff $M$ is cancellative.

**B6. $k$ is needed.** $M=\{0,1\}$ with $1+1=1$. Let $(a,b)\sim_0(c,d)$ mean $a+d=b+c$. Then $(0,0)\sim_0(1,1)$ (as $0+1=0+1$) and $(1,1)\sim_0(0,1)$ (as $1+1=1+0=1$), but $(0,0)\not\sim_0(0,1)$ as $0+1=1\ne0=0+0$. So $\sim_0$ is not transitive. With $k$: $k=1$ identifies them; $G(M)=0$.
If $M$ is cancellative, $\sim_0$ equals $\sim$.

## C. Stable isomorphism

$K_0(R)=G(V(R))$. By B5, $[P]=[Q]$ in $K_0(R)$ iff there is a f.g.p. $T$ with $P\oplus T\cong Q\oplus T$. If so take $T\oplus T'\cong R^n$ and add $T'$: $P\oplus R^n\cong Q\oplus R^n$. Conversely take $T=R^n$.
Every element is $[P]-[Q]$ by B3. With $Q\oplus Q'\cong R^n$: $[P]-[Q]=[P\oplus Q']-[Q\oplus Q']=[P\oplus Q']-[R^n]$.
Note stable isomorphism does not imply isomorphism in general.

## D. Functoriality

Let $\varphi:R\to S$ be unital. $S$ is an $(S,R)$-bimodule: $s'\cdot s=s's$, $s\cdot r=s\varphi(r)$; the actions commute by associativity, and $s\cdot1=s$ uses $\varphi(1)=1$. So $\varphi_*P:=S\otimes_RP$ is a left $S$-module.
- $S\otimes_RR\cong S$ via $s\otimes r\mapsto s\varphi(r)$ (inverse $s\mapsto s\otimes1$), and tensor commutes with direct sums, so $S\otimes_RR^k\cong S^k$.
- If $P\oplus Q\cong R^k$ then $\varphi_*P\oplus\varphi_*Q\cong S^k$; so $\varphi_*P$ is f.g.p.
- $\varphi_*$ preserves isomorphisms, sums and $0$, hence is a monoid homomorphism $V(R)\to V(S)$. Composing with $V(S)\to K_0(S)$ and using B4 gives a unique $\varphi_*:K_0(R)\to K_0(S)$ with $[P]\mapsto[S\otimes_RP]$; it sends $[R^n]$ to $[S^n]$.
- $\mathrm{id}_*=\mathrm{id}$ and $T\otimes_S(S\otimes_RP)\cong T\otimes_RP$, so $K_0$ is a functor. On idempotents $\varphi_*(R^ke)\cong S^k\varphi(e)$: the image of $1\otimes\rho_e$ is that of $\rho_{\varphi(e)}$.

## E. Zero ring

If $1=0$, every unital module has $m=1m=0m=0$. So $V(0)=\{[0]\}$ and $K_0(0)=0$; $R^n=0$ for all $n$, $[R]=0$, and rank of a free module is not defined. All proofs above remain valid ($M_k(0)$ has one element, an idempotent, giving the module $0$). A unital homomorphism out of the zero ring has zero target; every ring maps uniquely to the zero ring, inducing $K_0(R)\to0$. Conversely $K_0(R)=0$ does not force $R=0$: for $R=\operatorname{End}_F(V)$ with $V$ of countably infinite dimension, f.g.p. modules correspond to $F$-spaces $W$ that are summands of some $V^k$, and $W\oplus V\cong V$ always, so all classes vanish.
