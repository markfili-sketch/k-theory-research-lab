# Independent solutions (written before reading the repository proofs)

Conventions: rings associative with $1$; modules unital left; $V(R)$ = monoid of iso classes of f.g. projective left $R$-modules under $\oplus$; $K_0(R)=V(R)^{gp}$. Recall $[P]-[Q]=[P']-[Q']$ in $K_0(R)$ iff $P\oplus Q'\oplus T\cong P'\oplus Q\oplus T$ for some f.g. projective $T$ (one may take $T=R^k$).

## (A) THM-001: $K_0(F)\cong\mathbb Z$

**Facts used.** (F1) Every left $F$-module has a basis (Zorn; for f.g. modules: a minimal generating set is linearly independent). Needs: every nonzero scalar invertible. (F2) Any two finite bases of an $F$-module have the same cardinality (Steinitz exchange). Needs: nonzero scalars invertible and $1\neq 0$ is irrelevant here, but (F3) $\dim F=1$ needs $1\ne0$.

**Step 1: $V(F)\cong\mathbb N$.** By (F1) every f.g. $F$-module is free of finite rank, hence projective; so $V(F)$ = iso classes of f.g. $F$-vector spaces. Define $d:V(F)\to\mathbb N$, $[P]\mapsto\dim P$. Well defined: an isomorphism carries a basis to a basis, and by (F2) $\dim$ does not depend on the basis. Additive: the union of bases of $P,Q$ (images in $P\oplus Q$) is a basis of $P\oplus Q$; $d(0)=0$. Injective: $P\cong F^{\dim P}$. Surjective: $d[F^n]=n$ (requires $\dim F=1$, i.e. $1\ne0$). So $d$ is a monoid isomorphism.

**Step 2: group completion.** $\mathbb N^{gp}=\mathbb Z$ (the inclusion $\mathbb N\to\mathbb Z$ is universal: a monoid map $\mathbb N\to A$ is determined by the image $a$ of $1$, and $n\mapsto na$ is the unique group extension). Hence $\dim:K_0(F)\to\mathbb Z$, $[P]-[Q]\mapsto\dim P-\dim Q$, is a well-defined isomorphism. Directly: if $P\oplus Q'\oplus T\cong P'\oplus Q\oplus T$ then $\dim P+\dim Q'+\dim T=\dim P'+\dim Q+\dim T$, cancel in $\mathbb Z$. Homomorphism: by additivity of $\dim$.

**Step 3: inverse.** $\psi:\mathbb Z\to K_0(F)$, $n\mapsto n[F]$, is a group homomorphism. $\dim\psi(n)=n\dim F=n$ (for $n<0$: $\psi(n)=-[F^{|n|}]$). $\psi(\dim([P]-[Q]))=[F^{\dim P}]-[F^{\dim Q}]=[P]-[Q]$ using $P\cong F^{\dim P}$. So both composites are identities; $[F]\mapsto 1$, $K_0(F)=\mathbb Z[F]$, every element is $[F^a]-[F^b]$.

**Where "field" is used.**
- every f.g. module free (F1): uses invertibility of nonzero elements (division ring suffices). Fails for e.g. Dedekind non-PID ($K_0=\mathbb Z\oplus \mathrm{Cl}$) or $\mathbb Z\times\mathbb Z$ (non-free projectives).
- rank well defined (F2, IBN): division ring suffices; also true for every nonzero commutative ring; fails for rings without IBN (e.g. $\mathrm{End}_k(k^{(\mathbb N)})$, $R\cong R^2$, $K_0=0$).
- $1\neq0$: $\dim F=1$; for the zero ring $K_0=0$.
- commutativity: **not used**. THM-001 holds verbatim for division rings.

## (B) THM-004: $R=M_n(F)$, $n\ge1$, $V=F^n$

Let $e_{ij}$ be matrix units, $e_j$ the standard column vectors.

**Step 1: $V$ is simple.** $V\neq0$. If $0\ne v\in V$, pick $j$ with $v_j\ne0$; for any $w\in V$ let $A$ have $j$-th column $wv_j^{-1}$ and zeros elsewhere; then $Av=w$. So $Rv=V$. (Uses $v_j$ invertible.)

**Step 2: $R\cong V^n$.** $R=\bigoplus_{j}Re_{jj}$ (as left modules; $A=\sum_jAe_{jj}$, and $Ae_{jj}$ is $A$ with all columns but the $j$-th killed). $\phi_j:Re_{jj}\to V$, $A\mapsto Ae_j$ (the $j$-th column) is bijective and left $R$-linear: $\phi_j(BA)=BAe_j=B\phi_j(A)$. Hence $R\cong V^n$, so $V$ is f.g. projective.

**Step 3: every f.g. $M$ is $\cong V^m$.** $M$ is a quotient of $R^k\cong V^{nk}=:W=\bigoplus_{i=1}^{N}V_i$; let $N'=\ker$. Choose $J\subseteq\{1,\dots,N\}$ maximal with $N'\cap\bigoplus_J V_i=0$. For each $i$, $V_i\cap(N'+\bigoplus_JV_j)$ is a submodule of the simple $V_i$; if it were $0$, $J\cup\{i\}$ would contradict maximality (one checks $N'\cap(\bigoplus_J V_j\oplus V_i)=0$). So $V_i\subseteq N'\oplus\bigoplus_JV_j$ for all $i$, i.e. $W=N'\oplus\bigoplus_J V_j$, so $M\cong W/N'\cong V^{|J|}$. In particular every f.g. $R$-module is projective.

**Step 4: uniqueness of $m$.** Restrict along the unital ring map $s:F\to R$, $\lambda\mapsto\lambda I_n$; then $V^m$ is a left $F$-vector space of dimension $nm$ and isomorphic $R$-modules are isomorphic $F$-modules. As $n\ge1$, $m=\dim_F(M)/n$ is determined. (Alternatively: composition length.)

**Step 5: $K_0$.** $V(R)\to\mathbb N$, $[V^m]\mapsto m$ is a well-defined (Step 4), additive, bijective (Step 3) monoid map. Hence $K_0(R)\cong\mathbb Z$ with $[V]\mapsto1$, $[R]=[V^n]\mapsto n$. Note $[R]$ is **not** a generator if $n\ge2$.

**Step 6: induced map.** For a unital ring map $f:A\to B$, $f_*(P)=B\otimes_AP$ (with $B$ a right $A$-module via $f$) preserves $\oplus$, isomorphisms, and $f_*(A)\cong B$, hence f.g. projectives (summands of $A^k\mapsto$ summands of $B^k$); so $K_0(f)$ is a well-defined homomorphism. For $f=s$: $K_0(s)[F]=[R\otimes_FF]=[R]\mapsto n$. Since $K_0(F)=\mathbb Z[F]$ (THM-001), $K_0(s)$ is $\mathbb Z\xrightarrow{\cdot n}\mathbb Z$: injective, cokernel $\mathbb Z/n$, not an iso for $n\ge2$.

**Contrast with Morita.** The Morita equivalence $F\text{-Mod}\to R\text{-Mod}$, $W\mapsto V\otimes_FW$ ($V$ an $(R,F)$-bimodule) sends $F\mapsto V$ and induces the isomorphism $1\mapsto1$. It is a different functor from $s_*$ ($s_*F=R\cong V^n$). Both statements are compatible: $K_0(s)=n\cdot(\text{Morita iso})$.

**Where "field" is used in (B):** Step 1 (invertibility), Step 4 (dimension), and THM-001 in Step 6. Commutativity is not used; everything holds for a division ring $D$ (with $V=D^n$ columns, left $M_n(D)$-module; restriction to $D$ along $\lambda\mapsto\lambda I$ still a ring map).
