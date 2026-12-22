# First examples: $\mathbb Z$, finite products of fields, matrix rings

All three are **known results**. Proofs below are complete. Review: THM-004 **independently reviewed** 2026-12-21 (accepted with minor corrections, applied; `reports/review-THM-001-004.md`); THM-002, THM-003 AI review (`reports/review-4-THM-002-003-022.md`). Formalization: compiled in Lean (`K0.equivInt_Z_regular`, `K0.piDivision`, `K0.matrixEquivInt_regular`; see `research/results.json`).
Conventions: `00-conventions.md`. Sources: REF-001, Weibel Ch. II: Ex. 2.1.2 ($K_0(M_n(F))\cong\mathbb Z$ by length, $[V]\mapsto1$, free modules generate a subgroup of index $n$), p. 6 paragraph on products (at the end of Ex. 2.1.3, which concerns flasque rings; corrected 2026-12-22), §2 unnumbered paragraph (fields, local rings, PIDs). Checked 2026-12-21 on the author's PDF.

---

## THM-002 — $K_0(\mathbb Z)\cong\mathbb Z$

**Statement.** $\mathrm{rk}:K_0(\mathbb Z)\to\mathbb Z$, $[P]-[Q]\mapsto\mathrm{rk}\,P-\mathrm{rk}\,Q$, is an isomorphism with inverse $n\mapsto n[\mathbb Z]$, where $\mathrm{rk}\,P:=\dim_{\mathbb Q}(\mathbb Q\otimes_{\mathbb Z}P)$.

**Proof.**
1. *Every $P\in\mathbf P(\mathbb Z)$ is free of finite rank.* $P$ is a direct summand, hence a submodule, of some $\mathbb Z^n$. A submodule of $\mathbb Z^n$ is free of rank $\le n$ (induction on $n$: project to the last coordinate; the image is an ideal $a\mathbb Z$, which is $0$ or free of rank $1$, so the sequence splits and the kernel lies in $\mathbb Z^{n-1}$). This replaces F1 of THM-001 for f.g. *projective* modules only (f.g. modules such as $\mathbb Z/2$ are not free) and uses that $\mathbb Z$ is a PID.
2. *Rank is well defined and additive.* $\mathbb Q\otimes_{\mathbb Z}-$ preserves $\oplus$ and isomorphisms, and $\mathbb Q\otimes\mathbb Z^n\cong\mathbb Q^n$. This replaces F2 (IBN of $\mathbb Z$ via the field of fractions).
3. *$\mathrm{rk}:V(\mathbb Z)\to\mathbb N$ is a monoid isomorphism.* By 1, $P\cong\mathbb Z^{s}$ for some $s$, and by 2, $s=\mathrm{rk}\,P$; so $P\cong\mathbb Z^{\mathrm{rk}P}$, giving injectivity, and $\mathrm{rk}\,\mathbb Z^s=s$ gives surjectivity (review 4, F1).
4. Steps 3–7 of THM-001 now apply word for word with $F$ replaced by $\mathbb Z$ and $\dim$ by $\mathrm{rk}$. ∎

**Delicate point.** $\mathbb Z/2$ is a f.g. $\mathbb Z$-module but not projective, so it has no *direct* class in $K_0(\mathbb Z)$: it is not an object of $\mathbf P(\mathbb Z)$. It does have an *Euler class* through a finite projective resolution, $0\to\mathbb Z\xrightarrow{2}\mathbb Z\to\mathbb Z/2\to0$, namely $[\mathbb Z]-[\mathbb Z]=0\in K_0(\mathbb Z)$; this is a different construction (independence of the resolution is a separate lemma, not proved here). (It has a class in $G_0(\mathbb Z)$, built from all f.g. modules, where the same sequence gives $[\mathbb Z/2]=0$. $K_0$ and $G_0$ are different theories; the map $K_0(\mathbb Z)\to G_0(\mathbb Z)$ is an isomorphism because $\mathbb Z$ is regular, but that is a separate theorem.)

---

## THM-003 — $K_0(F_1\times\cdots\times F_k)\cong\mathbb Z^k$

**Statement.** Let $R=F_1\times\cdots\times F_k$ with $F_i$ fields and $e_i$ the $i$-th standard idempotent. The map
$$\underline\dim: K_0(R)\to\mathbb Z^k,\qquad [P]\mapsto(\dim_{F_1}e_1P,\ldots,\dim_{F_k}e_kP)$$
is an isomorphism ($k\ge1$; for $k=0$, $R=0$ and both sides are $0$). It is defined on classes $[P]$ and extended to $[P]-[Q]$ by the universal property of the completion. Under it $[R]\mapsto(1,\ldots,1)$, $[Re_i]\mapsto$ the $i$-th basis vector (here $Re_i\cong F_i$ with $R$ acting through the projection $R\to F_i$), and the positive cone is $\mathbb N^k$.

**Proof.**
1. *Decomposition of modules.* The $e_i$ are central orthogonal idempotents with $\sum e_i=1$, so every $R$-module $M$ splits as $M=\bigoplus_i e_iM$, where $e_iM$ is an $F_i$-module ($R$ acts through the projection $R\to F_i$). Morphisms respect the splitting: $f(e_im)=e_if(m)$. Hence $M\cong N$ iff $e_iM\cong e_iN$ for all $i$.
2. *Finite generation and projectivity.* $M$ is f.g. iff every $e_iM$ is f.g. Each $e_iM$ is a vector space, hence $e_iM\cong F_i^{p_i}= (Re_i)^{p_i}$, and $Re_i$ is a direct summand of $R$. So every f.g. $R$-module is projective, and $M\cong\bigoplus_i(Re_i)^{p_i}$.
3. *The monoid.* By 1–2 and F1, F2 for each $F_i$, $V(R)\to\mathbb N^k$, $\langle M\rangle\mapsto(\dim e_iM)_i$, is a monoid isomorphism.
4. $G(\mathbb N^k)\cong\mathbb Z^k$ (the universal property commutes with finite products), and the class computations follow from $e_iR=F_i$ and $e_j(Re_i)=0$ for $j\ne i$. ∎

**What changes from THM-001.** IBN still holds ($R\ne0$ commutative, $k\ge1$), but not every f.g. projective is free: $Re_1$ is projective and not free when $k\ge2$ (a free module has all $\dim e_iM$ equal). The *rank* is no longer a single number but a locally constant function on $\mathrm{Spec}\,R=\{k\text{ points}\}$. This is the first appearance of the general fact $K_0(R\times S)\cong K_0(R)\oplus K_0(S)$.

---

## THM-004 — $K_0(M_n(F))\cong\mathbb Z$, and $[M_n(F)]=n\,[V]$

**Statement.** Let $R=M_n(F)$, $n\ge1$, and $V=F^n$ (column vectors), a simple left $R$-module (if $v_j\neq0$, the matrix whose $j$-th column is $w\,v_j^{-1}$ and other columns zero sends $v\mapsto w$, so $Rv=V$; simplicity is not used below). Then

1. every f.g. left $R$-module $M$ is isomorphic to $V^m$ for a unique $m$, namely $m=\dim_F(E_{11}M)=\dim_F(M)/n$;
2. $\mu:K_0(R)\to\mathbb Z$, $[M]\mapsto\dim_F(M)/n$, is an isomorphism, $[V]\mapsto1$ is a generator;
3. the regular module satisfies $R\cong V^n$, hence $[R]=n[V]\mapsto n$.

**Proof.**
* *$R\cong V^n$.* The columns of a matrix give an $R$-linear isomorphism $R\to V^n$, $A\mapsto(A\varepsilon_1,\ldots,A\varepsilon_n)$, where $\varepsilon_j$ is the $j$-th standard column vector. Equivalently, $R=\bigoplus_j RE_{jj}$ and $RE_{jj}\cong V$. In particular $V\cong RE_{11}$ is projective.
* *Structure of $M$.* $F$ acts on $M$ through the scalar matrices, which are central. Put $M_i=E_{ii}M$. Since $\sum_iE_{ii}=1$ and the $E_{ii}$ are orthogonal idempotents, $M=\bigoplus_iM_i$ as $F$-spaces, and $E_{i1}:M_1\to M_i$ is $F$-linear with inverse $E_{1i}$. Choose an $F$-basis $x_1,\ldots,x_m$ of $M_1$ (finite since $M$ is f.g. over $R$, hence over $F$). Define
$$\varphi:V^m\to M,\qquad (v^{(1)},\ldots,v^{(m)})\mapsto\sum_{k=1}^m\sum_{i=1}^n v^{(k)}_iE_{i1}x_k .$$
  *$R$-linearity:* $\varphi$ is $F$-linear and $R$ is $F$-spanned by the $E_{ab}$, with scalar matrices commuting with every $E_{ab}$; so it suffices to check matrix units: $E_{ab}\sum_iv_iE_{i1}x=v_bE_{a1}x$, and $(E_{ab}v)_i=\delta_{ia}v_b$ gives the same. *Bijectivity:* $\varphi$ sends the $F$-basis $\{e_i\text{ in slot }k\}$ of $V^m$ to $\{E_{i1}x_k\}$, which is an $F$-basis of $\bigoplus_iM_i=M$.
* *Uniqueness of $m$.* $\dim_F V^m=nm$, so $m=\dim_FM/n$.
* Hence every f.g. module is projective, $V(R)\to\mathbb N$, $\langle M\rangle\mapsto\dim_FM/n$, is a monoid isomorphism, and Steps 3–7 of THM-001, with $[F]$ replaced by $[V]$ and $F^p$ by $V^p$, give $\mu$. ∎

**Regular module vs simple module.** Under $K_0(M_n(F))\cong\mathbb Z$:

| Module | $\dim_F$ | class |
|---|---|---|
| simple $V=F^n\cong R E_{11}$ | $n$ | $1$ (generator) |
| regular $R=M_n(F)$ | $n^2$ | $n$ |

So for $n\ge2$ the class of the ring is **not** a generator. The abstract group $K_0$ cannot distinguish $M_n(F)$ from $F$; the pair $(K_0(R),[R])=(\mathbb Z,n)$ can, and so can the ordered triple $(K_0(R),K_0(R)^+,[R])=(\mathbb Z,\mathbb N,n)$. This is the algebraic shadow of Morita invariance: $M\mapsto E_{11}M$ is an equivalence $R\text{-Mod}\simeq F\text{-Mod}$ inducing $K_0(M_n(F))\cong K_0(F)$ that sends $[V]\mapsto[F]$ and $[R]\mapsto n[F]$. The map $s_*:K_0(F)\to K_0(M_n(F))$ induced by the ring map $s:F\to M_n(F)$ (scalars) sends $[F]\mapsto[M_n(F)]=n[V]$, i.e. it is **multiplication by $n$**, not the Morita isomorphism. Confusing the two is a classic error.

**Computational evidence.** EXP-001 checks, on random idempotent matrices over $\mathbb Q$ and $\mathbb F_p$, that $\dim_F(R^ke)=n\cdot\mathrm{rk}(e)$ and $\dim_F E_{11}R^ke=\mathrm{rk}(e)$, i.e. $[R^ke]=\mathrm{rk}_F(e)\,[V]$. This is evidence, not proof.
