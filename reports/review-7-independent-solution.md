# Independent proof (written before reading the repository's proofs)

**Proposition.** $R=S\times_k Z$, $p:S\to k$, $q:Z\to k$ onto, $k$ a field, $S^\times\to k^\times$ onto, $K_0(Z)\to K_0(k)$ injective. Then $\pi_*:K_0(R)\to K_0(S)$ is an isomorphism.

Milnor patching (input): f.g. projective $R$-modules are the modules $M(P_1,P_2,h)$, $P_1$ over $S$, $P_2$ over $Z$ f.g. projective, $h:k\otimes P_1\cong k\otimes P_2$; $M\otimes S\cong P_1$, $M\otimes Z\cong P_2$; and $M(P_1,P_2,\beta h\alpha)\cong M(P_1,P_2,h)$ if $\alpha,\beta$ lift to automorphisms of $P_1,P_2$.

*Onto.* $P$ over $S$ f.g. projective: $k\otimes P\cong k^n$ ($k$ a field). $M(P,Z^n,h)$ is f.g. projective over $R$ with base change $P$. (Units and $K_0(Z)$ not needed.)

*Injective.* Let $\pi_*([P]-[Q])=0$. Choose $P\oplus P'\cong R^m$; replacing $(P,Q)$ by $(P\oplus P',Q\oplus P')$ assume $P=R^m$. Then $[S\otimes Q]=[S^m]$. Going to $k$ through $S$, $[k\otimes Q]=[k^m]$; this is the image of $[Z\otimes Q]$ and of $[Z^m]$ in $K_0(k)$, so $[Z\otimes Q]=[Z^m]$ in $K_0(Z)$. Add a free module to $P$ and $Q$: $S\otimes Q\cong S^N$, $Z\otimes Q\cong Z^N$, $N\ge1$. So $Q\cong M(S^N,Z^N,g)$, $g\in GL_N(k)$. Over a field $g=\mathrm{diag}(\det g,1,\dots,1)\,e$, $e$ a product of elementary matrices; $\det g$ lifts to $S^\times$, each elementary factor lifts to $E_N(S)$. So $g$ lifts to $GL_N(S)$ and $Q\cong M(S^N,Z^N,1)=R^N$. Hence $[P]=[Q]$. $\square$

**Corollary.** $\mathbb Z[C_p]=\mathbb Z[x]/(x^p-1)$, $x^p-1=(x-1)\Phi_p$, coprime primes of a UFD, so $(x-1)\cap(\Phi_p)=(x^p-1)$, and $\mathbb Z[x]/(x-1,\Phi_p)=\mathbb Z/\Phi_p(1)=\mathbb F_p$. Thus the ring is $\mathbb Z[\zeta_p]\times_{\mathbb F_p}\mathbb Z$, $\zeta_p\mapsto1$. For $1\le a<p$, $1+\zeta+\dots+\zeta^{a-1}$ is a unit (inverse $(\zeta^{ab}-1)/(\zeta^a-1)$, $ab\equiv1$) mapping to $a$. $K_0(\mathbb Z)=\mathbb Z\to K_0(\mathbb F_p)=\mathbb Z$ is the identity. So $K_0(\mathbb Z[C_p])\cong K_0(\mathbb Z[\zeta_p])$ ($p=2$ included). $\square$
