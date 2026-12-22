# Independent proof: K_0(Z[C_p]) = K_0(Z[zeta_p]) = Z + Cl(Z[zeta_p])

(Written before reading any repository file. Reviewer: AI model, same family as the author.)

Notation. p prime, G = <g> cyclic of order p, R = Z[G] = Z[x]/(x^p - 1), zeta = zeta_p,
S = Z[zeta] = Z[x]/(Phi_p), Phi_p(x) = 1 + x + ... + x^{p-1}, N = 1 + g + ... + g^{p-1} in R.
f : R -> S, g -> zeta. eps : R -> Z augmentation (g -> 1). F = F_p.

## 1. The Milnor square
Since p is prime, Phi_p = (x^p-1)/(x-1) is the p-th cyclotomic polynomial (irreducible), so
S = Z[x]/(Phi_p) is Z[zeta_p]; f is surjective with kernel N R = Z N (note gN = N, so
rN = eps(r) N).

Let I = ker(eps) = (g - 1)R. Then:
* f|_I is injective: if a in I and f(a) = 0 then a = rN = eps(r)N; applying eps,
  0 = eps(a) = p eps(r), so eps(r) = 0 and a = 0.
* f(I) = (zeta - 1)S, an ideal of S (f surjective).
So I maps isomorphically onto the ideal J = (1 - zeta)S. Quotients:
R/I = Z (via eps); S/J = Z[x]/(Phi_p, x - 1) = Z/(Phi_p(1)) = Z/p = F (uses Phi_p(1) = p).
The induced maps are Z -> F (reduction) and S -> F (zeta -> 1). This is a Milnor square
(automatically a pullback R = S x_F Z).

## 2. The exact sequence (C1)
GL(F) --d--> K_0(R) --Delta--> K_0(S) + K_0(Z) --(+,-)--> K_0(F),
with im(d) = GL(S)\GL(F)/GL(Z) (images of GL(S), GL(Z) acting on left/right respectively).

## 3. Triviality of the double coset space
Claim: GL_n(S) -> GL_n(F) is surjective for every n. Hence the double coset space is a single
point *whichever side each group acts on* (the image of GL(S) alone already is all of GL(F)).
Proof. Let h in GL_n(F), u = det h in F^*. Then h = diag(u,1,...,1) * e with e in SL_n(F) =
E_n(F) (F a field). Each elementary matrix e_ij(a) lifts to e_ij(a~) in E_n(S) since S -> F is
surjective. For u = k mod p, 1 <= k <= p-1, put c_k = (1 - zeta^k)/(1 - zeta) = 1 + zeta + ...
+ zeta^{k-1} in S. With k k' = 1 mod p, c_k^{-1} = (1 - zeta^{k k'})/(1 - zeta^k) = 1 + zeta^k +
... + zeta^{k(k'-1)} in S, so c_k is a unit, and c_k maps to k in F. So diag(u,1,..,1) lifts to
diag(c_k,1,...,1) in GL_n(S). Done.
Remark (side matters if one argues differently): Z^* = {+-1} -> F^* is NOT surjective for
p >= 5, so GL(Z) can only contribute determinant +-1; the units must come from S. A proof that
tries to absorb det(h) on the GL(R/I) = GL(Z) side is wrong for p >= 5.
Consequently im(d) = {0} and Delta is injective.

## 4. The maps to K_0(F)
K_0(Z) = Z by rank, K_0(F) = Z by rank (THM-001/002), and Z^n (x) F = F^n, so
K_0(Z) -> K_0(F) is id_Z.
K_0(S) = Z + Cl(S) by (rank, Steinitz class) (C2 + THM-010). The map K_0(S) -> K_0(F),
[P] -> [F (x)_S P], is the rank: by THM-010, P = S^{r-1} + A with A an invertible ideal, and
A/(1-zeta)A = A_m / m A_m = S_m / m S_m = F (m = (1-zeta), A_m free of rank 1 over the DVR S_m),
so dim_F (F (x) P) = r. Hence the map is (r, c) -> r.

## 5. Conclusion
ker(K_0(S) + K_0(Z) -> K_0(F)) = {((r,c), r)} (sign convention irrelevant), and projection to
K_0(S) is an isomorphism of this kernel onto K_0(S). By exactness at K_0(S)+K_0(Z), im(Delta) =
this kernel; Delta is injective (Section 3). The composite K_0(R) -> im(Delta) -> K_0(S) is
exactly f_* (first component of Delta). So f_* : K_0(Z[G]) -> K_0(Z[zeta_p]) = Z + Cl(Z[zeta_p])
is an isomorphism; the Z-component is rank (= [P (x) Q : Q-dim]/... equivalently eps-rank, since
the rank in Z[zeta] of f_*P equals the rank of eps_*P over Z by commutativity of the square).

## Where primality is used
1. Phi_p = 1 + x + ... + x^{p-1} is irreducible / equals (x^p-1)/(x-1), so S = Z[zeta_p] is a
   domain, Dedekind (C2), and ker f = Z N. (For composite n, Z[x]/((x^n-1)/(x-1)) is not a domain
   and the target is not Z[zeta_n].)
2. S/(1-zeta) = Z/p is a FIELD, so SL_n(F) = E_n(F) applies.
3. Every k in {1,...,p-1} is prime to p, so all c_k are units: S^* -> F^* surjective.
(Injectivity of f on I only needs p != 0.)
