# Independent solutions (written before reading the repository)

Reviewer: an AI model (Claude, same model family as the author of the repository notes).
Conventions: rings associative with 1, modules unital left, V(R) = iso classes of f.g. projective
left R-modules under ⊕, K_0(R) = group completion of V(R). Black boxes: THM-001, THM-005, THM-006,
THM-008, linear algebra, structure theorem for f.g. modules over a PID.

General fact used throughout (G). For a commutative monoid M, K_0 = Gr(M); every element is
[a]-[b]; [a]-[b] = [a']-[b'] iff a+b'+t = a'+b+t for some t ∈ M. A monoid homomorphism
φ: M → A into an abelian group extends uniquely to a group hom Gr(M) → A, [a]-[b] ↦ φ(a)-φ(b);
this is the only way to check well-definedness of formulas of the form "[P]-[Q] ↦ ...".
If φ: M → M' is a monoid isomorphism then Gr(φ) is a group isomorphism (functoriality).
Gr(N^k) = Z^k with image of N^k equal to N^k.

---------------------------------------------------------------------------------------------

## THM-002. K_0(Z) ≅ Z via rank

**Step 1 (every f.g. projective Z-module is free of finite rank).** Let P be f.g. projective.
Then P ⊕ P' ≅ Z^s for some P', s, so P is isomorphic to a submodule of Z^s, hence torsion-free
(Z is a domain, so Z^s is torsion-free). By the structure theorem for f.g. modules over the PID Z,
P ≅ Z^r ⊕ T with T torsion; torsion-free forces T = 0. So P ≅ Z^r.
(Hypotheses used: Z is a PID — for the structure theorem — and a domain — for torsion-freeness.
"Finitely generated" is essential: Z^N is not free but is not f.g.; Q is flat, torsion-free, not
projective, and not f.g.)

**Step 2 (rank is well defined, additive, and detects isomorphism).** Define
rk P = dim_Q(Q ⊗_Z P). Q ⊗_Z − commutes with finite direct sums and Q ⊗_Z Z ≅ Q, so
rk(Z^r) = r and rk(P ⊕ P') = rk P + rk P'. Isomorphic modules have isomorphic tensor products,
so rk is a function on iso classes. Hence rk: V(Z) → N is a monoid homomorphism. It is bijective:
surjective since rk Z^r = r; injective since by Step 1 P ≅ Z^{rk P}, so rk P = rk P' implies
P ≅ P'. (Equivalently, this is IBN for Z, deduced here via Q.) Thus V(Z) ≅ N as monoids.

**Step 3 (pass to K_0).** By (G), rk extends uniquely to a group hom
rk: K_0(Z) → Z, [P]-[Q] ↦ rk P − rk Q; well-definedness: if [P]-[Q] = [P']-[Q'] then
P ⊕ Q' ⊕ T ≅ P' ⊕ Q ⊕ T for some T, apply additivity of rk and cancel rk T in Z.
Define s: Z → K_0(Z), n ↦ n[Z] (a group hom since K_0(Z) is abelian). Then
rk(s(n)) = n·rk Z = n, so rk∘s = id. And s∘rk = id: any x = [P]-[Q] equals
[Z^{rk P}]-[Z^{rk Q}] = (rk P − rk Q)[Z] by Step 1 and additivity of [ ]. Hence rk is an
isomorphism with inverse s. Moreover K_0^+(Z) := image of V(Z) = N, and [Z] ↦ 1.

Remark: alternatively rk = (dim) ∘ (i_*) for i: Z → Q, using THM-005 and THM-001; this gives
the hom and surjectivity for free, but injectivity still needs Step 1 (freeness). Without Step 1,
one would only know rk is surjective.

Delicate points: (a) well-definedness via the universal property, not by choosing representatives;
(b) Step 1 is where the PID hypothesis enters, and it is the only non-formal input;
(c) rk needs only Q ⊗ − exact on finite sums, not flatness.

---------------------------------------------------------------------------------------------

## THM-003. K_0 of a finite product of fields

Let R = F_1 × ... × F_k (k ≥ 1; for k = 0, R = 0 and both sides are 0). e_i = standard
idempotents: central, orthogonal, Σ e_i = 1, e_i R = R e_i ≅ F_i as rings (with unit e_i).

**Direct proof.** Any R-module M decomposes as M = ⊕_i e_i M (internal direct sum, since e_i are
central orthogonal idempotents summing to 1; each e_i M is an R-submodule because e_i is central).
R acts on e_i M through the projection π_i: R → F_i (r e_i m = π_i(r) e_i m, identifying F_i
with e_i R), so e_i M is an F_i-vector space; e_i M ≅ F_i ⊗_R M (base change along π_i).
If M is f.g. over R then e_i M = π_i-image is f.g. over F_i, i.e. finite-dimensional.
Conversely any tuple (V_1,...,V_k) of finite-dimensional F_i-spaces gives the f.g. R-module
⊕ V_i, which is projective: V_i ≅ F_i^{d_i} = (e_i R)^{d_i}, a direct summand of R^{d_i}.
An R-linear map M → M' maps e_i M into e_i M' and is F_i-linear there; so M ≅ M' iff
e_i M ≅ e_i M' as F_i-spaces for all i iff dim_{F_i} e_i M = dim_{F_i} e_i M' for all i
(linear algebra / THM-001 at the monoid level). Hence
  δ: V(R) → N^k, [P] ↦ (dim_{F_i} e_i P)_i
is a well-defined monoid isomorphism (additivity: e_i(P ⊕ P') = e_i P ⊕ e_i P').
By (G), K_0(R) → Z^k is an isomorphism, with K_0^+ = N^k, and δ(R) = (dim e_i R)_i = (1,...,1).

**Proof via black boxes.** Induction on k with THM-006 applied to R ≅ F_1 × R', R' = F_2×…×F_k:
need to check that the idempotents of R' correspond to (0,e_2),…,(0,e_k) under the identification,
that e_i P is regarded as an F_i-module via e_i R ≅ F_i, and that THM-001 (dimension) gives the
last step. Note THM-006 as stated is about K_0; for the positive cone one needs the monoid version
(the map V(R1×R2) → V(R1) × V(R2) is a monoid isomorphism), which is what its proof actually gives.

Delicate points: centrality of e_i (here automatic, R commutative); identification of e_i P as an
F_i-module (rather than as an R-module); projectivity of e_i P over F_i is automatic (field), but
over R one must check P f.g. projective ⇒ e_i P f.g. (it is a quotient/summand of P).
Field hypothesis is used for: every module free + dimension classifies (THM-001). Division rings
would work equally well (commutativity of the F_i not needed, but then "e_i central" is still true).

---------------------------------------------------------------------------------------------

## THM-022. Modular cyclic group algebras

Setup: p prime, n = p^a m, a ≥ 0, p ∤ m, k = F_p, C_n = ⟨g⟩.

**(1) F_p[C_n] ≅ F_p[x]/(x^n − 1).** The F_p-algebra map F_p[x] → F_p[C_n], x ↦ g, is surjective
(the g^j span), and kills x^n − 1. Both sides have F_p-dimension n, so the induced map
F_p[x]/(x^n−1) → F_p[C_n] is an isomorphism. (Commutativity of F_p[C_n] holds since C_n is abelian.)

**(2) x^n − 1 = (x^m − 1)^{p^a} in F_p[x].** In a commutative ring of characteristic p,
(u − v)^p = u^p − v^p (binomial coefficients C(p,j), 0<j<p, are divisible by p); iterate a times:
(x^m − 1)^{p^a} = x^{m p^a} − 1. Uses char p and commutativity.

**(3) x^m − 1 is squarefree over F_p.** Its derivative is m x^{m−1}, and m ≠ 0 in F_p because
p ∤ m. gcd(x^m − 1, m x^{m−1}) = 1 since the only irreducible factor of m x^{m−1} is x, and x ∤ x^m −1.
Hence in x^m − 1 = f_1 ⋯ f_r (monic irreducible) the f_i are pairwise distinct. So the hypothesis
"distinct" in the statement is not an extra assumption but a consequence of p ∤ m. (For m = 1:
r = 1, f_1 = x − 1.)

**(4) CRT.** x^n − 1 = ∏ f_i^{p^a}; the f_i^{p^a} are pairwise coprime (distinct monic
irreducibles are coprime in the PID F_p[x], and powers of coprime elements are coprime). By CRT,
A := F_p[x]/(x^n − 1) ≅ ∏_{i=1}^r A_i, A_i := F_p[x]/(f_i^{p^a}).

**(5) Each A_i is local with residue field F_{p^{d_i}}, d_i = deg f_i.** Let f = f_i, e = p^a ≥ 1.
Ideals of A_i ↔ ideals of F_p[x] containing (f^e) ↔ monic divisors of f^e: (f^j), 0 ≤ j ≤ e.
The unique maximal one is (f)/(f^e); so A_i is local. Its residue field is F_p[x]/(f), a field
(f irreducible, F_p[x] PID) of degree d_i over F_p, hence of order p^{d_i}, i.e. ≅ F_{p^{d_i}}
(uniqueness of finite fields of given order). The maximal ideal is nilpotent (f^e = 0).
dim_{F_p} A_i = e·d_i, and Σ_i e d_i = p^a m = n. Check.
When a = 0, A_i = F_p[x]/(f_i) is a field and this is the semisimple case (THM-003).

**(6) K_0.** By THM-006 (inductively, at the monoid level) and THM-008:
V(A) ≅ ∏ V(A_i) ≅ N^r, P ↦ (rank_{A_i} e_i P)_i, where e_i ∈ A are the CRT idempotents and
rank means rank as a free A_i-module (well defined by THM-008, e.g. via the residue field:
rank = dim_{k_i} k_i ⊗ e_i P). So K_0(A) ≅ Z^r with positive cone N^r. [A] ↦ (1,...,1) because
e_i A = A_i is free of rank 1 over A_i. Transfer to F_p[C_n] by the isomorphism in (1) and THM-005.
Delicate: the coordinate is the A_i-rank, NOT dim_{F_p} (which would give e·d_i·rank) and NOT
dim over the residue field of P itself; the order unit is (1,…,1) only with A_i-ranks.
Also the positive cone requires the monoid-level form of THM-006 and THM-008 (V(A_i) ≅ N), not
just the group-level statements.

**(7) Berlekamp count.** Let φ: A → A, u ↦ u^p. φ is F_p-linear: additive by (2), and
φ(cu) = c^p u^p = c u^p for c ∈ F_p (Fermat). The CRT isomorphism is a ring isomorphism, hence
commutes with φ; so ker(φ − id) ≅ ∏ ker(φ_i − id), φ_i the Frobenius of A_i.
Claim: {u ∈ A_i : u^p = u} = F_p·1. ⊇ by Fermat. ⊆: if u^p = u, its residue ū ∈ k_i satisfies
ū^p = ū, so ū ∈ F_p (roots of X^p − X in a field are exactly the p elements of the prime field),
say ū = c. For c' ∈ F_p, c' ≠ c, u − c' has nonzero residue, hence is a unit (A_i local).
Since X^p − X = ∏_{c'∈F_p}(X − c') in F_p[X] and A_i is commutative,
0 = u^p − u = ∏_{c'}(u − c') = (unit)·(u − c), so u = c.
A_i ≠ 0 so F_p → A_i is injective, dim 1. Hence dim_{F_p} ker(φ − id) = r.
Note this holds for the NON-squarefree polynomial x^n − 1 (Berlekamp's count of distinct
irreducible factors does not need squarefreeness; only the factorization algorithm's splitting
step usually assumes it). Uses: commutativity, char p, locality of A_i.

**(8) Idempotents.** In a commutative ring ∏ A_i, idempotents are tuples of idempotents.
A local ring has only 0, 1: if e^2 = e then e + (1−e) = 1 ∉ m, so one of e, 1−e is a unit,
and e(1−e) = 0 forces the other to be 0. A_i ≠ 0 so 0 ≠ 1. Hence exactly 2^r idempotents.
(Alternative: idempotents satisfy e^p = e, so they lie in ker(φ − id) ≅ F_p^r, whose idempotents
are {0,1}^r; this also gives 2^r.)

**Formula for r.** r = Σ_{d | m} φ(d)/ord_d(p) (Φ_d splits over F_p into φ(d)/ord_d(p)
irreducibles of degree ord_d(p), for p ∤ d). Not needed for the theorem.

Hypotheses summary: p prime (Fermat, binomial divisibility, F_p a field); p ∤ m (separability);
F_p[x] PID (CRT, ideal description, irreducible ⇒ maximal); commutativity of C_n.
Counter-checks: if one drops p ∤ m in the statement "x^m−1 = ∏ distinct f_i" it fails
(e.g. p=2, m=2: x^2−1 = (x+1)^2). If p | m were allowed, the formula n = p^a m with p∤m is just
the unique decomposition, so no case is missed. If the base field were F_q (q = p^s) instead of
F_p, the Berlekamp kernel would be F_q-points, and ker(φ − id) would be an F_p-space of dimension
r·? — one must use the q-power Frobenius; the claim is specific to F_p with u ↦ u^p.
