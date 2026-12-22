# Review 6 — conventions and basic definitions

| Field | Value |
|---|---|
| Scope | DEF-001, DEF-002, DEF-003, DEF-004, DEF-005, LEM-001 |
| File reviewed | `research/algebraic/00-conventions.md` |
| Date | 2026-12-22 |
| Reviewer | a separate AI agent, not a human |
| Protocol | own proofs written first (`review-6-independent-solutions.md`), then line-by-line comparison |
| Not done | the cited books were not consulted; Lean was not run |

**Summary.** No false statement and no circular step was found. There are three gaps (F2, F4, F5): facts that are used or asserted without the short argument they need. The other findings are imprecisions.

## Transitivity computation, checked symbol by symbol

Hypotheses: (1) $a+d+k=b+c+k$, i.e. $(a,b)\sim(c,d)$; (2) $c+f+l=d+e+l$, i.e. $(c,d)\sim(e,f)$. Both match the definition. Claim: $(a,b)\sim(e,f)$, i.e. $a+f+m=b+e+m$.
Adding (1) and (2):
- left: $(a+d+k)+(c+f+l)=a+f+(c+d+k+l)$;
- right: $(b+c+k)+(d+e+l)=b+e+(c+d+k+l)$.

Each of $a,f,c,d,k,l$ occurs once on the left and each of $b,e,c,d,k,l$ once on the right. The displayed line is **correct**, with witness $m=c+d+k+l$. No cancellation is used. (The smaller witness $d+k+l$ also works; no change needed.)

The accompanying sentence "The witness $k$ is what makes this work without cancellation" is correct. In $M=\{0,1\}$ with $1+1=1$, the relation "$a+d=b+c$" gives $(0,0)\sim(1,1)\sim(0,1)$ but not $(0,0)\sim(0,1)$. Adding this example is optional.

## Findings

### F1 — imprecision — Matrices (row/column notation)
> "$M_n(R)$ acts on column vectors $R^n$ from the left."

Two lines later $R^k$ means row vectors, and elsewhere $R^n$ is the free left $R$-module. For noncommutative $R$, left multiplication by a matrix on columns is right $R$-linear, not left $R$-linear in general. The choice $R^ke$ itself is correct: $r(xe)=(rx)e$, whereas $eR^k$ (columns) is a right module and in general not a left submodule (for $R=M_2(F)$, $e=E_{11}$: $E_{21}e=E_{21}\notin eR$).

**Replacement:** "$M_n(R)$ acts from the left on column vectors, $R^n_{\mathrm{col}}$; this action is right $R$-linear and makes $R^n_{\mathrm{col}}$ a left $M_n(R)$-module. As a left $R$-module, $R^n$ means row vectors; its left $R$-linear endomorphisms are the right multiplications $x\mapsto xa$, $a\in M_n(R)$. $E_{ij}$ denotes the matrix unit, so $E_{ij}E_{kl}=\delta_{jk}E_{il}$."

### F2 — gap — Idempotents and modules (used in DEF-002)
> "Every f.g. projective is isomorphic to one of these."

No proof or citation is given, and the argument that $V(R)$ is a set depends on it. That $R^ke$ is f.g. projective is also only asserted.

**Replacement (append):** "*Proof.* $R^k=R^ke\oplus R^k(1-e)$, so $R^ke\in\mathbf P(R)$. Conversely, if $P\oplus Q\cong R^k$, the projection of $R^k$ onto the copy of $P$ along $Q$ is an idempotent left-linear endomorphism, hence $x\mapsto xe$ for a unique $e\in M_k(R)$ with $e^2=e$, and $P\cong R^ke$. ∎ (Column vectors $eR^k$ form a *right* module.)"

### F3 — imprecision — DEF-001
> "$P$ is f.g. projective iff $P\oplus Q\cong R^n$ for some $Q$ and $n$."

It is unclear whether this is the definition or a known equivalence with the lifting property. Morphisms and the range of $n$ are not stated.

**Replacement:** "$\mathbf P(R)$ is the full subcategory of left $R$-modules whose objects are the finitely generated projective ones. We use the standard characterisation: $P\in\mathbf P(R)$ iff $P\oplus Q\cong R^n$ for some left module $Q$ and some $n\ge0$. (A surjection $R^n\to P$ splits when $P$ is projective; conversely a direct summand of $R^n$ is f.g. and projective.) By symmetry $Q\in\mathbf P(R)$, and $\mathbf P(R)$ is closed under $\oplus$."

The last sentence also supplies two facts used silently later: that $\langle P\oplus Q\rangle\in V(R)$ (DEF-002), and that $K'$, $Q'$ in DEF-004 lie in $\mathbf P(R)$.

### F4 — gap — DEF-003 (addition on $G(M)$ never defined)
> "$G(M)$ is an abelian group with $-([a]-[b])=[b]-[a]$."

The operation is not defined, and its compatibility with $\sim$ (the congruence property) is not mentioned. Reflexivity and symmetry of $\sim$ are also not mentioned.

**Replacement:** "Addition is $([a]-[b])+([a']-[b'])=[a+a']-[b+b']$. It is well defined: adding $a+d+k=b+c+k$ and $a'+d'+k'=b'+c'+k'$ gives $(a+a')+(d+d')+(k+k')=(b+b')+(c+c')+(k+k')$. So $G(M)$ is a commutative monoid with zero $[0]-[0]$, and $(a+b,\,b+a)\sim(0,0)$ shows it is an abelian group with $-([a]-[b])=[b]-[a]$. The map $\iota$ is a monoid homomorphism, and $[a]-[b]=\iota(a)-\iota(b)$, which justifies the notation."

And before "Transitivity:" insert "Reflexivity ($k=0$) and symmetry are immediate."

### F5 — gap — DEF-003 (injectivity of $\iota$)
> "$\iota$ is injective iff $M$ is cancellative."

True, but asserted without argument.

**Replacement (append):** "Indeed $\iota(a)=\iota(b)$ iff $a+k=b+k$ for some $k\in M$. This implies $a=b$ for all $a,b$ exactly when $M$ is cancellative."

The first equivalence is also what LEM-001 (⇒) uses.

### F6 — imprecision — DEF-003 (existence in the universal property)
> "namely $\bar f([a]-[b])=f(a)-f(b)$."

Well-definedness and uniqueness are proved correctly. That $\bar f$ is additive and satisfies $\bar f\circ\iota=f$ is not stated.

**Replacement (add after *Well-definedness*):** "*Homomorphism.* $\bar f$ is additive because $f$ is additive and $A$ is abelian, and $\bar f(\iota(a))=f(a)-f(0)=f(a)$."

### F7 — imprecision — DEF-005 (bimodule structure and descent to $K_0$)
> "$[P]\mapsto[S\otimes_R P]$. This is well defined because $S\otimes_R-$ preserves $\oplus$ and sends $R^n$ to $S^n$, hence f.g. projectives to f.g. projectives."

The right $R$-structure on $S$ is not named, although it matters for noncommutative rings. The formula is given only on the classes $[P]$, and the step from $V$ to $K_0$ is not mentioned. The proof of THM-005 does contain that step and the functor laws, so this is a matter of wording and cross-reference, not of missing mathematics.

**Replacement:** "Here $S$ is the $(S,R)$-bimodule with $s'\cdot s\cdot r=s's\varphi(r)$, so $S\otimes_RP$ is a left $S$-module. The functor $S\otimes_R-$ preserves isomorphisms and finite $\oplus$ and sends $R^n$ to $S^n$, hence f.g. projectives to f.g. projectives. It therefore induces a monoid homomorphism $V(R)\to V(S)$, and $\varphi_*$ is the unique group homomorphism extending it (DEF-003). Compatibility with identities and composition is THM-005. (Used later; not needed for THM-001.)"

### F8 — imprecision — zero ring
> "The zero ring is allowed, and is flagged whenever it is an exception."

Correct; nothing in DEF-001..005 or LEM-001 fails for the zero ring. The value is not recorded.

**Replacement (optional, append):** "Over the zero ring every unital module is $0$, so $V(0)=\{\langle0\rangle\}$ and $K_0(0)=0$."

### F9 — imprecision, outside the reviewed items — "Distinguishing the theories"
> "$K_0^{C^*}(A)$ for operator K-theory (projections in matrices over $A$ modulo Murray–von Neumann or homotopy equivalence)"

Those equivalence classes form a monoid; $K_0^{C^*}(A)$ is its group completion, in the unital case. This does not affect any verdict below.

**Replacement:** "$K^0_{\mathrm{top}}(X)$ for topological K-theory of a compact Hausdorff space (group completion of the monoid of isomorphism classes of vector bundles), $K_0^{C^*}(A)$ for operator K-theory (for unital $A$: group completion of the monoid of projections in matrices over $A$ modulo Murray–von Neumann equivalence, equivalently stable homotopy equivalence; the non-unital case uses the unitization)."

## Points checked with no finding

- DEF-002: neutral element, independence of representatives, associativity and commutativity on classes, and the set-theoretic remark (given F2).
- LEM-001: both directions are correct and complete (given the description of equality in F5). The choice $R^n$ after adding $K'$ is legitimate because $K\in\mathbf P(R)$. $n=0$ is allowed.
- "Every element … $[P]-[R^n]$": $[P\oplus Q']-[Q\oplus Q']=[P]-[Q]$. Correct.
- No circularity: DEF-002 uses DEF-001 and F2; DEF-003 is independent of rings; LEM-001 uses only DEF-003 and DEF-004.
- The Mathlib name `Algebra.GrothendieckAddGroup` was compared with the local source file (read only). The section reference to the book was not checked.

## Verdicts

| Item | Verdict | Findings |
|---|---|---|
| DEF-001 | accepted with minor corrections | F3 |
| DEF-002 | accepted with minor corrections | F1, F2 |
| DEF-003 | accepted with minor corrections | F4, F5, F6 |
| DEF-004 | accepted | none |
| LEM-001 | accepted | none |
| DEF-005 | accepted with minor corrections | F7 |
