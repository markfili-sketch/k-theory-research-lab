# Review of THM-023 (Rim: K_0(Z[C_p]) = K_0(Z[zeta_p]) = Z + Cl(Z[zeta_p]))

Reviewer: an AI reviewer, **the same model family as the author**. Treat this as
an AI review, not an independent human review. An independent solution was written first
(`/tmp/review5/independent-solution.md`) before reading the note.

Files read: `research/algebraic/THM-023-rim.md` (all 57 lines); `THM-010-dedekind.md` lines 1-43
(convention, LEM-006..LEM-010, THM-010); the LEM-004 line of `THM-012-K1-and-higher.md`;
`literature/search-log.md` entries 7 and 13.

## Verdict: **accepted with minor corrections**

The proof structure matches the independent solution: Milnor square R -> S, R/I = Z, S/I = F_p;
Mayer-Vietoris (C1); trivial double cosets via cyclotomic units + SL = E; the maps to K_0(F_p)
are rank; kernel projects isomorphically onto K_0(S). The double coset sides are correct
(GL(S) acts on the left, GL(Z) on the right, and the factorisation gamma = d̄·ε̄ has the GL(S)
factor on the left). I found no error that breaks the result. Two steps are gaps relative to the
repository's own foundations (F1, F2); the rest are imprecisions.

## Findings

**F1 — gap (hidden hypothesis on "Dedekind").** Line 49: "C2 ($\mathbb Z[\zeta_p]=\mathcal O_{\mathbb Q(\zeta_p)}$, hence Dedekind) is standard algebraic number theory".
THM-010 uses the definition "domain, not a field, in which every nonzero ideal is invertible" and
states explicitly that the equivalence with "noetherian, integrally closed, dimension 1" is
"*not used here*". Rings of integers are Dedekind in the latter sense by the standard theorems.
So THM-023 needs one more input: the equivalence, or invertibility of ideals in O_K proved
directly. *Fix:* state C2 as "every nonzero ideal of Z[zeta_p] is invertible". Justify it as
Z[zeta_p] = O_{Q(zeta_p)} plus the classical equivalence, and list both in the Depends/Proof rows.

**F2 — gap (local freeness not available from the cited lemma).** Line 41: "$P\otimes_S\mathbb F_p$ has $\mathbb F_p$-dimension equal to the rank of $P$, since $P$ is locally free of constant rank (LEM-005: $P\cong S^{r-1}\oplus\mathfrak a$)."
LEM-005 is the Steinitz decomposition. It says nothing about local freeness, and THM-010 avoids
localisation at primes (it localises only at R\0). The missing fact is dim_F(a/(zeta-1)a) = 1
for a nonzero ideal a. *Fix (using only repository lemmas):* let m = (1-zeta)S, which is maximal.
By LEM-009 there is alpha with b = alpha·a ⊆ S and b + m = S, and b ≅ a by LEM-007. Then
m b = m ∩ b (as in LEM-002, since m + b = S), so b/mb = b/(b ∩ m) ≅ (b+m)/m = S/m = F_p.
Together with LEM-005 this gives dim = r.

**F3 — imprecision (injectivity of π on I: transfer from Z[x] to R omitted; irreducibility not needed there).** Line 27: "It is injective because $\ker\pi=\Phi R$, and $(x-1)\mathbb Z[x]\cap\Phi\mathbb Z[x]=(x^p-1)\mathbb Z[x]$ ... ($\Phi$ is irreducible and $\Phi(1)=p\ne0$)".
(a) The step from the Z[x] statement to "I ∩ ΦR = 0 in R" is not written out. Lift a = (x-1)f =
Φh mod (x^p-1). Then (x-1)(f - Φk) = Φh, so the lift lies in the intersection, hence in (x^p-1).
(b) Coprimality only needs x-1 ∤ Φ, i.e. Φ(1) ≠ 0. Irreducibility of Φ is not used here.
*Simpler fix:* gN = N gives rN = ε(r)N. If rN ∈ I then pε(r) = 0, so rN = 0.
The "where p prime is used" list should not suggest that primality is needed here.

**F4 — imprecision (S = Z[x]/(Φ) asserted without justification; an extra uncited input).** Line 21: "so $x^p-1=(x-1)\Phi$ and $S=\mathbb Z[x]/(\Phi)$."
This needs Φ to be the minimal polynomial of ζ_p (irreducibility of Φ_p, e.g. Eisenstein at
x+1), plus Gauss's lemma so that the kernel of Z[x] -> Z[ζ] is ΦZ[x]. This input is not C1 or C2.
So line 6, "complete modulo two cited inputs", undercounts. *Fix:* cite or prove irreducibility
of Φ_p (a 3-line Eisenstein argument) and say that it is used at line 21.

**F5 — imprecision (double-coset argument depends on a side convention read only by extraction).** Lines 37-38: "Every elementary matrix ... lifts to $e_{kl}(c)\in E_n(\mathbb Z)\subseteq GL_n(\mathbb Z)$ ... Hence $\gamma=\bar d\cdot\bar\varepsilon$ with $\bar d$ in the image of $GL(S)$ and $\bar\varepsilon$ in the image of $GL(\mathbb Z)$."
This is correct for GL(S)\GL(F_p)/GL(Z) as written at line 32. But line 48 says C1 was read only
through an automated extraction. A side-independent argument costs nothing: elementary matrices
also lift to E_n(S), since S -> F_p is onto. So GL_n(S) -> GL_n(F_p) is surjective, and the
double coset space is a point under either convention. Alternatively, E_n(F_p) is normal in
GL_n(F_p), so d̄ε̄ = (d̄ε̄d̄^{-1})d̄. *Fix:* add one sentence. Also replace "Every double coset is
trivial" by "there is exactly one double coset, so im ∂ = {0}". Note that GL(Z) alone could not do
the job, because Z^× = {±1} does not surject onto F_p^× for p ≥ 5.

**F6 — imprecision (rank on Z[G] undefined).** Line 43: "$\tilde K_0(R)=\ker(\mathrm{rk})\cong\mathrm{Cl}(S)$" (also line 17).
R = Z[G] is not a domain, and the note defines no rank on K_0(R). *Fix:* define rk on K_0(R) as
the rank of Z ⊗_R P, via the augmentation. This equals rk_S(π_*P) by commutativity of the square.
Alternatively define K̃_0 = K_0/Z·[R]. Either way, check that it agrees with the convention in
`00-conventions.md`, which does not define K̃_0 (grep found nothing).

**F7 — imprecision / unsupported claim.** Line 55: "For composite $n$ the square for $\mathbb Z[C_n]$ is different and the result is false in general."
No example or source is given. "The result" is also ambiguous. To my knowledge, for small
composite n (for example 4 and 6) both K̃_0(Z[C_n]) and Cl(Z[ζ_n]) vanish, so the naive analogue
holds there. A genuine counterexample needs outside facts. One example is n = 46: K̃_0(Z[C_46])
surjects onto K̃_0 of the maximal order, which contains Cl(Z[ζ_23]) ⊕ Cl(Z[ζ_46]), of order 9.
But Cl(Z[ζ_46]) has order 3, using h(Q(ζ_23)) = 3. *Fix:* delete the sentence, or replace it with a
sourced counterexample. Do not assert it unsourced.

**F8 — imprecision (source pinpoints not marked as extraction-only in the metadata).** Line 11: "Source | Weibel II Ex. 2.9 "Rim squares", pp. 15–16 (the statement and the hint); II Thm. 2.9, p. 13 (C1)."
search-log entry 13 says these were obtained "through an automated extraction tool (paraphrase
plus short quotes; not checked by eye)". Line 48 qualifies only "exact hypotheses" of C1. The
pinpoints (page numbers and the labels "Ex. 2.9" and "Thm. 2.9") are presented unqualified.
Two different items both numbered 2.9 in the same chapter is also suspicious under a shared
numbering scheme. *Fix:* add "(pinpoints from automated extraction, not checked by eye)" to line 11.
Verify the labels and pages against the PDF by eye before calling them checked.
This complies with the AGENTS.md rule on pinpoints only if it is flagged in this way.

**F9 — style.** Line 37 cites LEM-004 and line 41 cites LEM-005, but line 10 ("Depends on")
lists only THM-001, THM-002, THM-010, C1, C2. *Fix:* add LEM-004 (THM-012), LEM-005, and
LEM-007/LEM-009 if F2's fix is adopted.

## Checks with no finding
- Milnor square hypotheses: I = (x-1)R maps isomorphically onto the ideal (ζ-1)S. The quotients
  are Z and Z/Φ(1) = F_p. Both verified.
- K_0(Z) -> K_0(F_p) is id_Z under the rank isomorphisms. Correct.
- The kernel is {(ξ, rk ξ)}, the projection is an isomorphism, and the composite is π_*. Correct.
  Surjectivity follows from exactness.
- The cyclotomic unit computation (line 34) and its image i in F_p (line 35) are correct.
- Primality uses (lines 50-53): correct, but see F3 and F4. Irreducibility is needed for
  S = Z[x]/(Φ) = Z[ζ_p], not for injectivity on I.
- No circularity found: THM-010 and LEM-004 do not depend on THM-023.
