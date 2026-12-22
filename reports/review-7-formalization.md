# Review 7: faithfulness of the new Lean statements, and the second proof of THM-023

AI review, not a human review. My own proof of the patching proposition was written first (`review-7-independent-solution.md`). The repository was only read; no `lake build` was run. I elaborated a scratch file with the lemmas proposed below against the existing compiled files: the lemmas proposed in F1, F2, F4, F5 and F13 compile, and eight of the main declarations use only `propext`, `Classical.choice`, `Quot.sound`.

**Overall.** No false mathematical statement and no circular step. No vacuous hypothesis, no wrong definition, and no `sorry`, `native_decide` or added axiom in the source. The findings are missing characterizing lemmas, docstrings or status texts that say more than the declarations, and small omissions in the written proof.

**Limit.** `Rim.lean` was not compiled when I read it (no compiled file). Its statements were read, not checked by the kernel. "Compiled" for THM-023 holds only once that build passes.

**Follow-up (author, same day).** All findings were applied. The lemmas asked for in F1–F6 and F13 are in `Coordinates.lean`, `K1.lean`, `MilnorSquare.lean` and `Rim.lean`; `Rim.lean` now compiles. These lemmas, added after this review, were not reviewed again. The limits in F7 and F11 are stated in the registry.

## Verdicts

| Item | Verdict |
|---|---|
| THM-023, second proof | correct, not circular; F8, F9 |
| `Split` | faithful; `stable_of_cls_eq` is the nontrivial half of LEM-001 |
| `RingIso` | faithful; `K0.ringEquiv` described only on $[R]$ (F1); `V.piFin` only on the regular module (F3) |
| `LocalNC` (THM-008) | faithful; $[P]\mapsto n$ for $P\cong R^n$; F14 |
| `Semisimple` (THM-011a, THM-003) | correct; indexing of the simples not stated (F6) |
| `Functor` (THM-005, 006) | faithful: `Ext` is $S\otimes_{\mathbb Z}P$ modulo $sf(r)\otimes p-s\otimes rp$, with its universal property; F10, F14 |
| `CyclicAlgebra` (THM-011b, 022) | correct; `CyclicAlgebra` is $k[C_n]$, `numFactors` counts distinct monic irreducible factors; F2, F3, F4, F7 |
| `K1` (THM-012) | faithful: the transition map $1+E(A-1)E^T$ is $\mathrm{diag}(A,1)$, `K1` is the abelianization of the colimit, value $\det A$; F5, F10 |
| `Dedekind` (THM-010) | faithful; `_ideal` and `_fst` describe the isomorphism; F11 |
| `InvertibleIdeal` (EX-001) | faithful, order exactly 2; F10 |
| `MilnorSquare` | `IsMilnorSquare` is exactly the fibre product with both maps to $k$ onto; F13 |
| `Rim` | statements faithful (read only); F1, F2 |
| Formalization texts, paper, registry | F7, F8, F11, F12 |

## Second proof, line by line

- *Lifting:* correct. $c(x)=C\,p(x)$ with $C$ a square matrix; $c$ onto makes $C$ onto, hence invertible.
- *Patching:* correct.
- *Surjectivity:* correct. "Hence injective" needs $S$ commutative: a surjective endomorphism of a finitely generated module is injective. My proof gets this half without lifting units, from general Milnor patching; the assumption is not wrong, only stronger than needed.
- *Injectivity:* correct. $c$ is onto because $b$ and $q$ are; $b$ is onto because $\varepsilon$ is (from $p$ onto); $z-b(u)\in(\ker q)^m$ because $q(b(u))=c(s)=q(z)$.
- *Application:* the fibre product and $q_*$ are correct; for the units see F9.

## Findings

**F1 (gap), `RingIso.lean`, `Rim.lean`.** `K0.ringEquiv e` is described only on $[R]$. Nothing says that it is $[P]\mapsto[S\otimes_RP]$, i.e. `K0.map e`. `K0.semisimple` and `K0.rimClassGroup` pass through it, so `K0.rimClassGroup` is not shown to be the Steinitz isomorphism composed with an induced map. *Fix:* add `K0.ringEquiv_eq_map` (proof in `Check.lean`).

**F2 (gap), `CyclicAlgebra.lean`, `Rim.lean`.** The docstrings say "the generator goes to $X$" and "$g\mapsto\zeta$", but no lemma states it, and THM-023 is about that map. *Fix:* add `cyclicEquiv_gen` (proof in `Check.lean`), then `rimπ (of cycGen) = root`, and the image of the root under `cycIntEquiv`.

**F3 (gap), `RingIso.lean`, `Semisimple.lean`, `CyclicAlgebra.lean`.** `V.piFin`, `K0.localProduct`, `K0.piDivision` and `K0.cyclicAlgebra` have no lemma for a general $[P]$. The regular class and the cone fix the isomorphism only up to a permutation of the coordinates. THM-022 is stated for the explicit map $\rho[P]=(\mathrm{rank}\,L_i\otimes P)_i$, and THM-003 for $(\dim e_iP)_i$. *Fix:* prove that coordinate $i$ is `K0.equivIntLocalNC (L i)` applied to `K0.map` of the $i$-th projection, or state in the notes that only the regular class and the cone are formalized.

**F4 (imprecision), `CyclicAlgebra.lean`, header.** It gives the regular class and the cone for `K0.quotientPoly`; no such lemmas exist. *Fix:* add `K0.quotientPoly_regular` and `_cone`, each one line from `K0.localProduct`.

**F5 (imprecision), `K1.lean`.** That `stab` is $\mathrm{diag}(A,1)$ is only in a docstring. It is true. *Fix:* add the entry lemma (`stabMat_castLE` in `Check.lean`), and the other entries.

**F6 (gap), `K0.semisimple`; paper, THM-011a.** Lean gives *some* decomposition with *some* $\theta$, and says that the simples are exactly the modules with $\theta[P]$ a basis vector. It does not say that the column module $D_i^{n_i}$ of the $i$-th factor goes to $e_i$, nor treat a *given* decomposition, as THM-011a does. *Fix:* add the value on the $i$-th column module, or say this in the note and in the paper.

**F7 (gap), THM-011b and THM-022: `results.json`, the `.md` tables, paper.** Only the coset count is listed as not formalized. Also missing in Lean: for $p\nmid n$, that the factors are the fields $\mathbb F_{p^{d_i}}$; the residue fields and dimensions; the $2^r$ idempotents; non-semisimplicity for $a\ge1$; the map $\rho$ (F3). `numFactors_modular` proves equal *numbers* of factors, while its docstring and the file header say "the same distinct irreducible factors". *Fix:* list these, and correct the docstrings or prove equality of the `primeFactors` sets.

**F8 (error in a status), THM-023: `results.json`, `THM-023-rim.md`, generated tables.** The review field cites review 5, which read only the first proof. The second proof is newer. *Fix:* "review 5 (first proof); review 7 (second proof)".

**F9 (imprecision), `THM-023-rim.md`, second proof.**
(a) "Only the identification with $\mathbb Z\oplus\mathrm{Cl}(S)$ needs C2, C3": the identification $\mathbb Z[x]/(\Phi)\cong\mathbb Z[\zeta_p]$ already uses C3, and the units are taken from step 3, which works in $\mathbb Z[\zeta]$ with fractions. *Fix:* use $\sum_{l<i}x^l\cdot\sum_{l<j}x^{il}=\sum_{l<ij}x^l\equiv1\pmod\Phi$ for $ij\equiv1\pmod p$, as in Lean, and mention C3 for $S\cong\mathbb Z[\zeta_p]$.
(b) Say that "surjection, hence injective" uses $S$ commutative.
(c) Say that $\pi,\varepsilon$ are onto, so $a,b,c$ are.
(d) Cite LEM-001 for "after adding a free module".

**F10 (error in docstrings).**
- `Functor.lean` header: `K0.map_fst` and `K0.map_snd` do not exist; the declaration is `K0.prodEquiv_eq_map`.
- `InvertibleIdeal.lean` header: "also used for $\mathbb Z[C_p]$ in `Rim.lean`" is false, `Rim.lean` neither imports nor uses it. The name is `KTheoryLab.invertible_of_mul_eq_span`, not `Ideal.…`.
- `K1.lean` header: "$\mathrm{diag}(a,a^{-1},1)$ is a commutator" is not used; the proof conjugates by permutation matrices.

**F11 (imprecision), THM-010: `results.json`, paper.** The registry statement includes LEM-002 and LEM-005..010, and the note says "compiled". In Lean, LEM-002 is proved for comaximal ideals and in $K_0$; LEM-005 only in $K_0$, not as $P\cong R^{r-1}\oplus\mathfrak a$; LEM-010 is replaced. The paper states the theorem for "every nonzero ideal invertible", while Lean uses Mathlib's `IsDedekindDomain`; the equivalence is not proved in the repository. *Fix:* say both.

**F12 (error in status texts).**
- `ROADMAP.md`, and the top line of `RESEARCH_STATE.md`: "every result proved in `research/algebraic/` is compiled" is false. See LEM-004, LEM-010, F7, and the exceptions `RESEARCH_STATE.md` itself lists. *Fix:* "every main theorem, with the exceptions listed".
- `RESEARCH_STATE.md`, line 142: a leftover `CHECKS_PLACEHOLDER`.
- `THM-002-004-first-examples.md`, line 3: "THM-002, THM-003 self-review only. No formalization yet" contradicts the registry.

**F13 (imprecision), `MilnorSquare.lean`; paper sketch.** `K0.milnorEquiv` and `K0.rim` have no lemma saying that they equal `K0.map π`; it holds by `rfl`. The header says "a projective $P$ with $Z\otimes P$ free is the patch", while `free_of_free` also assumes $S\otimes P$ free. The paper sketch never says where injectivity of $K_0(Z)\to K_0(k)$ is used. *Fix:* add the `rfl` lemmas, correct the header, and add to the sketch that a class killed in $K_0(S)$ is killed in $K_0(Z)$, so both base changes are free after adding a free module.

**F14 (imprecision), universes and "local".** `K0.map` needs $R$ and $S$ in the same universe; "arbitrary rings" should say so once. `LocalNC.lean` asserts, but does not prove, that Mathlib's `IsLocalRing` is equivalent to having a unique maximal left ideal, which is the definition THM-008 uses. It is true. *Fix:* one sentence for each.
