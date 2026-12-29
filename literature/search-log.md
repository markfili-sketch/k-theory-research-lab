# Literature search log

Each entry: date, query, where, what was found, access level (full text / abstract / catalogue / indirect), limits.

## 2026-12-21 — sources for THM-001 … THM-004 (session /initialize)

| # | Query | Where | Found | Access | Limits |
|---|---|---|---|---|---|
| 1 | `Weibel "The K-book" Graduate Studies in Mathematics 145 AMS ISBN` | web search | REF-001; author page with chapter list and PDF | author page (chapter list) | PDF not read in this session; example numbers not checked |
| 2 | `Rosenberg "Algebraic K-theory and its applications" GTM 147` | web search | REF-002, catalogue records | catalogue | full text not accessed; DOI unverified |
| 3 | `Kaplansky 1958 "Projective modules" Annals of Mathematics 68 372-377` | web search → Stacks Project bibliography | REF-004 | secondary bibliography | paper not read |
| 4 | Mathlib Grothendieck group / K0 | web search + raw source at tag v4.37.1 | REF-005 | full source | no `K₀(R)` of a ring found in Mathlib at this tag (absence of a search hit is not proof) |
| 5 | `Milnor "Introduction to Algebraic K-Theory" Annals of Mathematics Studies 72` | web search | REF-003 | publisher/catalogue | full text not accessed |
| 6 | `алгебраическая К-теория группа K0 проективные модули поле учебник` (Russian) | web search | Great Russian Encyclopedia entry "Алгебраическая K-теория" (bigenc.ru), Encyclopedia of Mathematics "Algebraic K-theory", a RUDN journal survey | search listing only | nothing read in full; no new primary source for THM-001 |

Not done yet: arXiv and zbMATH Open searches were not run in this session (arxiv.org and zbmath.org are outside this environment's network allowlist; web search listings only). To be done in the /literature session for M2.

## 2026-12-21 (evening) — pinpoints for M2–M7

| # | Query / URL | Found | Access | Limits |
|---|---|---|---|---|
| 7 | Weibel, Ch. II PDF (author's site) | II Ex. 2.1.2 ($K_0(M_n(F))$, index $n$), p. 6 product paragraph at the end of Ex. 2.1.3 (Ex. 2.1.3 itself: flasque rings; corrected 2026-12-22 after external reading), Ex. 2.1.4 (semisimple), Cor. 2.6.3 ($K_0\cong H_0\oplus\mathrm{Pic}$, 1-dim. noetherian), Cor. 2.7.1 + Ex. 2.7.2 (Morita), §2 unnumbered paragraph (fields, local rings, PIDs), stable isomorphism criterion | full text, read through an automated extraction tool (quotes checked against its output, not by eye) | last ~17% of the PDF not read |
| 8 | Weibel, Ch. III PDF | III Def. 1.1 ($K_1$), Ex. 1.1.2 ($K_1(F)=F^\times$), Ex. 1.1.4 (matrices), Lemma 1.3.3 (Whitehead), Ex. 1.3.5 (Euclidean, $K_1(\mathbb Z)$), Prop. 1.6.4 (Morita) | same | Matsumoto's theorem number not found in the read part |
| 9 | `Swan 1962 "Vector bundles and projective modules"` → ams.org | REF-007 with DOI, MR | publisher metadata | theorem text not read |
| 10 | `Rørdam Larsen Laustsen ... Student Texts 49` → cambridge.org | REF-009 | publisher preface page | series number from secondary listing |
| 11 | `Atiyah "K-theory" Benjamin 1967; Blackadar MSRI 5` | REF-006 (catalogue), REF-010 (Springer) | catalogue / publisher | full texts not read |
| 12 | `Quillen 1972 ... finite field` → MaRDI portal | REF-008 DOI, zbMATH id | catalogue | volume/pages unverified |

## 2026-12-22 — Rim's theorem (issue #17)

| # | Query / URL | Found | Access | Limits |
|---|---|---|---|---|
| 13 | Weibel, Ch. II PDF, search for "Rim", $\mathbb Z[C_p]$, $\mathbb Z[\zeta]$ | II Ex. 2.9 "Rim squares" (pp. 15–16): $\mathbb Z[G]\to\mathbb Z[\zeta]$ induces $K_0(\mathbb Z[G])\cong K_0(\mathbb Z[\zeta])$ for $G$ cyclic of prime order, hence $Wh_0(G)\cong\mathrm{Pic}(\mathbb Z[\zeta])$; hint: Milnor square with quotients $\mathbb Z$, $\mathbb F_p$ and cyclotomic units. II Thm. 2.9 (Mayer–Vietoris, p. 13): exact $GL(S/I)\to K_0(R)\to K_0(S)\oplus K_0(R/I)\to K_0(S/I)$ for a Milnor square, image of $\partial$ = double cosets $GL(S)\backslash GL(S/I)/GL(R/I)$ | full text through an automated extraction tool (paraphrase plus short quotes; not checked by eye) | Rim's 1959 paper itself not accessed; the fact that $\mathbb Z[\zeta_p]$ is the ring of integers of $\mathbb Q(\zeta_p)$ not checked against a source |

## 2026-12-22 — other formalizations and tables (EXP-005)

| # | Query / URL | Found | Access | Limits |
|---|---|---|---|---|
| 14 | GitHub search: `k-theory lean`, `algebraic k-theory formalization`, `K-theory language:Lean`, `GrothendieckAddGroup Projective language:Lean`, `k-theory agda`, `K理论`; web search in English and Chinese | REF-011 (Tau Ceti), quillen-k-theory, KMilnorWitt, DanGrayson/Ktheory; nothing relevant in Chinese or in Agda | Tau Ceti: source read in a clone; quillen-k-theory: documentation; the others: descriptions | GitHub code search covers default branches only; Gitee not searched directly |
| 15 | oeis.org A000927, A055513 | relative class numbers of $\mathbb Q(\zeta_p)$ for 38 primes; remark on two misprints in Washington's table | pages read through an extraction tool; all terms from $p=3$ recomputed in EXP-005 | Washington's book not read |

## 2026-12-23 — meaning of $K_0$ for forwarded messages (THM-024)

| # | Query / URL | Found | Access | Limits |
|---|---|---|---|---|
| 16 | `Franks "Flow equivalence of subshifts of finite type" 1984` → cambridge.org; arXiv 1510.00326 | REF-012, REF-014 (Theorem 2.20 states Franks' theorem) | Franks: metadata and start of the abstract; arXiv: text through an extraction tool, last 10% not read | Franks' own proof and wording not read |
| 17 | `Ara Moreno Pardo "Nonstable K-theory for graph algebras" confluence lemma` | REF-013: Lemma 4.3 (common successor), Remark 6.7 ($M_E\setminus\{0\}$ is a group) | text through an extraction tool | - |
| 18 | `abelian sandpile chip-firing graph monoid Leavitt path algebra K_0` | arXiv 2409.00289, 2112.09218, 2412.05814 relate sandpile monoids and Leavitt path algebras | 2409.00289 through an extraction tool, the others as search listings | no text found that reads the group as forwarded messages; one search proves nothing about novelty |

## 2026-12-26 — university exams and exercise sheets (THM-025 to THM-028)

| # | Query / URL | Found | Access | Limits |
|---|---|---|---|---|
| 19 | web search in English, German and Russian: algebraic K-theory exercise sheet; K-theory exam; qualifying exam with projective modules; `Übungsblatt algebraische K-Theorie`; `К-теория экзамен группа Гротендика`; Cambridge Part III K-theory paper | documents listed with links in `reports/university-questions-2026-12-26.md` | text through an extraction tool | selection, not a survey; no licence seen in the documents, so nothing is copied |
| 20 | oeis.org A038538 | number of semisimple rings with $n$ elements, terms 1 to 99 | page through an extraction tool; all 99 terms recomputed in EXP-007 | - |

## 2026-12-26 — random cokernels and public networks (EXP-008, EXP-009)

| # | Query / URL | Found | Access | Limits |
|---|---|---|---|---|
| 21 | `Wood "Random integral matrices and the Cohen-Lenstra measure" cokernel` → arXiv 1504.04391 | REF-015, Theorem 1.2 and Corollary 3.4: limit law of the cokernel of random integral matrices with independent balanced entries | text through an extraction tool | proof not read |
| 22 | snap.stanford.edu: email-Eu-core, wiki-Vote, p2p-Gnutella04, p2p-Gnutella08 | edge lists; description of email-Eu-core (an edge means at least one email sent) | files downloaded, checksums in `lab/get-data.sh` | no licence seen on the pages, so the files are not stored here |

## 2026-12-26 — which parts of higher K-theory already exist in Lean (THM-029, THM-030)

| # | Query / URL | Found | Access | Limits |
|---|---|---|---|---|
| 23 | Weibel, Ch. III PDF, search for dual numbers, nilpotent and radical ideals | III Lemma 2.4 ($K_1(R,I)=1+I$, $R$ commutative, $I$ radical), Ex. 2.7 (splitting) | first 100000 characters of the text through an extraction tool | rest of the chapter not searched |
| 24 | clones of TauCetiProject/TauCeti (6b49947, 2026-12-25) and kangxyz/quillen-k-theory (c561118, 2026-10-29); text search in Mathlib v4.37.1; GitHub code search `StableRange`, `HasStableRange`, `DualNumber K1` | Tau Ceti: $K_1$, Bass stable range and stability, Steinberg group, $K_2$, Matsumoto, $K_2(\mathbb Z)$, $K_2(\mathbb Q)$. quillen-k-theory: Q-, S- and plus constructions, $K_2$ of finite fields. google-deepmind/formal-papers: stable range. Closest to THM-029: Tau Ceti computes $K_1(k[\varepsilon])/K_1(k)\cong k$ for a field $k$ (`Pullback/Cokernel.lean`) | sources searched and partly read, nothing compiled | THM-029 for a general commutative ring and THM-030 were not found; a text search does not prove absence |

## 2026-12-26 — sources of THM-024, unweighted and weighted

| # | Query / URL | Found | Access | Limits |
|---|---|---|---|---|
| 25 | arXiv math/0412243 (REF-013), read again | Lemma 4.3: confluence for the graph monoid of a row-finite graph. Remark 6.7, third case: for a finite cofinal graph in which every simple loop has an exit, $M_E\setminus\{0\}$ is a group | text through an extraction tool | Remark 6.7 is a sketch that cites another paper, not read; THM-024 has its own proof |
| 26 | arXiv 2112.09218 (REF-016) | Definition 2.7 and Lemma 3.1: confluence for monoids of weighted graphs; the proof refers to REF-013 for the unweighted case | text through an extraction tool | proof not read in full |

## 2026-12-27 — nilpotent ideals (THM-031, THM-032), and a correction

| # | Query / URL | Found | Access | Limits |
|---|---|---|---|---|
| 27 | Tau Ceti (d89d081, 2026-12-27): text search for `jacobson`, `IsNilpotent`, `principalUnitGroup`, `FG` near $K_1$; Mathlib v4.37.1: `nilradical` with `FG` | **Correction of entry 24:** `GeneralLinearGroup/Stable/Ideal/Units.lean` and `Determinant.lean` prove that $1+I\to K_1(R,I)$ is onto, $SK_1(R,I)=1$ and $K_1(R,I)\to K_1(R)$ is injective for $I$ in the Jacobson radical. They were already there at the commit searched in entry 24 and were missed. THM-029 is an easy consequence, so it is not a new formal result in substance | sources read in a clone, not compiled | no statement on finite generation of $K_1$ (THM-030, THM-032) found; a text search does not prove absence |

## 2026-12-28 — units of finitely generated rings (THM-033, THM-034)

| # | Query / URL | Found | Access | Limits |
|---|---|---|---|---|
| 28 | web search for Roquette 1958 → eudml.org doc 146429; arXiv 1107.5756 | bibliographic data (REF-017); the statement "the unit group of a domain finitely generated over $\mathbb Z$ is finitely generated", attributed to Roquette (REF-018) | catalogue page and an automated extraction of the preprint | Roquette's paper not read. arXiv 1905.01862 was looked at for the criterion with the nilradical (THM-034): it has the sequence $1\to1+N\to A^*\to(A/N)^*\to1$, not the criterion |
| 29 | Tau Ceti (d89d081), Mathlib v4.37.1, quillen-k-theory (c561118): text search `Roquette`, `S-unit`, `Group.FG`/`Monoid.FG` of units; web search for a Lean formalization | Tau Ceti: $S$-units of Dedekind domains with finite class group (`DedekindDomain/SInteger/Unit.lean`) and of function fields over a finite field (`HolomorphyRing/Unit.lean`). Mathlib: Dirichlet's unit theorem | sources searched, nothing compiled | the general theorem (THM-033) and THM-034 were not found; a text search does not prove absence |

## 2026-12-28 — $SK_1$ (THM-035, THM-036)

| # | Query / URL | Found | Access | Limits |
|---|---|---|---|---|
| 30 | Tau Ceti (5b28ce2a5, 2026-12-28), text search `SK₁`, `specialAlgebraicK1`, `mennicke`; quillen-k-theory (c561118) and Mathlib v4.37.1, same words | Tau Ceti: $SK_1=1$ for Euclidean domains (`DeterminantK1.lean`); Mennicke symbols, $C_I\cong SK_1(A,I)$ for Dedekind $A$ (`RelativeK1/Equiv.lean`); $SK_1(A,I)$ is killed by the number of roots of unity for localizations of rings of integers (`MennickeSymbol/Exponent.lean`), after Bass–Milnor–Serre, Publ. IHÉS 33 (1967) | sources searched and partly read, nothing compiled | $SK_1(\mathcal O_K)=1$ and $SK_1(R)\cong SK_1(R/I)$ were not found as statements; a text search does not prove absence |

## 2026-12-28 — note on the finite generation of $K_1$ (THM-037)

| # | Query / URL | Found | Access | Limits |
|---|---|---|---|---|
| 31 | Weibel, K-book PDF: Ch. III (fundamental theorem, finiteness of $SK_1$), Ch. I §3 (units–Pic, cusp) | III Thm. 3.6 ($K_1(R[t,t^{-1}])$); III Ex. 1.3.6 (Bass–Milnor–Serre: $SK_1=0$ for integrally closed subrings of number fields); III Variant 2.5.1 (smooth affine curves over finite fields); I Thm. 3.10 (units–Pic); I Ex. 3.10.1 ($\mathrm{Pic}$ of the cusp over a field $k$ is $k$) | through an extraction tool, first 100000 characters of each file | paraphrase for Ch. III |
| 32 | two web searches: finite generation of $K_1$ / $SK_1$ for finitely generated commutative rings, non-regular counterexamples, Bass conjecture | nothing that states the criterion of THM-034/035 | result lists only | a web search does not prove absence |

## 2026-12-28 — primary pages for Swan and Rim, Tau Ceti compiled (stabilization)

| # | Query / URL | Found | Access | Limits |
|---|---|---|---|---|
| 33 | Weibel, K-book, Ch. III, looked for the number of Matsumoto's theorem | not found in the part that could be read | through an extraction tool, part of the file | THM-028 keeps the citation without a theorem number |
| 34 | Swan 1962 (REF-007), article PDF on ams.org | p. 264: real, complex or quaternionic bundles, rank may vary; Theorem 1, p. 267; Theorem 2 with Corollaries 5, 6, pp. 268–269 ($X$ compact Hausdorff); Example 1, pp. 269–270: tangent bundle of $S^n$ | through an extraction tool | proofs not checked |
| 35 | Rim 1959, *Modules over finite groups*, Ann. of Math. 69, 700–712: journal page, open copies, papers that quote it (Rim 1961, Trans. AMS; Swan 1959, Bull. AMS) | no open copy; the two papers cite it, but not for the isomorphism of THM-023 with a theorem number | not accessible | **the primary page is still not checked.** Weibel II Ex. 2.9 remains the source of the statement; the second proof of THM-023 and its Lean version do not depend on Rim's text |
| 36 | Tau Ceti (5b28ce2a5), modules on $SK_1$, relative $K_1$, Mennicke symbols and regular local rings, **compiled** | THM-031 and the injectivity in THM-035 derived from its theorems; see `reports/tauceti-comparison-2026-12-28.md` | compiled from source, Lean 4.38.0-rc2 | definitions compared by reading |
