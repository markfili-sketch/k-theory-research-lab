# Research state

_Last updated: 2026-12-21 (night): self-contained THM-010 and second round of independent reviews._

## Results

| Id | Kind | Proof | Review | Formalization | File |
|---|---|---|---|---|---|
| DEF-001…005, LEM-001 | definitions, known result | complete | self-review | V(R), K₀(R) in Lean | `research/algebraic/00-conventions.md` |
| THM-001 $K_0(D)\cong\mathbb Z$ (fields, division rings) | known result | complete | **independent** (accepted, minor corrections applied) | **compiled** | `research/algebraic/THM-001-K0-field.md` |
| THM-002 $K_0(\mathbb Z)$, THM-003 products of fields | known result | complete | self-review | none | `THM-002-004-first-examples.md` |
| THM-004 $K_0(M_n(F))$, $[R]=n[V]$ | known result | complete | **independent** (accepted, minor corrections applied) | none | same |
| THM-005 functoriality, THM-006 products, THM-007 matrix Morita, THM-008 local, THM-009 PID | known result | complete | self-review (007 partly checked by the independent reviewer) | none | `THM-005-010-structure-of-K0.md` |
| THM-010 Dedekind $\mathbb Z\oplus\mathrm{Cl}$, LEM-002, LEM-005 | known result | complete modulo standard facts ($\bigwedge$, invertible ideals) | self-review | none | same |
| EX-001 order-2 element in $K_0(\mathbb Z[\sqrt{-5}])$ | deduction | complete | self-review | none | same |
| THM-011 semisimple, $\mathbb F_p[C_n]$ | known result / deduction | complete modulo Wedderburn | self-review | none | `THM-011-semisimple-and-group-algebras.md` |
| LEM-003, LEM-004, THM-012 $K_1(F)\cong F^\times$ | known result | complete | self-review | none | `THM-012-K1-and-higher.md` |
| THM-013–015 Whitehead, $K_1(\mathbb Z)$, $K_*(\mathbb F_q)$ | known result | cited | — | — | same |
| THM-016–018 Swan, point, Bott | known / deduction | cited / complete (017) | self-review | — | `research/topological/` |
| THM-019–021 C*-algebra $K_0$ | deduction / known | complete (019) / cited | self-review | — | `research/operator/` |
| EXP-001, EXP-002, EXP-003 | computational evidence | — | — | — | `computations/` |

## Verification performed (actual outputs, 2026-12-21)

**Python 3.13.18**, standard library: `python3 -m unittest discover -s tests` → `Ran 10 tests … OK`.
- EXP-001 (seed 2026, 200 trials): failures 0; regular module of $M_n(F)$ has class $n$ for $n=1,2,3$.
- EXP-002 ($p\in\{2,3,5,7,11\}$, $n\le40$, $p\nmid n$): 151 cases, 0 disagreements between Berlekamp, distinct-degree factorization and cyclotomic cosets. E.g. $K_0(\mathbb F_2[C_{15}])\cong\mathbb Z^5$, degrees $1,2,4,4,4$.
- EXP-003 (seed 2026, 300 trials, $n\le5$, fields $\mathbb Q,\mathbb F_2,\mathbb F_3,\mathbb F_5,\mathbb F_7,\mathbb F_{101}$): 0 failures; $|\langle e_{12}(1),e_{21}(1)\rangle|=p(p^2-1)$ for $p=2,3,5,7$.

**Lean 4.37.1, Mathlib v4.37.1** (`lake build KTheoryLab.AxiomCheck`, 3248 jobs, success):
```
'KTheoryLab.grothendieckEquivIntOfEquivNat' depends on axioms: [propext, Classical.choice, Quot.sound]
'KTheoryLab.K0.equivInt' depends on axioms: [propext, Classical.choice, Quot.sound]
'KTheoryLab.K0.equivInt_cls' depends on axioms: [propext, Classical.choice, Quot.sound]
'KTheoryLab.K0.equivInt_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No `sorry`, `admit` or added axioms. Formalization convention: module carriers live in the universe of the ring (no isomorphism class is lost, since every f.g. projective is a summand of `Fin n → R`; this remark is not formalized).

**Independent review** of THM-001 and THM-004 by a separate agent that wrote its own solutions first: `reports/review-THM-001-004.md` (+ its independent solutions). Verdict: both accepted with minor corrections; corrections 2–4, 6–10 applied in THM-001/004, finding 13 (multiplication by $n$ on all of $K_0(R)$) applied in THM-007.

## Second review round (2026-12-21, night)

Three separate agents, each writing its own solutions before reading the repository (`reports/review-2-{A,B,C}.md` with `*-independent-solutions.md`):

| Review | Scope | Errors | Verdict |
|---|---|---|---|
| A | THM-005–009 | 0 | all accepted with minor corrections (2 small gaps: closure of $E_{11}M$; two-sidedness of $\mathfrak m$ in THM-008) |
| B | THM-010, LEM-002, LEM-005–010, EX-001 | 0 | accepted / accepted with minor corrections; EX-001 had 2 small gaps ($I\neq R$; reliance on the Dedekind hypothesis), both fixed |
| C | THM-011, LEM-003/004, THM-012, THM-016–021, comparison table | 0 | correct; imprecisions fixed (periodicity cell, Swan remark, THM-017 primary proof) |

All suggested corrections were applied in the files. Still **self-review only**: THM-002, THM-003. Citation pinpoints were not re-checked by the reviewers (no network access for them).

THM-010 is now proved from the definition "domain in which every nonzero ideal is invertible" (`research/algebraic/THM-010-dedekind.md`): LEM-006 (invertible ⇒ f.g. projective), LEM-007 (maps of fractional ideals), LEM-008 (factorization), LEM-009 (moving lemma), LEM-002, LEM-005 (Steinitz), LEM-010 (determinant ideal replacing $\bigwedge^r$). Outside inputs: linear algebra over $K$, CRT, localization, ACC, universal property of $G$.

## Sources

REF-001…010 in `literature/references.bib`; queries and access levels in `literature/search-log.md`. Weibel II and III pinpoints checked against the author's PDFs (through an automated extraction tool). Swan, Quillen, RLL, Blackadar, Atiyah: metadata verified, texts not read.

## Gaps and open items

- M4: $\tilde K_0(\mathbb Z[G])$ for small $G$ not done (needs locally free class groups and sources).
- THM-002, THM-003 reviewed only by self-review.
- THM-010 not formalized in Lean.
- Lean covers THM-001 only; THM-004/007 (Morita) would need module-category equivalences in Mathlib.
- arXiv / zbMATH Open not reachable from the cloud environment.
- Preparation level of Markiyan unconfirmed (issue #9).

## Failed attempts (kept)

- Lean, `Basic.lean` first build: `simp` unfolded `GrothendieckAddGroup.of` and stalled; fixed with `rw` + definitional `show`.
- Lean, `K0.lean` first build: instance-implicit structure fields `[x : C carrier]` were rejected in this Lean version (error "Unknown identifier `carrier`"); fixed with explicit fields + `attribute [instance]`. Missing imports for `Module.finrank_zero_of_subsingleton` and `Module.Free.of_divisionRing` fixed by importing `Mathlib.LinearAlgebra.Dimension.Finite` and `Mathlib.LinearAlgebra.Basis.VectorSpace`.

## Next action

1. Independent review of THM-007, THM-010, THM-012 (issue #15).
2. Lean: $K_0(R_1\times R_2)$ and the matrix Morita isomorphism (issue #16).
3. M4 extension: $K_0$ of $\mathbb Z[C_p]$ via Rim's theorem, source to be located (issue #17).
