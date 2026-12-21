# Research state

_Last updated: 2026-12-22: consolidation steps 4–6 (documents aligned; Lean products, Morita and $F\times M_2(F)$)._

## Results

Statuses aligned with `README.md` and the notes on 2026-12-22 (earlier versions of this table predated the second review round).

| Id | Kind | Proof | Review | Formalization | File |
|---|---|---|---|---|---|
| DEF-001…005, LEM-001 | definitions, known result | complete | self-review | V(R), K₀(R) in Lean | `research/algebraic/00-conventions.md` |
| THM-001 $K_0(D)\cong\mathbb Z$ (fields, division rings) | known result | complete | independent | compiled (`K0.equivInt`) | `THM-001-K0-field.md` |
| THM-002 $K_0(\mathbb Z)$, THM-003 products of fields | known result | complete | self-review | THM-003 for two division rings: compiled (`K0.prodEquivIntInt`) | `THM-002-004-first-examples.md` |
| THM-004 $K_0(M_n(F))$, $[R]=n[V]$ | known result | complete | independent | compiled (`K0.matrixEquivInt_regular`, `_column`) | same |
| THM-005 functoriality | known result | complete | independent (review A) | none | `THM-005-010-structure-of-K0.md` |
| THM-006 products | known result | complete | independent (review A) | compiled, arbitrary rings, via central idempotents (`K0.prodEquiv`); identification with base change not formalized | same |
| THM-007 matrix Morita | known result | complete | independent (review A) | compiled, $n\ge1$, via Mathlib's `ModuleCat.matrixEquivalence` (`K0.matrixEquiv`) | same |
| THM-008 local rings | known result | complete (circular step fixed 2026-12-22) | independent + targeted re-check (`reports/review-3-THM-008.md`) | none | same |
| THM-009 PID | known result | complete | independent (review A) | none | same |
| THM-010 Dedekind $\mathbb Z\oplus\mathrm{Cl}$, LEM-002, LEM-005–010 | known result | complete, self-contained | independent (review B) | none | `THM-010-dedekind.md` |
| EX-001 order-2 element in $K_0(\mathbb Z[\sqrt{-5}])$ | deduction | (i) $2x=0$, (ii) $x\ne0$ complete; (iii) full group cited | independent (review B) | none | `THM-005-010-structure-of-K0.md` |
| THM-011 semisimple, $\mathbb F_p[C_n]$; THM-011a ordered group | known result / deduction | complete modulo Wedderburn | independent (review C) | $F\times M_2(F)$ values compiled (`thetaFM2_*`); cone not formalized | `THM-011-semisimple-and-group-algebras.md` |
| LEM-003, LEM-004, THM-012 $K_1(F)\cong F^\times$ | known result | complete | independent (review C) | none | `THM-012-K1-and-higher.md` |
| THM-013–015 Whitehead, $K_1(\mathbb Z)$, $K_*(\mathbb F_q)$ | known result | cited | — | — | same |
| THM-016, 018 Swan, Bott | known result | cited | — | — | `research/topological/` |
| THM-017 $K^0_{\mathrm{top}}(\mathrm{pt})\cong\mathbb Z$ | deduction | complete (direct proof) | independent (review C) | none | same |
| THM-019 $K_0^{C^*}(M_n(\mathbb C))\cong\mathbb Z$ | deduction | complete (direct proof) | independent (review C) | none | `research/operator/` |
| THM-020, 021 C*-algebra bridges | known result | cited | — | — | same |
| EXP-001 … EXP-004 | computational evidence | — | — | — | `computations/` |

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
| A | THM-005–009 | 0 reported | all accepted with minor corrections (2 small gaps: closure of $E_{11}M$; two-sidedness of $\mathfrak m$ in THM-008). **Correction 2026-12-22:** the fix then inserted for THM-008 was circular (it used right-closure of $\mathfrak m$ before proving it), and neither the review nor the session caught it; an external reading did. Fixed; see below. |
| B | THM-010, LEM-002, LEM-005–010, EX-001 | 0 | accepted / accepted with minor corrections; EX-001 had 2 small gaps ($I\neq R$; reliance on the Dedekind hypothesis), both fixed |
| C | THM-011, LEM-003/004, THM-012, THM-016–021, comparison table | 0 | correct; imprecisions fixed (periodicity cell, Swan remark, THM-017 primary proof) |

All suggested corrections were applied in the files. Still **self-review only**: THM-002, THM-003. Citation pinpoints were not re-checked by the reviewers (no network access for them).

THM-010 is now proved from the definition "domain in which every nonzero ideal is invertible" (`research/algebraic/THM-010-dedekind.md`): LEM-006 (invertible ⇒ f.g. projective), LEM-007 (maps of fractional ideals), LEM-008 (factorization), LEM-009 (moving lemma), LEM-002, LEM-005 (Steinitz), LEM-010 (determinant ideal replacing $\bigwedge^r$). Outside inputs: linear algebra over $K$, CRT, localization, ACC, universal property of $G$.

## Consolidation, step 1–3 (2026-12-22)

Triggered by an external reading of commit 4c1e95c (consolidation plan). Each point was re-checked on current `main` before changing it.

* **THM-008:** circular step confirmed and fixed (two-sidedness via $f_r:a\mapsto ar+\mathfrak m$ first, then units). Earlier statements in this file and in chat that the second review round found "no errors" were too optimistic for THM-008. Targeted re-check by a fresh reviewer (own proof first): `reports/review-3-THM-008.md`, accepted with minor corrections (one small gap: converse inclusion for units), applied.
* **THM-011a:** interpretive sentence corrected: (group, regular class) does not determine block sizes for $r\ge2$ ($F\times F$ vs $F\times M_2(F)$ via $T(x,y)=(x,x+y)$); the positive cone does, up to permutation.
* **Weibel pinpoint:** products are in the p. 6 paragraph at the end of II Ex. 2.1.3, whose subject is flasque rings; all citations of "Ex. 2.1.3 (products)" corrected. Semisimple rings: II Ex. 2.1.4.
* **THM-002** (direct vs Euler class), **THM-007** (column module $\cong SE_{11}$ is projective, not free), **EX-001** ($I^{-1}=\tfrac12I$; the three claims $2x=0$, $x\ne0$, full group kept apart).
* **Python:** EXP-001 `--json` prints one JSON document (summary on stderr) and checks $\operatorname{rk}e=r_{\text{target}}$; EXP-002 rejects non-primes and invalid `--max-n`; EXP-003 rejects non-positive `--trials`, and `Fp.inv(0)` raises. New tests: all $2\times2$ idempotents over $\mathbb F_2,\mathbb F_3$ (counts $(1,6,1)$, $(1,12,1)$), all $486$ matrices of $SL_2(\mathbb F_p)$, $p\le7$, rebuilt, CLI exit codes. `Ran 18 tests … OK`. CI runs Python 3.10 and 3.12.
* **Lean CI:** `set -euo pipefail`; `scripts/check_axioms.py` checks an explicit list of 6 declarations and allowed axioms. Negative controls run locally: empty log, added `sorryAx`, missing and duplicated declaration all exit 1; a simulated compiler exit 37 under `pipefail` propagates.
* **Paper CI:** fails on unresolved citations or references.

## Sources

REF-001…010 in `literature/references.bib`; queries and access levels in `literature/search-log.md`. Weibel II and III pinpoints checked against the author's PDFs (through an automated extraction tool). Swan, Quillen, RLL, Blackadar, Atiyah: metadata verified, texts not read.

## Gaps and open items

- M4: $\tilde K_0(\mathbb Z[G])$ for small $G$ not done (needs locally free class groups and sources).
- THM-002, THM-003 reviewed only by self-review.
- THM-010 not formalized in Lean.
- Lean: THM-005 (functoriality, base change) and the identification $e_1P\cong R_1\otimes_{R_1\times R_2}P$ in THM-006 are not formalized (plan step L6); the positive cone of THM-011a is not formalized.
- arXiv / zbMATH Open not reachable from the cloud environment.
- Preparation level of Markiyan unconfirmed (issue #9).

## Failed attempts (kept)

- Lean, `Basic.lean` first build: `simp` unfolded `GrothendieckAddGroup.of` and stalled; fixed with `rw` + definitional `show`.
- Lean, `K0.lean` first build: instance-implicit structure fields `[x : C carrier]` were rejected in this Lean version (error "Unknown identifier `carrier`"); fixed with explicit fields + `attribute [instance]`. Missing imports for `Module.finrank_zero_of_subsingleton` and `Module.Free.of_divisionRing` fixed by importing `Mathlib.LinearAlgebra.Dimension.Finite` and `Mathlib.LinearAlgebra.Basis.VectorSpace`.

## Consolidation, steps 4–6 (2026-12-22)

* **Documents aligned:** this table rewritten to the statuses of `README.md` and the notes (it still showed pre-review statuses); `ROADMAP.md` status and open items updated; paper status section updated.
* **Lean L1** `Completion.lean`: maps of completions, transport of equivalences, $G(M\times N)\simeq G(M)\times G(N)$.
* **Lean L3** `Product.lean`: $V(R\times S)\simeq V(R)\times V(S)$ and $K_0(R\times S)\simeq K_0(R)\times K_0(S)$ for arbitrary rings (no commutativity), via the central idempotents $(1,0)$, $(0,1)$; finiteness and projectivity transferred with the lifting property. Values: $[R\times S]\mapsto([R],[S])$, $[R\times0]\mapsto([R],0)$, $[0\times S]\mapsto(0,[S])$; for division rings $\mathbb Z^2$ with $(1,1)$, $(1,0)$, $(0,1)$.
* **Lean L4** `Matrix.lean`: $K_0(M_n(R))\simeq K_0(R)$ for $n\ge1$, restricting Mathlib's `ModuleCat.matrixEquivalence` (columns $Q\mapsto Q^n$, corner $M\mapsto E_{00}M$) to f.g. projectives; projectivity transported by `Equivalence.map_projective_iff`. $[M_n(R)]\mapsto[R^n]$, $[R^n_{\mathrm{col}}]\mapsto[R]$.
* **Lean L5** `Examples.lean`: $K_0(M_n(D))\simeq\mathbb Z$ with $[M_n(D)]\mapsto n$, $[D^n_{\mathrm{col}}]\mapsto1$; for $A=F\times M_2(F)$, $\theta[F\times0]=(1,0)$, $\theta[0\times F^2_{\mathrm{col}}]=(0,1)$, $\theta[A]=(1,2)$ and $[A]=[F\times0]+2[0\times F^2_{\mathrm{col}}]$.
* **Verification (actual output):** `lake build KTheoryLab` success (3653 jobs); `scripts/check_axioms.py` → `OK (30 declarations, axioms within ['Classical.choice', 'Quot.sound', 'propext'])`; no `sorry`/`admit`. Mathlib's `Mathlib.RingTheory.Morita.Matrix` and category files were built from source locally (about 4 minutes).
* **EXP-004:** $\theta$ recomputed over $\mathbb F_p$, $p\in\{2,3,5,7\}$, for $F\times0$, both columns and $A$, in the Lean order; also checks left-ideal closure, $\dim_F M=\theta_1+2\theta_2$, additivity and that a component swap is detected. 16 cases, 0 failures. `Ran 23 tests … OK`.
* **Failed attempts:** in `Completion.lean`, `simp` again unfolded `GrothendieckAddGroup.of` (fixed with `simp only`/`rw`); a componentwise `Module (R × S) (A × B)` instance would create a diamond with the regular module, so a type synonym `PMod` is used; `M ≃ₗ[R × S] A × B ≃ₗ ...` parsed with the wrong precedence until parenthesized.

## Next action

1. L6: base change (THM-005) and the identification of the projection maps in L3 with base change; the regression test $(a,b)\mapsto(2a,2b)$ vs $(2b,2a)$ on $F\times F$ from the consolidation plan.
2. EXP-002, modular cases $p\mid n$ (consolidation plan, §5A).
3. M4 extension: $K_0(\mathbb Z[C_p])$ via Rim's theorem, source to be located (issue #17).
4. Independent review of THM-002, THM-003.
