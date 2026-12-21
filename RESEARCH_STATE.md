# Research state

_Last updated: 2026-12-21, session /initialize (single agent; review = self-review)._

## Results

| Id | Kind | Proof | Review | Formalization | File |
|---|---|---|---|---|---|
| DEF-001…005, LEM-001 | definitions, known result | complete | self-review | group completion: Mathlib (REF-005) | `research/algebraic/00-conventions.md` |
| THM-001 $K_0(F)\cong\mathbb Z$ | known result | complete | self-review | abstract core compiled | `research/algebraic/THM-001-K0-field.md` |
| THM-002 $K_0(\mathbb Z)\cong\mathbb Z$ | known result | complete | self-review | none | `research/algebraic/THM-002-004-first-examples.md` |
| THM-003 $K_0(\prod_{i=1}^k F_i)\cong\mathbb Z^k$ | known result | complete | self-review | none | same |
| THM-004 $K_0(M_n(F))\cong\mathbb Z$, $[M_n(F)]=n[F^n]$ | known result | complete | self-review | none | same |
| EXP-001 classes of $R^ke$ over $M_n(F)$ | computational evidence | — | — | — | `computations/exp001_idempotents/` |

Deduction recorded in THM-001 §4: the proof works verbatim for division rings, and for any ring with IBN whose f.g. projectives are all free.

## Verification performed this session (actual outputs)

**Python** (Python 3.13.18, standard library only):
```
$ python3 -m unittest discover -s tests -v
Ran 3 tests in 0.149s — OK
$ python3 computations/exp001_idempotents/exp001.py --seed 2026 --trials 200
fields: ['Q', 'F_2', 'F_3', 'F_7']   failures: 0
cases e = 1 in M_n(F) (regular module): 21, classes = [(1, 1), (2, 2), (3, 3)]
```
Expected = observed: $\dim_F R^ke=n\,\mathrm{rk}(e)$, $\dim_F E_{11}R^ke=\mathrm{rk}(e)$, $\mathrm{tr}(e)=\mathrm{rk}(e)\cdot1_F$ on all trials; regular module of $M_n(F)$ has class $n$. Limits: $n,k\le3$, small random entries; evidence only.

**Lean** (Lean 4.37.1, Mathlib tag v4.37.1, commit `58f6e1ab…`):
```
$ cd formalization/lean && lake build KTheoryLab.AxiomCheck
'KTheoryLab.grothendieckEquivIntOfEquivNat' depends on axioms: [propext, Classical.choice, Quot.sound]
'KTheoryLab.grothendieckEquivIntOfEquivNat_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'KTheoryLab.grothendieckNatEquivInt' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (1654 jobs).
```
No `sorry`, no `admit`, no added axioms. Warnings only: Mathlib files use the Lean module system and ours does not (harmless). Formalized: $M\simeq\mathbb N\Rightarrow G(M)\simeq\mathbb Z$ with $\iota(m)\mapsto e(m)$ and both compositions. **Not** formalized: $V(F)\simeq\mathbb N$ (issue #4).

Environment note: `cache.mathlib.org`, `release.lean-lang.org` and `reservoir.lean-lang.org` are blocked in the cloud build container; Lean was installed from GitHub releases and the needed part of Mathlib built from source in about 5 minutes.

## Sources

REF-001 Weibel, REF-002 Rosenberg, REF-003 Milnor, REF-004 Kaplansky, REF-005 Mathlib (`literature/references.bib`). Search log: `literature/search-log.md`. Pinpoint references (example/section numbers) are **not yet checked** (issue #6).

## Gaps and open items

- Independent review of THM-001 and THM-004 not done (issues #1, #2).
- No arXiv / zbMATH Open search yet (hosts not reachable from this environment).
- GitHub Projects board not created: the Projects API needs GraphQL, which this environment refuses. Milestones M1–M7 and issues #1–#9 replace it for now; a board can be added by hand from the GitHub UI.
- CI (GitHub Actions run 50841530967): Python and Lean jobs both green on main.
- Markiyan's background to be confirmed to re-pace the roadmap (issue #9).

- Lab name and logo: name "K₀ Lab" chosen by Markiyan (2026-12-21), logo in `assets/logo/`. A web search found no lab or project of that name; "K0" is also the neutral kaon (particle physics) and a geotechnical coefficient. Earlier candidates "Grothendieck Lab" and "Grothendieck-Graph Lab" were dropped (grothendiecklab.com; IHES "Alexander Grothendieck Laboratory"; "Grothendieck Graph Neural Networks", TMLR 2026). Trademark registries (EUIPO, USPTO, TMview, WIPO) were not reachable from the cloud environment: no trademark clearance was done.

## Failed attempts (kept)

- Lean, first build: `simp` unfolded `GrothendieckAddGroup.of` into `AddLocalization.addMonoidOf ⊤` and then could not close `dimHom_of`, `hom_ext` and the generator lemma. Fix: avoid `simp` on `of`, use `rw [dimHom, lift_of]` and definitional `show`/`exact`. First unjustified step: relying on `simp` normal form for an `abbrev`.
- `lake exe cache get` failed (host blocked), see environment note.

## Next action

1. /review THM-001 with a fresh reviewer (issue #1).
2. /formalize: define `V(R)` and prove `V(F) ≃+ ℕ` (issue #4).
3. /prove THM-005 (functoriality) and THM-006 (Morita invariance of $K_0$).
