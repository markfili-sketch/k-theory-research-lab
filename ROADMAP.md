# 90-day roadmap — 2026-12-21 → 2027-03-21

Project: **Computational and Formal Foundations of Algebraic K₀**, then a controlled extension to higher, topological and operator K-theory.

**Assumed preparation (to be confirmed by Markiyan):** linear algebra, rings and modules, basic category language, first course in topology. *Not* assumed: homological algebra beyond exact sequences, algebraic topology beyond the fundamental group, functional analysis, Lean. If this is wrong, milestones M3–M6 are re-paced, not M1–M2.

Every objective has a **verification criterion**. An objective is done only when its criterion is met and recorded in RESEARCH_STATE.md.

| Milestone | Days | Theme | Verification criterion |
|---|---|---|---|
| **M1** Foundations of K₀ | 1–14 (→ 2027-01-03) | conventions, group completion, THM-001…004 | proofs complete + self-review; EXP-001 green in CI; Lean core compiles with no `sorry` and only standard axioms |
| **M2** Structure of K₀ | 15–30 (→ 2027-01-19) | functoriality, Morita invariance, products, idempotent description, K₀ of local rings and PIDs, Dedekind domains (class group) | THM-005…010 written with stated hypotheses; **independent** review (fresh agent, solution derived before reading) of THM-001 and THM-004; literature log with arXiv/zbMATH passes |
| **M3** Formal K₀ | 25–45 (→ 2027-02-03) | Lean: `V(R)` as a monoid of iso classes of f.g. projectives, `K₀(R)`, `K₀(F) ≃+ ℤ` | `lake build` green; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`; no `sorry` |
| **M4** Computation | 30–50 (→ 2027-02-09) | algorithms for K₀ of finite-dimensional algebras (semisimple via Wedderburn), K₀ of group rings ℤ[G] for small G (reduced K̃₀; sources for known non-free examples to be located in M2) | EXP-002…004 documented with question, algorithm, versions, command, expected vs observed |
| **M5** K₁ and the bridge to higher K | 45–65 (→ 2027-02-24) | K₁ = GL/E, determinant, Whitehead lemma, K₁ of fields and Euclidean domains; Milnor K₂ (definition only); statement of Quillen's +-construction | THM on K₁(F) ≅ F^× proved; higher K stated as **known results with sources**, not proved |
| **M6** Topological K-theory | 60–80 (→ 2027-03-11) | K⁰(X) via vector bundles, Swan's theorem (hypotheses: X compact Hausdorff), K⁰(point), K̃⁰(S²) statement, Bott periodicity statement | each link algebraic ↔ topological justified by a cited theorem with hypotheses |
| **M7** C*-algebras | 75–90 (→ 2027-03-21) | K₀ of a unital C*-algebra via projections; K₀(ℂ), K₀(M_n(ℂ)) (same group, different order unit, cf. THM-004), K₀(C(X)) = K⁰(X) | comparison note distinguishing the three K₀'s; draft survey paper `papers/` |

## Status by milestone (updated 2026-12-22)

| Milestone | Criterion met? | Evidence |
|---|---|---|
| M1 | yes | THM-001…004, EXP-001, Lean core, CI green |
| M2 | yes, with one recorded gap | THM-005…010, EX-001; independent review of THM-001/004 (`reports/`); Weibel pinpoints checked. THM-010 completed with LEM-002/LEM-005; arXiv/zbMATH not reachable, replaced by publisher and author pages |
| M3 | yes, extended 2026-12-22 | `KTheoryLab/K0.lean`: V(R), K₀(R), K₀(D) ≃+ ℤ; `Product.lean` (THM-006), `Matrix.lean` (THM-007), `Examples.lean` ($F\times F$, $M_n(D)$, $F\times M_2(F)$); declarations listed in `scripts/check_axioms.py`, standard axioms only. Formalization round 2026-12-22: THM-005 and THM-008 for arbitrary rings, THM-010, EX-001, general THM-011, THM-012, THM-022, THM-023 |
| M4 | partly | EXP-002 (𝔽_p[C_n], three methods; modular case p ∣ n, THM-022), EXP-001. K̃₀(ℤ[C_p]) ≅ Cl(ℤ[ζ_p]) (Rim, THM-023). Not done: non-cyclic G (next phase) |
| M5 | yes | THM-012 proved, EXP-003; higher K only cited (THM-013–015) |
| M6 | yes | Swan, Bott cited with hypotheses; THM-017 deduction |
| M7 | yes (draft) | comparison note `research/operator/`; survey draft `papers/k0-foundations/main.tex` compiled in CI |

Stated limitations: no human review (all reviews are AI reviews, see `reports/self-critique-2026-12-22.md`); Markiyan's preparation level unconfirmed (issue #9); cited results not reproved. The main statement of every result proved in `research/algebraic/` up to THM-023 is compiled in Lean (2026-12-22, formalization round), THM-029 to THM-036 are too (2026-12-28); THM-024 to THM-028 and THM-037 are out of scope for Lean, as decided below; the parts still missing are listed in `RESEARCH_STATE.md`. Next phase: a research question beyond known results (self-critique §3).

## Scope of the Lean formalization (decided 2026-12-28)

"Out of scope" means: no Lean version is planned, the registry says `none`, and the result rests on its written proof and an AI review. It can be reopened if a later result needs the statement.

| Results | Decision | Reason |
|---|---|---|
| THM-001 to THM-012, THM-022, THM-023, EX-001 | in Lean | parts still missing are listed in `RESEARCH_STATE.md` |
| THM-029 to THM-036, LEM-011 | in Lean | complete, including "not reduced, hence not regular" |
| THM-024 (forwarded copies) | out | no other theorem here depends on it; the algebra (confluence, graph monoids) is known, and EXP-006 and EXP-009 test it on computed cases |
| THM-025, THM-026 | out | textbook statements used as exercises; no other result uses them |
| THM-027 | out | needs Swan's theorem and the hairy ball theorem, which are cited here and not in the Mathlib version used |
| THM-028 | out | the first part is an exercise; the second needs Matsumoto's theorem, already formalized in Tau Ceti |
| THM-037 | out | needs the fundamental theorem for $K_1(R[t,t^{-1}])$ and the units–Pic sequence, both cited |
| THM-013 to THM-016, THM-018, THM-020, THM-021 | out | cited theorems, not proved here |
| THM-017, THM-019 | out | already formalized in Tau Ceti in greater generality; repeating them would add nothing |

## Self-assessment for issue #9 (open: waiting for Markiyan's answers)

The pace of M3 to M7 rests on an assumed preparation that only Markiyan can confirm. One line per question is enough; "no" is a useful answer. When the five answers are here, the assumption at the top of this file is corrected and issue #9 is closed.

| # | Question | Answer |
|---|---|---|
| 1 | Linear algebra: can you explain why every vector space of finite dimension is determined by its dimension, and what the determinant of a product is? | |
| 2 | Rings and modules: can you give an example of a module that is not free, and say what a projective module is? | |
| 3 | Categories and exact sequences: can you say what a functor is, and what it means that $0\to A\to B\to C\to0$ splits? | |
| 4 | Topology: have you studied compact spaces, homotopy or vector bundles, in a course or alone? | |
| 5 | Lean and code: can you read a Lean statement and say what it claims, and run the programs of this repository? | |

## Rules of progression

- Higher, topological and C*-algebraic K-theory are separate theories. A statement relating them gets its own THM id, hypotheses and source.
- Computations are evidence, never proofs.
- A milestone may slip; its criterion may not be weakened without recording the reason here.
