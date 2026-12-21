<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo/logo-dark.svg">
    <img alt="Grothendieck-Graph Lab" src="assets/logo/logo-light.svg" width="520">
  </picture>
</p>

# K-Theory Research Lab

Computational and formal foundations of algebraic $K_0$, extended gradually to higher, topological and operator K-theory.

Every result is tracked by a stable identifier (`DEF-`, `LEM-`, `THM-`, `REF-`, `EXP-`) and carries four separate statuses: **kind** (definition, known result, deduction, conjecture, heuristic, computational evidence, open question), **proof**, **review** and **formalization**.

## Layout

| Path | Content |
|---|---|
| `ROADMAP.md` | 90-day plan with verifiable milestones |
| `RESEARCH_STATE.md` | current results, gaps, failed attempts, next action |
| `AGENTS.md` | roles, inputs, outputs and verification criteria |
| `research/algebraic/` | conventions, definitions and proofs (Markdown + LaTeX) |
| `assets/logo/` | lab logo (wordmark and mark, light/dark SVG); the mark is the lattice $\mathbb{N}\times\mathbb{N}$ with the diagonals $(a,b)\sim(a+c,b+c)$ of the Grothendieck completion |
| `literature/` | `references.bib` (verified entries only) and `search-log.md` |
| `computations/` | reproducible experiments (exact arithmetic) |
| `tests/` | unit tests for the computations |
| `formalization/lean/` | Lean 4 + Mathlib formalization |

## Current results

| Id | Statement | Proof | Review | Lean |
|---|---|---|---|---|
| THM-001 | $K_0(F)\cong\mathbb Z$, $[F]\mapsto1$ | complete | self-review | abstract core (see RESEARCH_STATE) |
| THM-002 | $K_0(\mathbb Z)\cong\mathbb Z$ | complete | self-review | — |
| THM-003 | $K_0(F_1\times\cdots\times F_k)\cong\mathbb Z^k$ | complete | self-review | — |
| THM-004 | $K_0(M_n(F))\cong\mathbb Z$, $[M_n(F)]=n[F^n]$ | complete | self-review | — |

## Reproduce

```bash
python3 -m unittest discover -s tests -v
python3 computations/exp001_idempotents/exp001.py --seed 2026 --trials 200
cd formalization/lean && lake exe cache get && lake build KTheoryLab.AxiomCheck
```

Python ≥ 3.10, standard library only. Lean toolchain pinned in `formalization/lean/lean-toolchain`, Mathlib pinned to tag `v4.37.1`.
