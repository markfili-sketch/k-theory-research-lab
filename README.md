<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo/logo-dark.svg">
    <img alt="K₀ Lab" src="assets/logo/logo-light.svg" width="360">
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
| `research/topological/`, `research/operator/` | topological and C*-algebra K-theory (cited bridges) |
| `reports/` | independent reviews |
| `papers/` | survey draft (LaTeX, compiled in CI) |
| `assets/logo/` | lab logo (wordmark and mark, light/dark SVG); the mark is the lattice $\mathbb{N}\times\mathbb{N}$ with the diagonals $(a,b)\sim(a+c,b+c)$ of the Grothendieck completion |
| `literature/` | `references.bib` (verified entries only) and `search-log.md` |
| `computations/` | reproducible experiments (exact arithmetic) |
| `tests/` | unit tests for the computations |
| `formalization/lean/` | Lean 4 + Mathlib formalization |

## Current results

| Id | Statement | Proof | Review | Lean |
|---|---|---|---|---|
| THM-001 | $K_0(D)\cong\mathbb Z$ for a field or division ring, $[D]\mapsto1$ | complete | independent | compiled (`K0.equivInt`) |
| THM-002, 009 | $K_0(\mathbb Z)\cong\mathbb Z$; PIDs | complete | self-review (002); independent (009) | — |
| THM-003, 006 | finite products: $K_0(R_1\times R_2)\cong K_0(R_1)\oplus K_0(R_2)$ | complete | self-review (003); independent (006) | compiled for arbitrary rings via idempotents (`K0.prodEquiv`); $F\times F$: `K0.prodEquivIntInt` |
| THM-004, 007 | $K_0(M_n(R))\cong K_0(R)$, $[M_n(F)]=n[F^n]$ | complete | independent | compiled, $n\ge1$ (`K0.matrixEquiv`, `K0.matrixEquivInt_regular`/`_column`) |
| THM-005 | functoriality | complete | independent | — |
| THM-008 | local rings | complete (circular step fixed 2026-12-22) | independent + targeted re-check | — |
| THM-010 | Dedekind: $K_0\cong\mathbb Z\oplus\mathrm{Cl}$ | complete, self-contained | independent | — |
| THM-011 | semisimple rings; $\mathbb F_p[C_n]$, $p\nmid n$ | complete | independent | values for $F\times M_2(F)$ compiled; cone not |
| THM-012 | $K_1(F)\cong F^\times$ | complete | independent | — |
| THM-013–016, 018, 020, 021 | Whitehead, $K_1(\mathbb Z)$, $K_*(\mathbb F_q)$, Swan, Bott, C*-algebra bridges | cited | — | — |
| THM-017, 019 | $K^0_{\mathrm{top}}(\mathrm{pt})\cong\mathbb Z$; $K_0^{C^*}(M_n(\mathbb C))\cong\mathbb Z$, $[1]=n$ | complete (direct proofs) | independent | — |

Worked example $A=F\times M_2(F)$: $\theta:K_0(A)\cong\mathbb Z^2$ with $\theta[F\times0]=(1,0)$, $\theta[0\times F^2_{\mathrm{col}}]=(0,1)$, $\theta[A]=(1,2)$, compiled in `KTheoryLab/Examples.lean` and recomputed in EXP-004 (the positive cone is proved on paper, THM-011a, not in Lean).

Experiments: EXP-001 (idempotents over $M_n(F)$), EXP-002 ($K_0(\mathbb F_p[C_n])$ by three methods), EXP-003 ($SL_n=E_n$), EXP-004 ($\theta$ on $K_0(F\times M_2(F))$ over $\mathbb F_p$). Survey draft: `papers/k0-foundations/main.tex`.

## Reproduce

```bash
python3 -m unittest discover -s tests -v
python3 computations/exp001_idempotents/exp001.py --seed 2026 --trials 200
python3 computations/exp002_group_algebras/exp002.py
python3 computations/exp003_sl_elementary/exp003.py
cd formalization/lean && lake exe cache get && lake build KTheoryLab.AxiomCheck
```

Python ≥ 3.10, standard library only. Lean toolchain pinned in `formalization/lean/lean-toolchain`, Mathlib pinned to tag `v4.37.1`.
