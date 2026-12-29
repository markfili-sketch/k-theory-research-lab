# Comparison with Tau Ceti, compiled (2026-12-28)

Question: what do THM-029 to THM-036 add to the public Lean library [Tau Ceti](https://github.com/TauCetiProject/TauCeti)? Until now its statements had been read in the source; this time the modules concerned were compiled.

**Answer.** THM-031 and the injective half of THM-035 follow in a few lines from theorems already in Tau Ceti, and THM-029 is a special case of THM-031; the first part of THM-036 is there as a theorem. On these the present repository is a second, independent formalization, not a new one. The finiteness statements (THM-030, THM-032, THM-033, THM-034, the second parts of THM-035 and THM-036) were not found there. On $SK_1$ of arithmetic rings Tau Ceti is ahead.

## What was compiled

Tau Ceti at commit `5b28ce2a5`, Lean 4.38.0-rc2, with its own Mathlib, all from source. Modules: Mennicke symbols and $SK_1(A,I)$ for localizations of rings of integers, the determinant on $K_1$, relative $K_1$ of ideals, regular local rings, and everything they import. The build ended without errors. `computations/tauceti_compare/Compare.lean` was then compiled inside that clone; it contains the derivations below. All the theorems listed use only `propext`, `Classical.choice`, `Quot.sound`.

## Theorem by theorem

| Here | Tau Ceti | Result of the comparison |
|---|---|---|
| THM-031, $1\to1+I\to K_1(R)\to K_1(R/I)\to1$ | `idealAlgebraicK1.mulExact_toAlgebraicK1_map`, `idealAlgebraicK1.ofUnits_surjective_of_le_jacobson` | the kernel of $K_1(R)\to K_1(R/I)$ is derived in `Compare.map_eq_one_iff`. Tau Ceti also has non-commutative $R$ for the surjectivity of $1+I\to K_1(R,I)$ |
| THM-029, $K_1(S[\varepsilon])\cong K_1(S)\oplus S$ | no statement found | the case $I=(\varepsilon)$ of the previous line, plus $1+\varepsilon S\cong(S,+)$ |
| THM-035, $SK_1(R)\cong SK_1(R/I)$ | no statement found | injectivity derived in `Compare.eq_one_of_mem_specialAlgebraicK1`; surjectivity was not derived |
| THM-036, $SK_1=1$ for Euclidean domains | `specialAlgebraicK1_eq_bot_of_euclideanDomain` | same statement; the case of localizations was not found |
| THM-030, 032, 033, 034 and the finiteness parts of 035, 036 | no statement found | |
| `isDomain_of_isRegularLocalRing` | `IsRegularLocalRing.isDomain` | same statement; ours was needed because the libraries cannot import each other |
| not here | `NumberField.specialIdealAlgebraicK1_pow_torsionOrder_eq_one` | $SK_1(A,I)$ is killed by the number of roots of unity of $K$, for $A$ a localization of $\mathcal O_K$: a step towards Bass–Milnor–Serre. Nothing in this repository approaches it |

"No statement found" is the outcome of a text search, not a claim of priority.

## Definitions

| | Here | Tau Ceti |
|---|---|---|
| $K_1(R)$ | abelianization of $GL(R)=\varinjlim GL_n(R)$ | the same |
| $SK_1(R)$ | kernel of the determinant on $K_1(R)$ | the same |
| $K_1(R,I)$ | not defined | congruence subgroup modulo the relative elementary subgroup |
| ideals | `Ideal R`, $R$ commutative | `TwoSidedIdeal R`, any ring |
| $K_0(R)$ | left modules | right modules |

The two libraries use different Lean and Mathlib versions, so the agreement of the definitions was checked by reading them, not by a proof in one common environment.

## Consequence

No further work here on Bass–Milnor–Serre, Mennicke symbols or relative $K_1$. If a piece of this repository is worth offering to a larger library, it is the finiteness part (THM-032 to THM-035).
