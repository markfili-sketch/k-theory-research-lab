# University questions on K-theory (2026-12-26)

**Question.** Which exam papers, qualifying exams and exercise sheets from university courses bear on this repository, does it already answer them, and what do they show is missing?

**Result.** 24 questions from 12 sources. 14 were already answered by results here, 8 were not and are now (THM-025 to THM-028, EXP-007), and 2 blocks of topological questions stay open because they are outside the present scope. One version of a sheet states a question that is false as written; see E6.

**Terms.** None of the documents shows a licence that allows copying in the text that was read. They are therefore linked and described in our own words; no question, solution or file is reproduced. The solutions here are ours. A solution sheet exists for E1 to E6 and was read after the search, before the proofs of THM-025 to THM-027 were written; so those proofs are not independent of it, although THM-025 (which computes $V(R)$ too) and THM-027 (3) follow other arguments.

**Access.** Every document was read on 2026-12-26 through an automated extraction tool, not by eye. Question numbers are those reported by the tool.

## Sources

| Key | Document | Link |
|---|---|---|
| E | LMU Munich, *Algebraic K-theory* (M. Land), summer 2025, exercise sheets | [first sheet](https://www.mathematik.uni-muenchen.de/~land/KE1.pdf), [its solutions](https://www.mathematik.uni-muenchen.de/~land/KS1.pdf), [second sheet](https://www.mathematik.uni-muenchen.de/~land/KE2.pdf), [sheet 6](https://www.mathematik.uni-muenchen.de/~land/Exercises/KE6.pdf) |
| C18, C23 | Cambridge, Mathematical Tripos Part III, Paper 142 *Characteristic Classes and K-Theory*, exams of June 2018 and June 2023 | [2018](https://www.maths.cam.ac.uk/postgrad/part-iii/files/pastpapers/2018/paper_142.pdf), [2023](https://www.maths.cam.ac.uk/postgrad/part-iii/files/pastpapers/2023/Paper_142.pdf) |
| M | Independent University of Moscow, exam of 23 December 2024 (A. Penskoi's course; K-theory and index theory; in Russian) | [exam](https://old.mccme.ru/ium/postscript/f24/f24-Penskoi-examen.pdf) |
| UCLA | Algebra qualifying exam, file `algebra-19S` | [exam](https://ww3.math.ucla.edu/wp-content/uploads/2021/09/algebra-19S.pdf) |
| NW | Northwestern, algebra preliminary exam, fall 1991 | [exam](https://www.math.northwestern.edu/documents/graduate/prelims/algebra/alg91.pdf) |
| UNM18, UNM20 | New Mexico, algebra qualifying exams, January 2018 and August 2020 | [2018](https://math.unm.edu/sites/default/files/files/qual-exams/algebra/unm_exam_201801_alge_qual.pdf), [2020](https://math.unm.edu/sites/default/files/files/qual-exams/algebra/unm_exam_202008_alge_qual.pdf) |
| UTAH | Utah, Algebra 1 qualifying exam, January 2022 | [exam](https://www2.math.utah.edu/graduate/qualifying_exams/quals_jan2022/6310_2022_01.pdf) |
| USC | Southern California, algebra qualifying exam, January 2025 | [exam](https://dornsife.usc.edu/mgsa/510ab-sp25) |
| UF, UF20 | Florida, PhD-level algebra exercises (A. Turull's page) and PhD algebra exam of August 2020 | [exercises](https://people.clas.ufl.edu/turull/files/problemsPhd.pdf), [2020](https://gma.math.ufl.edu/wp-content/uploads/sites/130/PhD_Algebra_08_2020.pdf) |

## Already answered here

| Question | Topic, in our words | Answer |
|---|---|---|
| E1 | $K_0$ of a product of two rings | THM-006 |
| E3 | $K_0(M_n(R))\cong K_0(R)$ | THM-007 |
| E4 | the map induced by $R\to M_n(R)$, read in $K_0(R)$ | multiplication by $n$: THM-007; Lean `K0.matrixEquiv_baseChange` (commutative $R$) |
| E, sheet 6 | patching projective modules over a Milnor square | the case used for Rim's theorem: THM-023, second proof, and `MilnorSquare.lean`; the boundary map is not treated |
| UCLA 4, NW 4 | f.g. projective modules over a (commutative) local ring are free | THM-008, for every local ring |
| USC 4 | over $\mathbb Z$, f.g. projective means torsion-free | THM-009 |
| USC 5 | decomposition of $\mathbb Q[C_p]$ and $\mathbb C[C_p]$ | $\mathbb Q\times\mathbb Q(\zeta_p)$ and $\mathbb C^p$, so $K_0$ is $\mathbb Z^2$ and $\mathbb Z^p$ (THM-003); over $\mathbb Z$ the class group appears (THM-023) |
| UTAH 3 | a non-free f.g. projective over $\mathbb Q[x]/(x^3-1)$ | $R\cong\mathbb Q\times\mathbb Q(\zeta_3)$, $K_0=\mathbb Z^2$, $[R]=(1,1)$; $\mathbb Q\times0$ has class $(1,0)$, not a multiple of $(1,1)$ (THM-003) |
| UNM20 6 | rings over which $\mathbb Z/3$ is, or is not, projective | projective over $\mathbb Z/6=\mathbb Z/2\times\mathbb Z/3$, class $(0,1)$ (THM-003); not over $\mathbb Z/9$ or $\mathbb Z$ (THM-008: free would have order $9^k$; THM-009) |
| UF 14, UF20 5 | a projective module that is not free | EX-001: $(2,1+\sqrt{-5})$; also $F\times0$ over $F\times F$ |
| UF20 10 | a Dedekind domain that is not a UFD | $\mathbb Z[\sqrt{-5}]$; its non-principal ideal is EX-001, "Dedekind" is cited there |
| M 1 (complex half) | $K^0(S^2)$ | $\mathbb Z\oplus\mathbb Z$, THM-018 (cited) |

## Answered now

| Question | Topic, in our words | Answer |
|---|---|---|
| E2 | $K_0$ of the endomorphisms of an infinite-dimensional space | $0$; also $V(R)\cong\mathbb N\cup\{\infty\}$. THM-025 |
| E5 | filtered colimits; can $K_0$ be $\mathbb Q$ or $\mathbb Z/n$? | yes for $\mathbb Q$, never for a commutative ring; $\mathbb Z/n$ only noncommutatively. THM-026 |
| E6 | the tangent bundle of $S^2$ | THM-027. With **real** functions it is stably free and not free. The first sheet, as extracted, asks this for the ring $C(S^2;\mathbb C)$, where it is false under both readings; the solution sheet restates it with real functions and treats the complex line bundle separately. The complexification, which is free, is in neither text as extracted |
| E, second sheet, 2 | centre of the elementary group | trivial, THM-028 (a) |
| E, second sheet, 5 | $K_2$ of a finite field from Matsumoto's theorem | $0$, THM-028 (b), recomputed for all primes $\le200$ |
| UNM18 10 | projective ideals of $\mathbb Z/180$ | eight: $d\mathbb Z/180$ for $d\in\{1,4,5,9,20,36,45,180\}$; see below |
| NW 1(c) | semisimple rings with 81 elements | six; see below |
| UF 21 | semisimple rings with 1008 elements | twelve, two of them not commutative, as the question states; see below |

*Projective ideals of $\mathbb Z/n$.* $\mathbb Z/n$ is a product of the local rings $\mathbb Z/p^a$. An ideal is a product of ideals, and is projective iff each factor is (THM-006); a projective ideal of $\mathbb Z/p^a$ is free (THM-008), so it has $1$ or at least $p^a$ elements and is $0$ or everything. Hence there are $2^{\omega(n)}$ projective ideals. In $K_0(\mathbb Z/n)\cong\mathbb Z^{\omega(n)}$ they are the vectors with entries $0,1$. EXP-007 checks the count from the definition for $n\le400$.

*Semisimple rings of given order.* By Wedderburn–Artin and Wedderburn's little theorem a finite semisimple ring is a product of rings $M_n(\mathbb F_q)$, unique up to order. For 81: $\mathbb F_3^4$, $\mathbb F_3^2\times\mathbb F_9$, $\mathbb F_9^2$, $\mathbb F_3\times\mathbb F_{27}$, $\mathbb F_{81}$, $M_2(\mathbb F_3)$. $K_0$ with its order unit (THM-011) does not tell them all apart: $\mathbb F_9^2$ and $\mathbb F_3\times\mathbb F_{27}$ both give $\mathbb Z^2$ with unit $(1,1)$. EXP-007 also matches OEIS A038538 for all orders up to 99.

## Outside the present scope

| Question | Topic | What is missing |
|---|---|---|
| C18 1–4, C23 1–4 | Chern character, $K^0(\mathbb{CP}^n)$, $K^*(\mathbb{RP}^{2n+1})$, Gysin sequence, mapping tori, Adams operations | the repository cites Swan and Bott only (milestone M6); it has no exact sequences, products or characteristic classes |
| M 1 (real half), 2 | $KO^0(S^2)$, and $K^0$, $KO^0$ of $S^3$ | $KO$ is only named; $\tilde K^0(S^3)=0$ is part of THM-018 (cited) |

These papers would be a good measure for a real topological part: a reader who could answer C18 question 1 and C23 question 2 from this repository would have a self-contained $K^0$ of projective spaces. Not started.

## Looked at and not used

Saarland, *K-theory of C\*-algebras*, sheets 1–3, summer 2023 (reading assignments, no separate questions); M392C homework 1 on D. Freed's page (vector bundles, clutching); MIT 18.906 problem set 6 (characteristic classes only); algebra qualifying exams of Missouri (August 2023), Texas A&M (January 2024), Iowa (spring 2025), Utah (August 2021), Colorado (January 2025): general facts on projective modules or nothing relevant. Indiana's summer 2023 problem sets could not be opened. The LMU course has an oral exam, so no paper exists. No written exam devoted to **algebraic** K-theory was found; one round of searches in English, German and Russian does not show that none exists.

## Limits

Self-review only. The list is a selection found by web search, not a survey. Questions were read through an extraction tool, so a detail of wording may differ from the original.
