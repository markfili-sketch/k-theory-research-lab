# Review A: THM-024, THM-025 to THM-028, THM-037

**Follow-up (author, 2026-12-28).** All findings were applied, except the theorem number in finding 7: the number for Matsumoto's theorem was looked for in the K-book again and not found, so it stays open (search log 33). The reviewer is a separate agent of the same model family; it read a copy of commit 6d9bb59.

This is an **AI review**, not a human one. I wrote my own proofs of all statements (`review-8-A-independent-solutions.md`) before opening the repository, then compared line by line.

**Outcome.** All six theorems are true as stated in their notes, and no proof is circular. One proof step (THM-024, step 2) can fail as worded and has a one-line repair. One registry summary (THM-024) is false as written because it drops the hypotheses. The rest are small.

## Verdicts

| Item | Verdict | Findings |
|---|---|---|
| THM-024, theorem and proof | correct with gaps | 2, 3, 4 |
| THM-024, registry summary | **wrong as written** (hypotheses missing) | 1 |
| THM-024, tables, "simpler quantities", limits, Franks | correct | none |
| THM-025 | correct | none |
| THM-026 (a), (b), (c), (d) | correct; (d) is cited, and says so | 5 (table row only) |
| THM-027, statements 1 to 3 and idempotents | correct | 6 (status only) |
| THM-028 (a), (b) | correct | 7 (reference only) |
| THM-037 and section 5 of `papers/k1-finite-generation/main.tex` | correct | none |

## Findings

**1. [error, summary only] The THM-024 registry statement is false without its hypotheses.**
- Files: `research/results.json` (id THM-024), and the same text in `README.md` line 63 and `RESEARCH_STATE.md` line 33.
- Sentence: "two nonzero configurations of forwarded copies can reach a common one iff they agree in $\mathrm{coker}(I-M^T)$; two networks with equal spectrum differ".
- Why: strong connectivity is missing. Take $M=\begin{pmatrix}1&1\\0&1\end{pmatrix}$. Row 1 gives $e_1=e_1+e_2$, so $[e_2]=0$. The configurations $(0,1)$ and $(0,2)$ therefore have the same class. Node 2 only forwards to itself, once, so each configuration reaches only itself and they never meet. The note itself says that without the hypotheses "$K(E)$ can identify more", and `RESEARCH_STATE.md` line 174 states the result correctly.
- Fix: "in a strongly connected network that is not a single cycle, two nonzero configurations … iff …" in `results.json`, then regenerate the tables. `simulator/README.md` line 9 ("two starts in one network reach a common situation iff their classes agree") should also name the hypothesis or the two networks.

**2. [gap] THM-024, step 2: the chosen path need not leave an extra copy behind.**
- File: `research/algebraic/THM-024-forwarding.md`.
- Sentence: "follow a closed path from $i$ through every node and ending at $j$, always forwarding the copy that travels. Some node on it has at least two outgoing edges …; there an extra copy is left behind."
- Why: a path from $i$ to $j\ne i$ is not closed. If it is read as any path through every node that ends at $j$, the only branching node may be the endpoint $j$, where nothing is forwarded. Example: $M=\begin{pmatrix}0&1\\1&1\end{pmatrix}$, $i=1$, $j=2$. The path $1\to2$ visits every node and ends at $j$, but gives $e_1\to e_2$ with $c=0$. The case $i=j$ has the same problem if a path of length 0 is allowed ($n=1$). The claim $e_i\to e_j+c$, $c\ne0$, is true, and steps 3 and 4 need it.
- Fix: "Let $v$ be a node with at least two outgoing edges. Forward the travelling copy along a path from $i$ to $v$, then along one edge out of $v$, then along a path to $j$. Forwarding at $v$ leaves an extra copy behind, and copies never disappear."

**3. [imprecision] THM-024: the one-node graph without edges is not excluded.**
- Same file. Sentences: "Assume $E$ is strongly connected and is not a single cycle" and "every node has an outgoing edge and so a nonzero configuration never becomes $0$".
- Why: under the usual convention the graph with $n=1$, $M=(0)$ is strongly connected and not a cycle. Forwarding then deletes the copy, $S$ is not closed under addition, and step 2 fails. The theorem still holds trivially, since every configuration reaches $0$ and $K(E)=0$. However, "It is $K_0$ of the Leavitt path algebra of $E$" fails there: that algebra is the field, with $K_0=\mathbb Z$, because a sink carries no relation.
- Fix: add "and has at least one edge" to the assumption.

**4. [imprecision] THM-024, step 4 announces $S\cong K(E)$ but proves only that $\varphi$ is injective.**
- Same file. Sentence: "On nonzero configurations $\psi\varphi=\mathrm{id}$, so $\varphi$ is injective, which is the claim."
- Why: injectivity is enough for the theorem. Surjectivity is used later without proof: "In both networks the starts fall into exactly four classes" and "It gives the *number* of classes, $|\det(I-M)|=4$".
- Fix: add "Also $\varphi\psi=\mathrm{id}$, since $\varphi\psi[e_i]=[e_i]$ on the generators; so $\varphi$ is an isomorphism and every class contains a nonzero configuration."

**5. [imprecision] The THM-026 row in the note's table claims a classification that is not proved.**
- File: `research/algebraic/THM-025-028-from-university-questions.md`, table at the top.
- Sentence: "$K_0$ commutes with filtered colimits; which groups are $K_0$ of a commutative ring", with proof status "complete; existence of a ring with $K_0\cong\mathbb Z/n$ cited".
- Why: part (c) proves only a necessary condition: for $R\ne0$, $\mathbb Z$ is a direct summand. The note does not address which groups $\mathbb Z\oplus G$ occur. The registry entry is worded correctly.
- Fix: use the registry wording. Alternatively add, as a cited result, the converse: by Claborn's theorem every abelian group $G$ is the class group of a Dedekind domain $D$, and $K_0(D)\cong\mathbb Z\oplus G$. That would make the classification true. I quote Claborn from memory; check it before use.

**6. [imprecision] The THM-027 status omits a third input.**
- Files: the same note (table row and the "Cited inputs" sentence), `results.json`, and the status tables in `README.md`, `RESEARCH_STATE.md` and `papers/k0-foundations/main.tex`.
- Sentence: "complete modulo Swan and the hairy ball theorem".
- Why: statement 3 also uses "bundles on a compact space pulled back along a null-homotopic map are trivial", that is, homotopy invariance of vector bundles. It is standard, but it is neither proved in the note nor listed as cited, and a text search under `research/` found no other mention of homotopy invariance.
- Fix: list "homotopy invariance of pullbacks of vector bundles over compact Hausdorff spaces" among the cited inputs and in the status.

**7. [imprecision] THM-028 (b): the missing reference for Matsumoto's theorem.**
- Same note. Sentence: "Weibel III; the number was not found, search log entry 8".
- Why: as I remember it, this is Theorem 6.1 of Chapter III, §6 of the K-book. I had no copy to check.
- Fix: verify that number and record it.

## What I compared, item by item

- **THM-024.**
  - The side convention is right: the subgroup spanned by the rows of $I-M$ is the image of $I-M^T$ on columns.
  - The diamond, the equivalence relation, compatibility with addition and "divisible commutative semigroup is a group" are correct. Zero steps are covered.
  - "Nonzero" is needed. The hypothesis "not a single cycle" is needed for the proof ($S$ is a group), but not for the truth of the statement: on a cycle the class is the number of copies, and equal numbers can meet. This is not a defect.
  - My proof is different: it uses a positive firing vector from the Perron eigenvector.
  - Every entry of the $A$/$B$ table is right. So are the characteristic polynomial, the groups, the gcd remark, the delayed-edge example and limits 1 and 2.
- **THM-025.** Contravariance of $H$, the left-module structure, $Re=\{f:f=fe\}$, the directions of $a$ and $b$, $P=0$, and the non-transitivity remark ($(0,0)\sim(\infty,\infty)\sim(1,0)$ without the witness, but $(0,0)\not\sim(1,0)$) are all correct.
- **THM-026.** Lifting idempotents and equivalences to a finite stage is correct, including varying matrix sizes and a zero colimit. The transition $c_m\mapsto(m+1)c_{m+1}$ is right. In (c), $n\ge2$ is stated where it is needed. In (d), $n=1$ gives the zero group, consistently.
- **THM-027.** The exterior power argument is valid ($S^2$ is connected, so the ranks are forced). The $S^5\setminus\{\mathrm{pt}\}$ argument is correct and differs from mine, which uses $c_1$. Signs: $X^2=-p$ and $q_+X=iq_+$, so $q_+$ does give the $+i$-eigenbundle, and $v\mapsto\frac12(v-iJv)$ is a complex isomorphism from $L$ onto it.
- **THM-028.** (a) The $E_{n-1}\subset GL_n$ device is correct and proves the result only for the stable group, as claimed. (b) Characteristic 2, $q=2$ and $q=3$ (where $u=1-u=2$) all work.
- **THM-037 and section 5.** The conductor square, the units, $(1+tf)(1+tg)=1+t(f+g)$, surjectivity of the determinant onto $\mathrm{Pic}$, and the splitting are correct in every characteristic. The two cited theorems are the ones used. Finite generation of $T^\times$ comes from THM-033, which is Roquette's theorem and is proved in the same paper, so it is not a hidden input. Dimension 3 and "not normal" are right. The "Why" paragraph agrees with the paper's main theorem, whose short proof I read and found consistent.

## Numerical checks

- Copies of `exp006.py` and `exp007.py` ran with 0 disagreements. EXP-006 gives $91+91=182$ pairs, as the note says. EXP-007 covers the 46 primes up to 200 and 361 rational points.
- In EXP-006 "do not meet" means "not found with at most 60 copies". The theorem, not the search, proves that these pairs never meet.
- My script `chk.py` tested THM-024 on all 144 strongly connected two-node graphs with entries at most 3, for starts of at most 3 copies. With a cap of 45 copies, four pairs in two graphs had equal class but no meeting found. `chk2.py` found meetings for all four at cap 60, so there is no disagreement.
- The Matsumoto quotient is trivial for $q=2,3,4,8,9,16,25,27,49$. EXP-007 tests primes only.

## Not checked

- The cited sources themselves. I tried to open arXiv math/0412243 (REF-013), but the network settings refused it. So Theorem 3.5, Lemma 4.3 and Remark 6.7 were judged from the note and the search log, not from the text. The same holds for REF-012, REF-014, REF-016 and the theorem numbers in Weibel. Franks' theorem is stated as I know it.
- The proofs of Matsumoto, Swan, hairy ball, units–Pic and the fundamental theorem.
- The Lean code, the paper's own proof of Roquette's theorem in detail, the priority statements ("not found in the literature"), the emailed acknowledgement, and the percentages in `lab/README.md`.
- Questions Q1 and Q2 of EXP-007, beyond running them.
