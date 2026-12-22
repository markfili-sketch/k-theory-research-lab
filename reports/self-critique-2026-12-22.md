# Self-critique of the K-theory lab (2026-12-22)

Written by the agent that built the lab. Markiyan asked what it would change in the lab's logic. Each point gives the problem, the evidence for it, and the change. Changes marked **done** are in this commit.

## 1. Statuses drifted between documents → one registry (done)

*Evidence.* Three times in two days the same result showed different statuses in `README.md`, `RESEARCH_STATE.md`, the notes and the paper. An outside reading caught it; the lab did not.
*Change.* `research/results.json` is now the only place where the four statuses are edited. `scripts/results.py` generates the tables in `README.md` and `RESEARCH_STATE.md` and fails CI if:
- a table is stale;
- a file is missing;
- a Lean declaration listed is not in the axiom check;
- "compiled" is claimed without a declaration.

## 2. "Independent review" overstated the independence → relabelled (done)

*Evidence.* Every reviewer was an AI agent of the same model family as the author. Review round 2 reported "0 errors" and missed a circular step in THM-008, which an external reading found.
*Change.* The review status is now "AI review" (separate agent, own solution first), distinct from a human review, which no result has yet. The conventions define the values. The next real improvement needs a person: one human referee for THM-008 and THM-010, the two proofs with the most moving parts.

## 3. The lab reproduces known results and has no research question yet

*Evidence.* THM-001–022 are all known (THM-022 is a standard deduction). The apparatus (proof notes, AI review, Lean, exact experiments, CI) works, but it has only been pointed at textbook statements.
*Change (proposal).* Keep the "verified expository library" honest as a goal, and add one question where the apparatus can contribute something checkable:
  - (a) **Certified computation of ordered $K_0$ for finite-dimensional algebras over $\mathbb F_q$.** Given an algebra by structure constants, output $(K_0,K_0^+,[A])$ with a certificate:
    - primitive idempotents;
    - the Cartan matrix;
    - a Lean-checkable reduction through THM-006/007/008 and $K_0(A)\cong K_0(A/J)$.

    THM-022 is the first instance. Group algebras $\mathbb F_p[G]$ for small non-abelian $G$ are the next, where the answer is the number of $p$-regular conjugacy classes.
  - (b) **Formal side.** Formalize THM-008 using Mathlib's "projective over local is free". THM-022 then follows in Lean by composing `Product.lean` with it.
  - (c) $K_0(\mathbb Z[C_p])$ via Rim (issue #17), once a primary source is in hand.

## 4. Experiments partly re-check their own assumptions

*Evidence.* EXP-004 hard-codes the expected values, and the review of EXP-002 found that the modular "independent" check compared against the coset count. Both are fixed or labelled. The general risk remains: an experiment written from the theorem tends to test the theorem's conventions, not its truth.
*Change.* For each experiment, the docstring says which checks are independent of the predicted value and which are convention checks (done for EXP-002 and EXP-004). New experiments should include at least one negative control that the check is able to fail (done: swap regression in EXP-004, multiplicity in EXP-002).

## 5. Lean coverage is now real but uneven

*Done.* THM-001, 003 ($r=2$), 004, 005 (commutative base), 006, 007, the $F\times M_2(F)$ values, and $\mu(s_*x)=nx$. 36 declarations, standard axioms only.
*Gaps.*
- Positive cones are not formalized.
- THM-005 does not cover a noncommutative base (Mathlib's tensor product needs a commutative one).
- THM-008–012 are not formalized.

The highest value per effort is THM-008 (it unlocks THM-022), then the cone of THM-011a.

## 6. The roadmap still rests on an unconfirmed assumption

*Evidence.* Issue #9 (Markiyan's background) is open since day one, and the pacing of M3–M6 depends on it.
*Change (needs Markiyan).* A five-question self-assessment. Until then, the roadmap stays as it is.

## 7. Process

- The cloud GitHub proxy appends an automated tool footer to every PR body (PRs #19–#21 carry it). That violates the repository rule against tool mentions. From now on: push a branch, wait for green CI on it, then fast-forward `main`, with no PR. Only Markiyan can remove the footer from the three existing PR bodies on github.com.
- The paper should open with the $F\times F$ versus $F\times M_2(F)$ example, as the consolidation plan suggests, and link each statement to its registry entry. Done in the closing round (§8).

## 8. Closing round (2026-12-22)

Markiyan has no outside reader available. So "no human review" is now a stated limitation in README, ROADMAP, RESEARCH_STATE and the paper, not an open task, and no AI review is called human.
- §5: THM-008 (commutative local), THM-009 (PID), THM-002 and the cone of $F\times M_2(F)$ are compiled (45 declarations). THM-010, general THM-011, THM-012 and the noncommutative cases are closed as out of reach of Mathlib, with the missing step written in `RESEARCH_STATE.md`.
- Rim (issue #17): THM-023, AI review 5, findings applied.
- §7: paper restructured; its status table is generated from the registry and checked in CI.
- Still open: §3 (a research question beyond known results) is the next phase; §6 needs Markiyan.
