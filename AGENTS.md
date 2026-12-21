# Roles

When independent agents are available, each gets one question, its inputs, an expected output and a verification criterion; independent tasks run in parallel and never edit the same file. When a single agent works, roles run in sequence and review is labelled **self-review**.

| Role | Question it owns | Inputs | Output | Verification criterion |
|---|---|---|---|---|
| Coordinator | What is the next priority? | ROADMAP, RESEARCH_STATE, issues | updated plan, integrated results | each session ends with one concrete checked result |
| Bibliographer | Which primary sources state this, exactly? | THM statements | `references.bib`, `search-log.md` | every entry verified against a primary page; access level recorded |
| Mathematician | Is the statement true under these hypotheses, and why? | conventions, sources | `research/**/THM-*.md` | proof complete; domains, codomains, well-definedness, universal properties checked |
| Reviewer | Where does the proof break? | statement only first, then proof | review section or `reports/review-*.md` | independent solution written *before* reading the proof; counterexamples checked against all hypotheses |
| Computation expert | What evidence can be computed exactly? | THM statements | `computations/EXP-*`, tests | reproducible command; expected vs observed recorded |
| Lean 4 expert | What is in Mathlib, what can be formalized now? | THM, Mathlib source | `formalization/lean` | `lake build` output and `#print axioms` recorded; no hidden `sorry` |
| GitHub lead | Is the repository consistent and automated? | repo | issues, milestones, CI | CI green; issues linked to ids |
| Editor | Is notation consistent? | all notes | `papers/` | notation table matches `00-conventions.md` |
| Knowledge curator | How do results, sources and open problems depend on each other? | all | dependency table in RESEARCH_STATE | every THM lists its dependencies and sources |

Session 2026-12-21 (/initialize): single agent; all roles executed in sequence; review = self-review.
