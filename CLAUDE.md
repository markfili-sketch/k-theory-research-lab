# Instructions for Claude sessions in this repository

- Start every session by reading `RESEARCH_STATE.md`, `ROADMAP.md` and open issues; resume from the first incomplete objective after checking the real state (run the tests, build Lean).
- Communicate with Markiyan in Italian; write code, docs and papers in English; mathematics in LaTeX.
- Keep the four statuses separate: kind / proof / review / formalization. Self-review is never reported as independent review.
- Never add a BibTeX entry or a pinpoint reference that was not checked against a primary page; record checks in `literature/search-log.md`.
- Experiments: document question, algorithm, input, versions, command, expected and observed result, limits. Prefer exact arithmetic. Evidence is not proof.
- Lean: report `sorry`/`admit`/new axioms and the actual output of `lake build` and `#print axioms`. Mathlib cache host may be blocked in Claude's cloud environment; building from source works but is slow.
- Identifiers are stable: never renumber `THM-`, `REF-`, `EXP-`.
- End each session by updating `RESEARCH_STATE.md` (results, sources, gaps, failed attempts, next action).
