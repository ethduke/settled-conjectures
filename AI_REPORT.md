# AI proof report

This file tells you how the proofs in this repository were made and what was checked. It follows the idea of a
short "AI proof report" in place of a paper.

## Who did the work

- AI tools wrote all Lean code and all text in this repository. The AI is not an author.
- One person (GitHub account `ethduke`) selected the goals, approved each publication and is responsible for the
  repository.
- Models: Claude Fable 5.2 (Anthropic) as the primary agent. The helper agents were Claude Opus and Claude Sonnet.
  The AI referee for `CubicPancakeGirth.lean` was GLM-5.4 (Z.ai), a model from a different company.
  GLM-5.4 agents also found the candidate claim for `IntervalTransmissionIrregular.lean`; Claude agents
  checked it, wrote the proof and refereed it.
- Harness: Claude Code, with Lean 4.33.1 and Mathlib on a laptop.
- Dates: 2026-11-29 to 2026-12-10.

## How the claims were selected

- Agents searched recent arXiv papers, the OEIS and the CayleyPy tables for claims that are explicit, small and
  marked as open.
- Before work on a claim, agents searched arXiv, GitHub and the related literature for an earlier solution.
- The number of claims that the agents examined was not recorded. Most candidates were rejected before any
  proof work, because other people had a solution or because the claim was too hard.

## Results that are not in this repository

These proofs were completed, but a check found earlier work. They are not published here.

| Claim | Why it is not here |
|---|---|
| arXiv:2607.07638, Conjecture 4.1(i), failure at p = 3 | In print: Calderon, arXiv:2610.04772 |
| CayleyPy-3, Table 4, (i,i+1,i+2) without inverses, diameter | Lean proof in `logical-intelligence/cayley-adj3` (2026-05) |
| arXiv:2601.12597, counterexample at n = 18 | On Zenodo (2026-11-15) |
| arXiv:2605.20243, Problem A, wheel transposition diameter | In print as the wheel network CW_n (2012, 2020) |
| A set of corrections to CayleyPy-3 tables | The AI referee found that the source papers give a smaller scope |

## What was checked, and how

- The Lean kernel checks each proof. `axioms.txt` gives the output of `#print axioms` for each main theorem.
  Each one uses only `propext`, `Classical.choice` and `Quot.sound`.
- No proof uses `sorry` or `native_decide`.
- A second AI agent (the AI referee) compared Lean statements with their sources. For most results it also
  did the small cases again with its own code. `DETAILS.md` (section Review) lists the statements that it
  compared.
- `STATEMENTS.md` gives the file and line of each main theorem.

## Known gaps

- No human compared the Lean statements with the sources. This is the most important gap. A proof can be
  correct while its statement is different from the claim in the paper.
- The AI referee is not independent of the AI that wrote the proofs in the full sense: both are Claude models.
  The exception is `CubicPancakeGirth.lean`. Its referee was GLM-5.4, which read the file and the quotations
  from the paper but did not compile the file and did not run its own computation.
- The AI referee did not compare each statement. It did not compare the Queneau files (`queneau-periods`) and
  some of the Finch and VBB files with their sources.
- The searches for earlier work can be incomplete. Some CayleyPy table entries are results from older papers
  on interconnection networks with different names. `DETAILS.md` gives the earlier work that the agents found.
- Some results refute a printed value only as a limit for large n. They do not show that the value is a bad fit
  for small n. `DETAILS.md` says this for each such result.
- The prompts and the agent sessions are not published. The time and the cost were not recorded in full.

## How to report a problem

Open an issue in this repository. A difference between a Lean statement and its source is the most useful
report.
