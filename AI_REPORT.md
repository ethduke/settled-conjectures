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
  For `MostarBipartite.lean`, Codex agents used the earlier mathematical analysis, Lean prototypes
  and the level graph lemmas from Problem 1. They completed the proof and checked the standalone file.
  A separate Codex agent reviewed the statement against local source extracts and ran independent
  calculations. It used the build and axiom reports from the proof team.
  For `A403472.lean` and `A001840.lean`, Codex developed the arguments and wrote the proofs.
  The authoring session checked 18 coefficients of A403472 by direct cubing. For A001840 it compared
  series division with rational Taylor bounds through index 100,000. Two other Codex sessions
  reviewed one proof each, recompiled the files and checked the published terms independently.
  For `TrotignonMinimality.lean`, Codex proved the lower bound and wrote the Python generator.
  The Lean kernel checks the embedded certificates and their coverage. Independent review of this extension is pending.
  For `Wang624.lean`, Codex formalized the two partition definitions, proved their equivalence
  to Trotignon’s after relabeling and applied the original graph theorem.
  For `WangMinimum.lean`, Codex adapted the orbit proof, generated six new decision trees and
  proved the symmetry requirement and the exact minimum. Codex also wrote the order-16
  classification proof for Trotignon, the second Wang witness, its nonisomorphism proof and
  a separate Python replay. For the exact count Codex enumerated 443 representatives, wrote the
  Lean upper and lower bounds, proved the cardinality of the isomorphism quotient and wrote
  a Python replay that independently searches for isomorphisms and complementing permutations.
  Codex constructed the two families for arbitrary orders, generated the three finite state
  certificates, proved the induction and combined it with both minimum theorems.
  The new standard-library modules were also checked on a temporary RunPod CPU instance.
  For v1.9.0 Codex developed and formalized the cubic and exponential gap proofs and revised
  the paper. Three AI reviewers from the same model family examined the source definitions,
  classification and growth arguments. A clean RunPod build verified the 63 project modules
  and two audit modules. The [review](trotignon-1308.6139/review/README.md) distinguishes
  the computational Berge and skew partition observations from the Lean results.
  Independent human review is pending.
  For `BoundedCycles.lean`, Codex derived the formula, wrote the proof and checked it in the
  pinned Lean environment. It also tested the diameter and word lengths by character sums.
  The file reuses the rank and word-distance arguments in `ExplicitDiameters.lean`.
  For `ExactSupport.lean`, Codex developed the proof of the corrected formula and formalized it.
  The authoring session checked all 276 parameter pairs with 4 ≤ k ≤ n ≤ 26 by exact character
  calculations and compiled the standalone proof. A local Lean check proved the diameter theorem
  with the definitions from `ExplicitDiameters.lean`. Independent review is pending.
  For `CycleHardness.lean`, Claude Opus 5.6 found the reduction for bounded cycles, wrote the proofs
  and compiled them. A search then showed that the reduction for bounded support is due to Rutter.
  A brute-force check of the block costs agreed on 418 small instances. A separate Claude agent refereed
  the file and the text. It passed both reductions and found a gap in the text for fixed k, now corrected.
  After the review the authoring session added `dist_suppLe_eq_iff_threePartition`, which the referee did not see.
- The tools were Claude Code and Codex with Lean 4.33.1 and Mathlib on a laptop.
- Dates: 2026-11-29 to 2026-12-24.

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
- Most proofs and reviews used models from the same family. This limits the independence of the review.
  The proofs and reviews of Problem 6, A403472 and A001840 used Codex. The referee for `CubicPancakeGirth.lean` was GLM-5.4,
  which read the file and the quotations from the paper but did not compile the file or run its own
  computation.
- The AI referee did not compare each statement. It did not compare the Queneau files (`queneau-periods`) and
  some of the Finch and VBB files with their sources. `BoundedCycles.lean` also awaits a full independent review.
- The searches for earlier work can be incomplete. Some CayleyPy table entries are results from older papers
  on interconnection networks with different names. `DETAILS.md` gives the earlier work that the agents found.
- Some results refute a printed value only as a limit for large n. They do not show that the value is a bad fit
  for small n. `DETAILS.md` says this for each such result.
- The prompts and the agent sessions are not published. The time and the cost were not recorded in full.

## How to report a problem

Open an issue in this repository. A difference between a Lean statement and its source is the most useful
report.
