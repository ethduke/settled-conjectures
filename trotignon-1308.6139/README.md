# The smallest counterexample to Trotignon’s Conjecture 3.2

**The minimum is 16 vertices.** The domain is the positive multiples of four, as in [Trotignon, §3, page 10](https://arxiv.org/pdf/1308.6139#page=10). Dropping the divisibility condition changes the question.

[The original proof](TrotignonSelfComplementary.lean#L814) supplies a self-complementary graph on 16 vertices with no induced five-cycle, skew partition or symmetric partition. [The new theorem](TrotignonMinimality.lean#L2472) proves that 16 is the least order admitting such a counterexample. Both files use the same definitions. The statement makes no uniqueness claim.

## Why the search is exhaustive

A permutation taking a graph to its complement flips adjacency on every unordered pair. Two fixed vertices are impossible. Every odd power also flips adjacency, so it cannot fix two vertices or exchange the ends of a pair. An odd nontrivial cycle would violate the first rule. A cycle of twice an odd length would violate the second at its halfway point. Thus every nontrivial cycle has length divisible by four. At the orders in question there are no fixed vertices.

Lean uses conjugacy to reduce each permutation to one of six cycle types. For three four-cycles, shift each starting point to put an edge first. Reversing all three cycles while preserving those edges flips the three opposite-pair choices. By a majority argument and a permutation of blocks, the first two choices can both be made edges. Both possibilities for the third are checked.

| Order | Cycle lengths | Certificate leaves |
|---|---|---:|
| 4 | 4 | 4 |
| 8 | 8 | 16 |
| 8 | 4 + 4 | 256 |
| 12 | 12 | 60 |
| 12 | 8 + 4 | 896 |
| 12 | 4 + 4 + 4, third opposite pair present | 2,488 |
| 12 | 4 + 4 + 4, third opposite pair absent | 2,526 |

The seven trees have 6,246 leaves. Each fork covers both answers to one adjacency question. The checker propagates that answer through the permutation and tests a concrete witness at every leaf. A leaf can cover multiple completions of a partially specified graph. The count is therefore a count of proof cases, not of isomorphism classes.

## Reproduce

Use Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the root of a Lake project with that dependency, set `src` to the directory containing both Lean files and run the following in Bash.

```bash
src="$PWD/trotignon-1308.6139"
out=$(mktemp -d)
lake env lean -R "$src" -o "$out/TrotignonSelfComplementary.olean" "$src/TrotignonSelfComplementary.lean" &&
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -DwarningAsError=true -R "$2" "$2/TrotignonMinimality.lean"' bash "$out" "$src"
```

The final two axiom reports should list only `propext`, `Classical.choice` and `Quot.sound`. The certificates are embedded. Python is optional. Run `python3 "$src/check_trees.py"` with Python 3.10 or later to regenerate and compare every tree. The Lean soundness theorem applies to arbitrary trees.

## Prior work checked on December 14, 2026

The [2005 publication](https://doi.org/10.1016/j.endm.2005.06.014) and [2013 arXiv posting](https://arxiv.org/abs/1308.6139) are versions of the same work. The restriction to orders divisible by four matters. The definitions of the two partitions require four nonempty parts on pages 5 and 7.

- [Cao, Chen and Wang](https://arxiv.org/pdf/2312.10413) prove a special case for split graphs. They also cite a 2023 manuscript titled *On Trotignon’s conjecture on self-complementary graphs* in reference 2. No public copy of that manuscript was located for review.
- [Wang’s 2024 doctoral thesis, page 121](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=136) lists the even-order version as Conjecture 6.23 and a stronger version as 6.24. The same graph rules out the latter because it has neither partition even without the extra symmetry. This is a consequence of the graph properties, without a separate Lean statement for 6.24.
- [Release v1.1.0](https://github.com/ethduke/settled-conjectures/releases/tag/v1.1.0) already contained the Lean counterexample and [reported a computational minimality check](https://github.com/ethduke/settled-conjectures/blob/v1.1.0/DETAILS.md#self-complementary-graphs). The new file formalizes the lower bound.

The search covered the [OpenAlex citation list](https://api.openalex.org/works?filter=cites:W2073931908), Crossref, DataCite, Zenodo, GitHub code search and web searches for the source title, arXiv identifier, author names, and combinations of self-complementary, C5-free, skew, symmetric, diamond, rectangle, counterexample and 16 vertices. The five OpenAlex results included this project, a record predating the conjecture, two papers on other problems and the split-graph paper. Search indexes can miss relevant work. The search found no earlier public counterexample to the original statement or proof of its minimum order. Priority is unconfirmed.

Codex wrote the lower-bound proof and certificate generator. Independent human review of the formal statements remains open.
