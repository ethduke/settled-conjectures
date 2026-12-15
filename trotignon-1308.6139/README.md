# Minimum counterexample order for Trotignon 3.2 and Wang 6.24

**The minimum is 16 vertices for both conjectures.** Trotignon’s domain is the positive multiples of four, as in [Trotignon, §3, page 10](https://arxiv.org/pdf/1308.6139#page=10). Dropping the divisibility condition changes the question.

[The original proof](TrotignonSelfComplementary.lean#L814) supplies a self-complementary graph on 16 vertices with no induced five-cycle, skew partition or symmetric partition. [The new theorem](TrotignonMinimality.lean#L2472) proves that 16 is the least order admitting such a counterexample. Both files use the same definitions. The statement makes no uniqueness claim.

## Wang’s Conjecture 6.24

In [Shenghua Wang’s 2024 thesis, p. 121](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=136), Conjecture 6.24 requires a self-complementary rectangle or diamond partition in every even-order self-complementary graph with no induced five-cycle. [Pages 23–24](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=38) give the induced-subgraph convention. We use positive orders to exclude an empty graph objection.

[Wang624.lean](Wang624.lean) uses the [four nonempty parts on p. 94](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=109) in Wang’s own order. Lean proves both directions of the following translations.

| Wang’s partition | Trotignon’s partition | Order of Wang’s parts used for A, B, C, D |
|---|---|---|
| Rectangle | Symmetric | V₁, V₂, V₄, V₃ |
| Diamond | Skew | V₃, V₄, V₁, V₂ |

Following [p. 19](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=34) and [the proof of Lemma 5.6](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=110), the formalization allows an isomorphism to the complement to permute the four parts. The upper bound is independent of this choice. [Wang.G16_no_partition](Wang624.lean#L91) excludes either partition with **any** additional condition, including the condition that is always true.

[Wang.G16_counterexample624](Wang624.lean#L104) uses the original graph unchanged. [Wang.not_conjecture624](Wang624.lean#L109) refutes the conjecture. The [lower bound](WangMinimum.lean#L520) proves that every smaller positive even self-complementary graph without an induced five-cycle has a rectangle or diamond partition preserved by some isomorphism to its complement. Combining these gives [Wang.smallest_counterexample624](WangMinimum.lean#L531).

The distinction matters for the lower bound. A graph could have an ordinary partition and still fail Wang’s requirement. Each partition witness therefore supplies a label for every vertex, one representative of each label, and a map on the four labels. Lean checks the cross-part edges and nonedges and verifies that applying the complementing permutation to a vertex has the prescribed effect on its label. Surjectivity on vertices and labels makes the label map a permutation.

## Why the search is exhaustive

A permutation taking a graph to its complement flips adjacency on every unordered pair. Two fixed vertices are impossible. Every odd power also flips adjacency, so it cannot fix two vertices or exchange the ends of a pair. An odd nontrivial cycle would violate the first rule. A cycle of twice an odd length would violate the second at its halfway point. Thus every nontrivial cycle has length divisible by four. At the orders in question there are no fixed vertices.

Lean uses conjugacy to reduce each permutation to one of six cycle types. For three four-cycles, shift each starting point to put an edge first. Reversing all three cycles while preserving those edges flips the three opposite-pair choices. By a majority argument and a permutation of blocks, the first two choices can both be made edges. Both possibilities for the third are checked.

### Wang’s lower bound

Even order rules out the single possible fixed point, so among positive orders below 16 only 4, 8 and 12 remain. For a complementing 12-cycle, its cube still flips adjacency and has three cycles of length four. This lets the proof use the three-block case, since Wang’s conclusion needs just one complementing permutation preserving the partition.

| Order | Cycle lengths | Induced five-cycle | Diamond | Rectangle |
|---|---|---:|---:|---:|
| 4 | 4 | 0 | 0 | 2 |
| 8 | 8 | 0 | 2 | 0 |
| 8 | 4 + 4 | 0 | 12 | 16 |
| 12 | 8 + 4 | 32 | 8 | 32 |
| 12 | 4 + 4 + 4, third opposite pair present | 180 | 89 | 43 |
| 12 | 4 + 4 + 4, third opposite pair absent | 151 | 77 | 11 |
| **Total leaves** | | **363** | **188** | **104** |

The six trees have 655 leaves. Each branch can stop as soon as the specified pairs suffice for a witness. The kernel verifies both branches of every question through `verify_ok` and checks the six concrete trees with `decide +kernel`.

### Trotignon’s lower bound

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

Use Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the root of a Lake project with that dependency, set `src` to the directory containing the Lean files and run the following in Bash.

```bash
src="$PWD/trotignon-1308.6139"
out=$(mktemp -d)
lake env bash -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  for f in TrotignonSelfComplementary TrotignonMinimality Wang624 WangMinimum; do
    lean -DwarningAsError=true -R "$2" -o "$1/$f.olean" "$2/$f.lean"
  done
' bash "$out" "$src"
```

The axiom reports should list only `propext`, `Classical.choice` and `Quot.sound`. The certificates are embedded. To regenerate and compare both sets of trees with Python 3.10 or later, run the following optional checks.

```bash
python3 "$src/check_trees.py"
python3 "$src/check_wang.py"
```

## Prior work checked on December 14–15, 2026

The [2005 publication](https://doi.org/10.1016/j.endm.2005.06.014) and [2013 arXiv posting](https://arxiv.org/abs/1308.6139) are versions of the same work. The restriction to orders divisible by four matters. The definitions of the two partitions require four nonempty parts on pages 5 and 7.

- [Cao, Chen and Wang](https://arxiv.org/pdf/2312.10413) prove a special case for split graphs. They also cite a 2023 manuscript titled *On Trotignon’s conjecture on self-complementary graphs* in reference 2. No public copy of that manuscript was located for review.
- [Wang’s 2024 doctoral thesis, page 121](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=136) lists the even-order version as Conjecture 6.23 and a stronger version as 6.24. The same graph rules out the latter because it has neither partition even without the extra symmetry. The [v1.4.0 notes](https://github.com/ethduke/settled-conjectures/blob/v1.4.0/trotignon-1308.6139/README.md) already observed this implication. The Wang proofs formalize that implication and establish minimality separately.
- [Release v1.1.0](https://github.com/ethduke/settled-conjectures/releases/tag/v1.1.0) already contained the Lean counterexample and [reported a computational minimality check](https://github.com/ethduke/settled-conjectures/blob/v1.1.0/DETAILS.md#self-complementary-graphs). `TrotignonMinimality.lean` formalizes that lower bound.

The search covered the [OpenAlex citation list](https://api.openalex.org/works?filter=cites:W2073931908), Crossref, DataCite, Zenodo, GitHub code search and web searches for the source title, arXiv identifier, author names, and combinations of self-complementary, C5-free, skew, symmetric, diamond, rectangle, counterexample and 16 vertices. The five OpenAlex results included this project, a record predating the conjecture, two papers on other problems and the split-graph paper. Search indexes can miss relevant work. The search found no earlier public counterexample to the original statement or proof of its minimum order. Priority is unconfirmed.

A separate search for Wang’s claim covered scholarly and web search, the [authors’ publications](https://web.comp.polyu.edu.hk/csycao/pub.htm), GitHub, OpenAlex citing records for the split-graph paper, Zenodo and DataCite. Queries combined the conjecture number, names, partition terminology and self-complementarity. No earlier independent public refutation or Lean proof was found. [Cao, Chen and Wang, p. 3](https://arxiv.org/pdf/2312.10413#page=3) cite examples where a partition exists without a self-complementary one. That observation alone does not establish the even-order and induced-five-cycle-free hypotheses of 6.24. Their cited 2023 manuscript remains unverified.

On December 15 we repeated the search with Tavily, web search and GitHub code search. Four Tavily queries covered Conjecture 6.24, the two partition names, the exact minimum, the title of the 2023 manuscript and Lean proofs. We found no earlier independent public proof of Wang’s minimum. The search cannot rule out unindexed or unpublished work.

Codex wrote both lower-bound proofs, the certificate generators and the Wang formalization. Independent human review of the formal statements remains open.
