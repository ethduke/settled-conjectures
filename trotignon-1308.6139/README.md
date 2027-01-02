# Counterexample orders for Trotignon 3.2 and Wang 6.24

**How often does the extra symmetry condition matter?** Let $T(n)$ and $W(n)$ count counterexamples to Trotignon and Wang up to graph isomorphism. At order 16 their difference $D(n)=W(n)-T(n)$ is 442. It is positive at every multiple of four from 16 onward. The new theorem gives

$$
\log_2 D(n)=\Theta(n^2)\quad (4\mid n,\ n\to\infty).
$$

See the [paper, version 3](paper/trotignon-wang.pdf) ([TeX](paper/main.tex)), [cubic bound](STRICT_GAP.md), [exponential bound](EXPONENTIAL_GAP.md), [Lean theorem](ExpGrowth.lean#L86) and [audit](review/README.md). For $4\mid n$ and $n\ge4096$ the explicit bounds are $2^{\lceil n^2/128\rceil}\le D(n)\le 2^{n^2}$.

[![Partition rules and adjacency matrices for the two minimum witnesses](poster/preview.png)](poster/poster.pdf)

[A1 poster](poster/poster.pdf) · [Poster source](poster/poster.tex) · [Witness checker](paper/check_examples.py)

**Both conjectures fail at precisely 16, 20, 24, 28, … vertices.** At every such order the same graph refutes both. The [proof guide](ALL_ORDERS.md) describes the construction and the [three theorems](AllOrders.lean#L52). Run `lake env bash /path/to/check_orders.sh` with the pinned Mathlib to verify these results separately from the classification below.

**The minimum is 16 vertices for both conjectures.** Trotignon’s domain is the positive multiples of four, as in [Trotignon, §3, page 10](https://arxiv.org/pdf/1308.6139#page=10). Dropping the divisibility condition changes the question.

[The original proof](TrotignonSelfComplementary.lean#L814) supplies a self-complementary graph on 16 vertices with no induced five-cycle, skew partition or symmetric partition. [The new theorem](TrotignonMinimality.lean#L2472) proves that 16 is the least order admitting such a counterexample. Both files use the same definitions. At order 16, [the uniqueness results](#uniqueness-at-order-16) differ. The original graph is unique up to isomorphism for Trotignon. Wang has [exactly 443 isomorphism classes](#exactly-443-classes-for-wang).

## Wang’s Conjecture 6.24

In [Shenghua Wang’s 2024 thesis, p. 121](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=136), Conjecture 6.24 requires a self-complementary rectangle or diamond partition in every even-order self-complementary graph with no induced five-cycle. [Pages 23–24](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=38) give the induced-subgraph convention. We use positive orders to exclude an empty graph objection.

[Wang624.lean](Wang624.lean) uses the [four nonempty parts on p. 94](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=109) in Wang’s own order. Lean proves both directions of the following translations.

| Wang’s partition | Trotignon’s partition | Order of Wang’s parts used for A, B, C, D |
|---|---|---|
| Rectangle | Symmetric | V₁, V₂, V₄, V₃ |
| Diamond | Skew | V₃, V₄, V₁, V₂ |

**Interpretation used throughout.** Following [Wang’s Figure 1.10](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=34) and [the proof of Lemma 5.6](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=110), a partition is self-complementary if **some isomorphism from the graph to its complement permutes the four parts as an unordered family**. For a surjective color map $p$ this asks for an isomorphism $f$ and a permutation $\tau$ of the colors with $p(f(v))=\tau(p(v))$ for every vertex $v$. See [the exact predicate](Wang624.lean#L35) and [tests of other interpretations](review/reviewer_definition/REVIEW.md).

The [original witness](Wang624.lean#L91) has neither ordinary partition. This gives the upper bound of 16 on the minimum order regardless of additional symmetry requirements. The matching lower bound, the count of 443 and the growth theorem use the interpretation above.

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

## Uniqueness at order 16

The two minimum orders coincide. The two sets of minimum counterexamples differ.

| Claim | Isomorphism classes at order 16 | Lean theorem |
|---|---:|---|
| Trotignon 3.2 | Exactly one | [Trotignon.unique_minimum](TrotignonUnique.lean#L453) |
| Wang 6.24 | Exactly 443 | [Wang.exact_minimum624](WangCount.lean#L58) |

### Why Trotignon has only one

Take an arbitrary self-complementary simple graph on 16 vertices. A complementing permutation has at most one fixed point and every other cycle has length divisible by four. Thus it has no fixed point here. Its possible cycle lengths are 16, 8+8, 12+4, 8+4+4 and 4+4+4+4. Cubing a permutation of type 12+4 gives four 4-cycles and still exchanges adjacency and nonadjacency.

For each 4-cycle we can choose a starting vertex so its first consecutive pair forms an edge. Replacing the permutation by its inverse and reversing the cyclic orders flips every first opposite pair while preserving those first edges. Permuting the blocks then puts the present opposite pairs first. This leaves at most half of the opposite pairs absent.

Each branch asks about one orbit of unordered pairs. The two children cover both possible answers. The [checker](Order16Check.lean) proves that a leaf supplies an induced five-cycle, a skew partition, a symmetric partition or a bijection preserving adjacency in both directions to the original `G16`. The last alternative is the only one possible for a counterexample.

| Cycle lengths | Absent first opposite pairs in 4-cycles | Induced C₅ | Skew | Symmetric | Isomorphic to G16 |
|---|---:|---:|---:|---:|---:|
| 16 | — | 40 | 2 | 8 | 0 |
| 8+8 | — | 1,360 | 236 | 32 | 64 |
| 8+4+4 | 0 | 1,127 | 693 | 102 | 0 |
| 8+4+4 | 1 | 1,002 | 595 | 79 | 0 |
| 4+4+4+4 | 0 | 38,765 | 11,301 | 361 | 0 |
| 4+4+4+4 | 1 | 36,616 | 10,074 | 375 | 0 |
| 4+4+4+4 | 2 | 37,138 | 10,579 | 369 | 32 |
| **Total** | | **116,048** | **33,480** | **1,326** | **96** |

The 150,950 leaves are proof cases. A single leaf may cover many labeled completions, and the same graph may occur in several cases. All 96 isomorphism leaves give explicit maps to one graph.

### A different minimum counterexample for Wang

[Wang.H16](WangDistinct.lean#L18) has a vertex of degree 10. Every vertex of `G16` has degree 6 or 9. Since graph isomorphisms preserve degree, these graphs cannot be isomorphic. Both are self-complementary and have no induced five-cycle.

The new graph has an [ordinary diamond partition](WangDistinct.lean#L393). In Wang’s order its parts are {6,10,14}, {7,15}, {0,1,2,3,4,5,8,9,12,13} and {11}. This is a skew partition after relabeling, so the graph satisfies Trotignon’s conclusion.

However, no isomorphism to its complement permutes the parts of **any** diamond or rectangle partition. To see why the search is small, let σ = (0 1 2 3)(4 5 6 7)(8 9 10 11)(12 13 14 15). This permutation flips adjacency. Any automorphism must send vertex 8 to one of the two degree-10 vertices, 8 and 10. Degrees and adjacency to already fixed vertices force an automorphism fixing 8 to be the identity. Since σ² sends 8 to 10, the only automorphisms are the identity and σ². Therefore the only complementing permutations are σ and its inverse, which preserve the same unordered partitions.

If σ permutes four labels, the permutation of labels and one starting label per cycle determine all vertex labels. The proof checks 24 × 4⁴ = 6,144 possibilities. Each assignment omits a label or violates a required pair for each partition type. This shorter proof of nonuniqueness is independent of the full count.

## Exactly 443 classes for Wang

[Wang.exact_minimum624](WangCount.lean) proves that 16 is the least order and that the quotient of the order-16 counterexamples by graph isomorphism has cardinality **443**. [Wang.enumerate624](WangCount.lean) states the same classification directly using the original predicates. It gives a family indexed by `Fin 443`, proves each graph fails the conjecture, separates every pair of indices and assigns each counterexample a unique index up to isomorphism. A choice of complementing permutation is never part of the counted object.

The [graph6 file](wang16.g6) has one graph per line. The [CSV](wang16.csv) uses zero-based indices and 16 decimal adjacency rows per graph, with vertex j in bit j. The entry at index 48 is isomorphic to G16. H16 is entry 58. The auxiliary column counting complementing permutations comes from the Python replay. It gives 412 classes with two, two with four, and 29 with eight. The count of 443 classes itself is proved in Lean.

### Coverage

Use the same cycle reductions as for Trotignon. [WangCover.lean](WangCover.lean) checks the induced cycle, preserved partition or explicit isomorphism at each leaf. [WangUpper.lean](WangUpper.lean) proves coverage of the cycle types. A partition leaf must give the action on the four labels. Each isomorphism leaf checks a bijection against one of the 443 matrices in [WangData.lean](WangData.lean).

| Cycles | Absent first opposite pairs | Induced C₅ | Preserved diamond | Preserved rectangle | Isomorphism |
|---|---:|---:|---:|---:|---:|
| 16 | — | 40 | 2 | 8 | 0 |
| 8+8 | — | 1,360 | 236 | 32 | 64 |
| 8+4+4 | 0 | 1,127 | 693 | 102 | 0 |
| 8+4+4 | 1 | 1,002 | 595 | 79 | 0 |
| 4+4+4+4 | 0 | 46,513 | 13,621 | 1,191 | 16,512 |
| 4+4+4+4 | 1 | 40,804 | 10,842 | 875 | 10,128 |
| 4+4+4+4 | 2 | 42,534 | 11,016 | 902 | 9,312 |
| **Total** | | **133,380** | **37,005** | **3,189** | **36,016** |

These 209,590 leaves are proof cases. Several labelings can lead to the same class. A leaf can also settle many possible graphs at once.

### Distinctness and exclusion of every symmetry

For vertices i and j, let d(j) be degree, c(i,j) the common-neighbor count and e(i,j) the adjacency bit. [WangInvariant.lean](WangInvariant.lean) proves that isomorphisms preserve the vertex value

`b(i) = ∑ⱼ (32 d(j) + 2 c(i,j) + e(i,j) + 1)⁷`

and the graph score ∑ᵢ b(i)². The scores in the catalog are increasing except for the tie at indices 173 and 174. For this pair Lean checks a search through partial bijections preserving b and adjacency. No full bijection survives. The proof does not assume that a numerical score is collision-free.

Each representative is self-complementary and has no induced five-cycle. To exclude a preserved partition we have to consider every isomorphism to the complement. Entry 48 inherits the stronger no-partition theorem for G16. For each other entry, choose the standard rotation t of its four 4-cycles. Any complementing permutation is t composed with an automorphism. The same partial-bijection checker searches for all automorphisms. At each complete branch, a relabeling puts the resulting complementing permutation into the standard four-cycle form.

[WangExclusions.lean](WangExclusions.lean) checks all 24 actions on labels and all 256 choices of starting labels. The checker uses bit sets to test many relabeled graphs together. Each candidate misses a label or requires pairs whose sets of compatible graphs have empty intersection. The induced-cycle test works the same way with the ten pairs of a five-cycle. [WangLower.lean](WangLower.lean) combines these facts. [WangCount.lean](WangCount.lean) proves that the map from the indices to the quotient is bijective.

Combining this with Trotignon's classification, exactly 442 of Wang's 443 classes admit an ordinary rectangle or diamond, yet none of those partitions can be preserved by a complementing permutation. G16 is the sole class that has neither ordinary partition.

## Langlands-style independent proof checks

On 2 January 2027, **Nanoda and con-leche both accepted the same 28,205-declaration export** from [v1.9.0](https://github.com/ethduke/settled-conjectures/tree/v1.9.0/trotignon-1308.6139). The export covers the [11 theorems listed in the paper](review/kernels/paper.txt) and five statements from [Audit.lean](Audit.lean), including the counts at order 16 and the explicit growth bounds.

The clean build compiled all 65 modules. The exported proofs use only `propext`, `Classical.choice` and `Quot.sound`. The checks apply to the stated interpretation of Wang’s condition, under which some isomorphism to the complement may permute the four parts.

See the [verification report and replay instructions](review/kernels/README.md). To validate the saved logs and hashes without rebuilding Lean, run `python3 -IS review/kernels/validate.py` from this directory.

## Reproduce

For a full build of all 65 graph modules, including [Audit.lean](Audit.lean) and [SeedAudit.lean](SeedAudit.lean), run `lake env bash /path/to/check_all.sh` in the pinned Mathlib environment. The [review directory](review/README.md) contains the source hashes, build reports and separate computational checks. The commands below cover just the earlier finite classification.

Use Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the root of a Lake project with that dependency, set `src` to the directory containing the Lean files and run the following in Bash.

```bash
src="$PWD/trotignon-1308.6139"
out=$(mktemp -d)
lake env bash -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  for f in TrotignonSelfComplementary TrotignonMinimality Wang624 WangMinimum \
           Light Order16Tables Order16Cycles Order16Four0 Order16Four1 Order16Four2 \
           Order16Check TrotignonUnique WangDistinct \
           WangData WangShort WangFour0 WangFour1 WangFour2 \
           WangColumns WangPaths WangMask WangMasks WangTests \
           WangTrials0 WangTrials1 WangTrials2 WangTrials3 WangTrials4 \
           WangGroup0 WangGroup1 WangGroup2 WangGroup3 WangGroup4 \
           WangModel WangInvariant WangExclusions WangLower WangCover \
           WangUpper WangCount; do
    lean -j2 -DwarningAsError=true -Dexponentiation.threshold=1024 -R "$2" -o "$1/$f.olean" "$2/$f.lean"
  done
' bash "$out" "$src"
```

The modules from `Light` through `WangDistinct` check the uniqueness and nonuniqueness results. `Light.lean` contains the compact certificate language. `Order16Tables.lean` encodes the two answers for each pair orbit. `Order16Cycles.lean` and `Order16Four0.lean` through `Order16Four2.lean` contain the checked data. `Order16Check.lean` proves their soundness, and `TrotignonUnique.lean` handles the cycle reductions. `WangDistinct.lean` can be checked separately after the first four modules. The large files can take several minutes. Run the commands sequentially to limit memory use.

The 27 modules from `WangData` through `WangCount` check the exact count. To verify Wang's count alone, keep the first four modules, `Light`, `Order16Tables`, `Order16Check` and those 27 modules. The complete build can take tens of minutes. The graph catalog and proof certificates are embedded in the Lean sources. The optional Python check below reconstructs the upper-bound trees, tests the representatives against all complementing permutations and checks pairwise nonisomorphism separately. Run `export_graphs.py` to regenerate the CSV and graph6 files from the Lean matrices.

The axiom reports should list only `propext`, `Classical.choice` and `Quot.sound`. The certificates are embedded. The following optional Python 3.10+ checks regenerate the two sets of lower-bound trees and independently replay the order-16 witnesses.

```bash
python3 "$src/check_trees.py"
python3 "$src/check_wang.py"
python3 "$src/check_order16.py"
python3 "$src/check_count.py"
```

## Prior work checked on December 14–15, 2026

The [2005 publication](https://doi.org/10.1016/j.endm.2005.06.014) and [2013 arXiv posting](https://arxiv.org/abs/1308.6139) are versions of the same work. The restriction to orders divisible by four matters. The definitions of the two partitions require four nonempty parts on pages 5 and 7.

- [Cao, Chen and Wang](https://arxiv.org/pdf/2312.10413) prove a special case for split graphs. They also cite a 2023 manuscript titled *On Trotignon’s conjecture on self-complementary graphs* in reference 2. No public copy of that manuscript was located for review.
- [Wang’s 2024 doctoral thesis, page 121](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=136) lists the even-order version as Conjecture 6.23 and a stronger version as 6.24. The same graph rules out the latter because it has neither partition even without the extra symmetry. The [v1.4.0 notes](https://github.com/ethduke/settled-conjectures/blob/v1.4.0/trotignon-1308.6139/README.md) already observed this implication. The Wang proofs formalize that implication and establish minimality separately.
- [Release v1.1.0](https://github.com/ethduke/settled-conjectures/releases/tag/v1.1.0) already contained the Lean counterexample and [reported a computational minimality check](https://github.com/ethduke/settled-conjectures/blob/v1.1.0/DETAILS.md#self-complementary-graphs). `TrotignonMinimality.lean` formalizes that lower bound.

The search covered the [OpenAlex citation list](https://api.openalex.org/works?filter=cites:W2073931908), Crossref, DataCite, Zenodo, GitHub code search and web searches for the source title, arXiv identifier, author names, and combinations of self-complementary, C5-free, skew, symmetric, diamond, rectangle, counterexample and 16 vertices. The five OpenAlex results included this project, a record predating the conjecture, two papers on other problems and the split-graph paper. Search indexes can miss relevant work. The search found no earlier public counterexample to the original statement or proof of its minimum order. Priority is unconfirmed.

A separate search for Wang’s claim covered scholarly and web search, the [authors’ publications](https://web.comp.polyu.edu.hk/csycao/pub.htm), GitHub, OpenAlex citing records for the split-graph paper, Zenodo and DataCite. Queries combined the conjecture number, names, partition terminology and self-complementarity. No earlier independent public refutation or Lean proof was found. [Cao, Chen and Wang, p. 3](https://arxiv.org/pdf/2312.10413#page=3) cite examples where a partition exists without a self-complementary one. That observation alone does not establish the even-order and induced-five-cycle-free hypotheses of 6.24. Their cited 2023 manuscript remains unverified.

On December 15 we repeated the search with Tavily, web search and GitHub code search. Four Tavily queries covered Conjecture 6.24, the two partition names, the exact minimum, the title of the 2023 manuscript and Lean proofs. We found no earlier independent public proof of Wang’s minimum. The search cannot rule out unindexed or unpublished work.

Four additional Tavily searches and a web search on December 15 covered isomorphism classes, the enumeration of order-16 self-complementary graphs, both conjectures and the cited 2023 manuscript. We found no earlier public classification for Trotignon or demonstration of nonuniqueness at Wang’s minimum. General graph catalogs may include the same underlying graphs. The unavailable manuscript remains a gap, and no priority claim is made.

Four further Tavily queries and a web search covered Wang's exact count, partition-preserving antimorphisms, order-16 enumeration and the 2023 manuscript. Two follow-up Tavily queries included the number 443. We found no earlier public classification for Wang under these hypotheses. The cited manuscript remains unavailable for comparison.

Codex wrote the classification of the 443 classes, both lower-bound proofs, the order-16 proofs, the certificate generators and the Wang formalization. Codex also developed the two growth proofs. Three AI reviewers tested the results and independent human review of the formal statements remains open.
