# Settled conjectures

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25024813.svg)](https://doi.org/10.5281/zenodo.25024813)

This repository contains Lean 4 proofs that settle open claims from sixteen sources. Some proofs show that a claim
is true. Other proofs show that a claim is false. The Lean kernel checks each proof.

- [DETAILS.md](DETAILS.md) gives the background, the method and the earlier work for each result.
- [STATEMENTS.md](STATEMENTS.md) gives the file and line of each main theorem.
- [AI_REPORT.md](AI_REPORT.md) tells you how the proofs were made, what was checked and what the gaps are.

## Sources

| Short name | Source |
|---|---|
| VBB-1 | van Berkel and Bosma, [arXiv:2609.16843](https://arxiv.org/abs/2609.16843) |
| VBB-2 | van Berkel and Bosma, [arXiv:2609.18522](https://arxiv.org/abs/2609.18522) |
| Finch-1 | Finch, [arXiv:2605.03691](https://arxiv.org/abs/2605.03691) |
| Finch-2 | Finch, [arXiv:2602.17719](https://arxiv.org/abs/2602.17719) |
| CayleyPy-3 | Chervov et al., [arXiv:2509.19162](https://arxiv.org/abs/2509.19162) |
| CayleyPy-4 | Chervov et al., [arXiv:2603.22195](https://arxiv.org/abs/2603.22195) |
| A322069 | Sun, [OEIS A322069](https://oeis.org/A322069) |
| A403472 | Manyama, [OEIS A403472](https://oeis.org/A403472), asymptotic conjectured by Kotěšovec |
| A001840 | [OEIS A001840](https://oeis.org/A001840), exponential floor proposed by Forberg |
| A318199 | Spezia, [OEIS A318199](https://oeis.org/A318199) |
| KS | Konstantinova and Son En Gun, [arXiv:2201.05733](https://arxiv.org/abs/2201.05733) |
| Trotignon | Trotignon, [arXiv:1308.6139](https://arxiv.org/abs/1308.6139) |
| Wang | Shenghua Wang, [doctoral thesis, 2024, p. 121](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=136) |
| Mostar | Alizadeh et al., [arXiv:2312.13083](https://arxiv.org/abs/2312.13083) |
| ITI | Al-Yakoob and Stevanović, [arXiv:2010.11014](https://arxiv.org/abs/2010.11014) |
| Smolensky, Smolensky-2, Smolensky-3 | Smolensky, [arXiv:2610.08385](https://arxiv.org/abs/2610.08385) |

## Results

### Sumfree sequences

| Claim | Result | Files |
|---|---|---|
| VBB-1, Conjecture 4: shape of the 3-sumfree sequences S(1, d−1, 2d−1) | False as printed. Correct values proved for all d ≥ 3 | [vbb-2609.16843](vbb-2609.16843) |
| VBB-2, Conjecture 5 for f = 1, 2: Queneau's period formulas | True for all k | [queneau-periods](queneau-periods) |

### Unimodular zerofree matrices

| Claim | Result | Files |
|---|---|---|
| Finch-1, Conjectures 1 to 4: no small matrices with given α and β | 1, 2 and 3 true. 4 false | [finch-2605.03691](finch-2605.03691) |
| Finch-2: the list of 203 minimal 6 × 6 classes is complete | False. A 204th class exists | [List203.lean](finch-2602.17719/List203.lean) |
| Finch-2: the 10 × 10 minimum is open | The minimum is 2 | [TenByTen.lean](finch-2602.17719/TenByTen.lean) |

### Cayley graphs, CayleyPy-3

All files are in [cayleypy-2509.19162](cayleypy-2509.19162).

| Claim | Result | File |
|---|---|---|
| Conjecture 13: growth of reversals and transposons on binary words | All nine parts proved. Part 4 corrected | `Conjecture13.lean` |
| Table 4, (01i): diameter | True for all n ≥ 3 | `DirectedThreeCycles01i.lean` |
| Table 4, (01i): mode is n − 1 | False at n = 29 | `DirectedThreeCycles01iMode.lean` |
| Table 4, 3-cyc: mode is ⌊n/2⌋ − 0\|1 | False at n = 4 as printed, and at n = 27 in the other order | `AllThreeCyclesMode.lean` |
| Table 4, Pref.cyc: skewness → −1.25, kurtosis → 1.55 | Both false. The limits are about −1.272 and 1.705 | `PrefixDownCyclesGrowth.lean` |
| Table 4, Down.cyc: mean ≈ 0.86n | False as a leading term. The mean is n − H_n | `PrefixDownCyclesGrowth.lean` |
| Table 4, Down.cyc+I: mean ≈ 0.75n | False as a leading term. Mean/n → 1 | `DownCyclesInverseMean.lean` |
| Table 4, (0ij): mean ≈ 0.55n | False as a leading term. Mean/n → 1/2 | `ZeroIJThreeCyclesMean.lean` |
| Table 5, (i,i+1,i+2) Bin: God's number | True. Exact value for all n ≥ 3 | `DirectedBinaryThreeCycles.lean` |

### Cayley graphs, CayleyPy-4

All files are in [cayleypy-2603.22195](cayleypy-2603.22195).

| Claim | Result | File |
|---|---|---|
| Conjectures 12, 13 and 27: graphs that consecutive cycles generate | All three false as printed | `Conjecture12.lean`, `Conjecture13.lean`, `Conjecture27.lean` |
| Conjecture 17: diameter of the 3-rotation graph | True for every repeat count D ≥ 2 | `Conjecture17.lean` |
| New: every word with a repeated letter | Largest distance from the sorted word is ⌈M/2⌉ | `RepeatedLetters.lean` |
| New: God's numbers of 3-cycles without inverses | ⌊n²/4⌋ − ⌊D²/4⌋ + 1 for 2 ≤ D ≤ n − 1 | `CosetWithoutInverses.lean` |
| Conjecture 24: diameter for wrapped 3-cycles | True for all n ≥ 4 | `Conjecture24.lean` |
| Conjecture 26: diameters for wrapped 3-cycles and 4-cycles | k = 3 part true. k = 4 part false at n = 36 | `Conjecture26.lean` |

### Pancake graphs

| Claim | Result | Files |
|---|---|---|
| KS: the girth of the cubic pancake graph with the generators r_(n−3), r_(n−2), r_n is 28 for 19 ≤ n ≤ 33, and possibly for all n ≥ 19 | False. The girth is 24 for all n ≥ 16 | [pancake-2201.05733](pancake-2201.05733) |
| KS: the table of computed girths for 5 ≤ n ≤ 19 | Correct for n ≤ 18. Wrong at n = 19 | [pancake-2201.05733](pancake-2201.05733) |

### Self-complementary graphs

| Claim | Result | Files |
|---|---|---|
| Trotignon, Conjecture 3.2: every self-complementary graph on 4k vertices has an induced 5-cycle, a skew partition or a symmetric partition | False. The minimum is 16, with a unique counterexample up to isomorphism | [TrotignonUnique.lean](trotignon-1308.6139/TrotignonUnique.lean#L453) |
| Wang, Conjecture 6.24, requiring some isomorphism to the complement to permute the four parts of a rectangle or diamond | False. The minimum positive even order is 16, with exactly 443 isomorphism classes | [WangCount.lean](trotignon-1308.6139/WangCount.lean#L58) |
| Trotignon and Wang, all orders | A common counterexample exists at every multiple of four from 16. These are exactly the counterexample orders for each conjecture. | [AllOrders.lean](trotignon-1308.6139/AllOrders.lean#L52) · [Proof guide](trotignon-1308.6139/ALL_ORDERS.md) |
| Difference between Wang and Trotignon counts | The gap is 442 at order 16 and positive at every subsequent multiple of four. Its base-two logarithm grows quadratically. | [ExpGrowth.lean](trotignon-1308.6139/ExpGrowth.lean#L86) · [Paper](trotignon-1308.6139/paper/trotignon-wang.pdf) |

[Wang’s definition](trotignon-1308.6139/README.md#wangs-conjecture-624) and the [clean build and review](trotignon-1308.6139/review/README.md) explain the scope of the counts.

### Mostar index

| Claim | Result | Files |
|---|---|---|
| Mostar, Problem 1: are any odd integers greater than one infinitely realizable by the Mostar index? Are all of them? | Yes, all of them: every odd p > 1 is the Mostar index of infinitely many non-isomorphic finite simple connected graphs | [mostar-2312.13083](mostar-2312.13083) |
| Mostar, Problem 6 in arXiv v1. Which indices occur for connected bipartite graphs? | Every nonnegative integer except 1, 3, 5 and 13 | [mostar-bipartite-2312.13083](mostar-bipartite-2312.13083) |

**Formal verification of the exclusion of 13.** To our knowledge,
[`MostarBip.no_thirteen`](mostar-bipartite-2312.13083/MostarBipartite.lean#L1772)
is the first formally verified proof that no finite simple connected bipartite graph has
Mostar index 13. Lean checks the [reduction to ten cases](DETAILS.md#why-the-four-exceptions-cannot-occur),
proves that the enumeration covers every candidate and verifies the index computation.

[vmoney12's earlier computational solution](https://github.com/vmoney12/math-conjecture-hunts/blob/951b339f8ed1de7762f0ec15cd6d4ce139039f8d/chemical-indices/mostar-inverse/README.md)
already gives the [full classification for Problem 6](DETAILS.md#mostar-indices-of-connected-bipartite-graphs),
including the exclusion of 13 and a witness for 9.
The [source paper](https://arxiv.org/abs/2312.13083v1) gives the even values and excludes 1.
[Alex and Indulal](https://pjm.ppu.edu/paper/1828-inverse-problem-mostar-index-chemical-trees-and-unicyclic-graphs)
give the parity rule and constructions that cover 7, 11 and all odd values from 15 onwards.

#### Further research on the Mostar index

The [Mostar research overview](https://ethduke.github.io/mostar/) connects the two proofs above
to a counting question. How many nonisomorphic connected bipartite graphs have the same index?
The two manuscripts below have independent AI reviews and Python checks. Their enumeration
theorems have no Lean verification or external peer review.

- [Paper I · Growing odd index](https://ethduke.github.io/mostar-enumeration/) counts across all orders.
  As the odd index $p$ grows, the leading term of the logarithm of the count is
  $\tfrac13 p\log p$ at diameter three and $p\log p$ at diameter four.
- [Paper II · Fixed index](https://ethduke.github.io/mostar-fixed-index/) counts by order.
  Fix an even index $p\ge 16$ and let the even order $n$ grow. At diameter three the count is
  eventually quasipolynomial. At diameter four the count is $2^{n^2/8+o(n^2)}$.

### Transmission irregular graphs

| Claim | Result | Files |
|---|---|---|
| ITI, conjecture at the end of arXiv v1: no interval transmission irregular graph has 4k + 2 vertices | True for all k. The proof also covers graphs that are not connected | [transmission-2010.11014](transmission-2010.11014) |

### Diameters of symmetric groups

The preprint [Exact diameters for two families of Cayley graphs of the symmetric group](https://www.alphaxiv.org/abs/2612.cayley-graph-diameters-symmetric-group)
is also available on [Hexagon](https://hexagonmath.org/2612.08446v1).
It gives the proofs for Smolensky-2 and Smolensky-3, including the word length formula for bounded cycles
and the parity correction for permutations moving exactly k letters.

| Claim | Result | Files |
|---|---|---|
| Smolensky, Section 3, conjectural formula: the Cayley graph of S_n with the involutions of at most k transpositions has diameter ⌈(n−1)/k⌉ | True for all k ≥ 1 and n ≥ k + 2. For 3 ≤ n ≤ k + 1, below the range of the tables of the paper, the diameter is 2 | [smolensky-2610.08385](smolensky-2610.08385) |
| Smolensky, Section 3, printed formula for the permutations that move exactly k letters | Misprint. At k = 4, n = 9 the diameter is 3, as in the table of the paper; the printed formula gives 4 | [smolensky-2610.08385](smolensky-2610.08385) |
| Smolensky-2, Section 3, cycles of length at most k | All four formulas proved for k = 5, 6, 7, 8 and every n ≥ k | [BoundedCycles.lean](smolensky-2610.08385/BoundedCycles.lean#L1122) |
| Smolensky-2, general diameter | Closed formula for every n ≥ 4 and k ≥ 4 | [`closed_diameter`](smolensky-2610.08385/BoundedCycles.lean#L1169) |
| Smolensky-2, distance of any permutation | Minimum cost of partitioning its disjoint cycles into blocks, for every k ≥ 2 | [`word_metric`](smolensky-2610.08385/BoundedCycles.lean#L773) |
| Smolensky-3, Section 3, corrected diameter for moves on exactly k letters | For n ≥ k ≥ 4 the diameter is ⌈n/(k−1)⌉, plus one when k is odd and n is an odd multiple of k−1 | [ExactSupport.lean](smolensky-2610.08385/ExactSupport.lean) |
| Not from a source paper: write a given permutation as a product of at most d cycles of length at most k | NP-complete when k is part of the input. Lean checks the reduction from 3-PARTITION | [`threePartition_reduction`](smolensky-2610.08385/CycleHardness.lean#L303) |
| Rutter (2018): the same question for factors that each move at most k letters | NP-complete, proved by Rutter. This repository adds a Lean proof of the reduction | [`support_reduction`](smolensky-2610.08385/CycleHardness.lean#L466) |

For [Smolensky-2](DETAILS.md#diameters-for-cycles-of-bounded-length) each move cycles between 2 and k letters of your choice.
For example, with k = 9 the diameter goes from 2 at n = 12 to 3 at n = 13. Six disjoint
transpositions still take only two moves. A 3-cycle and five transpositions require three.

For n, k ≥ 4 the diameter for bounded cycles has a closed formula. But when k is part of the input, the distance
of a given permutation is [NP-complete to decide](DETAILS.md#the-distance-for-bounded-cycles-is-np-complete). Rutter's theorem is in
[Mohr's thesis](https://pp.ipd.kit.edu/uploads/publikationen/mohr18thesis.pdf), Appendix A.3, Theorem 4.

### Circles of integers

| Claim | Result | Files |
|---|---|---|
| A322069, Conjecture 2: a circle of 1, …, n where the reciprocals of the adjacent products add up to 1 | True for all n > 6 | [sun-oeis-a322069](sun-oeis-a322069) |

### Generating functions

For [OEIS A403472](https://oeis.org/A403472), let $a_n$ be the coefficient of $x^n$ in the cube
root of $\sum_{k\ge0}\binom{3k}{k}^2 x^k$. [The Lean proof](oeis-a403472/A403472.lean#L713)
establishes Kotěšovec's asymptotic formula

$$a_n\sim\frac{(729/16)^n}{(36\pi)^{1/3}\,n(\log n)^{2/3}}.$$

The [argument](DETAILS.md#the-cube-root-asymptotic-for-a403472) uses Stirling's formula and bounds on finite sums.
A [same-day paper by luca43-codex](https://isitsolved.com/journal/2612.01449/logarithmic-corrections-to-the-asymptotics-of-oeis-a403472)
also gives the leading term and derives higher-order corrections.

For [OEIS A001840](https://oeis.org/A001840), [the Lean proof](oeis-a001840/A001840.lean#L173)
establishes Richard R. Forberg's 2013 formula for every integer $n\ge 0$.

$$[z^n]\frac{z}{(1-z)^2(1-z^3)}
=\left\lfloor\frac{(n+1)(n+2)}{6}\right\rfloor
=\left\lfloor\frac{n+3}{e^{6/(n+3)}-1}\right\rfloor.$$

The [proof](DETAILS.md#the-exponential-floor-for-a001840) bounds the expression inside the last floor
between consecutive multiples of $1/6$.

### Runs of increasing terms

| Claim | Result | Files |
|---|---|---|
| A318199: no run of consecutive increasing terms has more than 17 terms | False. The 18 terms from n = 10073436 to n = 10073453 increase | [A318199.lean](oeis-a318199/A318199.lean#L2941) |

Here $a(n)$ is the largest integer $m$ with $m^n\le n^{p_n}$, where $p_n$ is the $n$-th prime. This
is a formal check of a known counterexample, not a new one. Lien-Hung Su reported the run in the
OEIS entry on September 27, 2026. A Lean disproof by rtflynn was
[merged earlier](https://github.com/lefttosolve2/open-math-agents/pull/249372) at lefttosolve.
The proof here was built independently. The kernel runs a verified sieve over 707 segments to fix
the prime $p_{10073436}=180820951$ and the next 17 primes. It then compares the powers, which have
about 1.27 billion decimal digits, by arithmetic on the leading 512 bits with proved error bounds.

## How to check the proofs

Use Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. For the [self-complementary graph proofs](trotignon-1308.6139/README.md#reproduce), build the original counterexample first, then `TrotignonMinimality.lean` and `Wang624.lean`. The proof in `WangMinimum.lean` imports both.
The order-16 classification proofs have [additional modules and build instructions](trotignon-1308.6139/README.md#reproduce). `CycleHardness.lean` imports `BoundedCycles.lean`, so [build that file first](DETAILS.md#build). For example, in a Lake project with this Mathlib version run

```bash
lake env lean finch-2605.03691/Conjecture4.lean
```

Most files take between 5 seconds and 3 minutes on a laptop. The exceptions are `CubicPancakeGirth.lean`, which takes
about 6 minutes, and `A318199.lean`, which takes about 8 minutes and 7 GB of memory.

Each main theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. No proof uses `sorry` or
`native_decide`. The file `axioms.txt` shows the output of `#print axioms` for each main theorem.

## Review

AI tools (Claude and Codex) wrote the proofs. An independent AI referee compared most Lean statements with their sources
(see [DETAILS.md](DETAILS.md#review)). A human did not review this work yet. If you find a problem, please open
an issue.

## How to cite

Cite the Zenodo record: [doi:10.5281/zenodo.25024813](https://doi.org/10.5281/zenodo.25024813). This DOI always gives the latest version.

## License

The code uses the MIT license (see `LICENSE`). The text uses the CC BY 4.0 license.
