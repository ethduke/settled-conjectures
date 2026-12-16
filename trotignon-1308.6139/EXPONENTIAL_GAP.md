# How much does the symmetry requirement change the count?

Let $T(n)$ and $W(n)$ count isomorphism classes of counterexamples to [Trotignon’s Conjecture 3.2](https://arxiv.org/pdf/1308.6139#page=10) and [Wang’s Conjecture 6.24](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=136). Work at positive multiples of four. Both conjectures concern self-complementary graphs without an induced five-cycle. Trotignon asks for a skew or symmetric partition. In Wang’s terminology the two patterns are a diamond or a rectangle, up to relabeling. Under the [interpretation used here](README.md#wangs-conjecture-624), Wang also requires that some isomorphism to the complement permute the four parts as an unordered family.

Every Trotignon counterexample is a Wang counterexample. Thus $D(n)=W(n)-T(n)$ counts the graphs that admit an ordinary partition but have **no** qualifying partition preserved by **any** isomorphism to the complement. Each graph counts once up to isomorphism, regardless of how many partitions or isomorphisms it admits. See [the definitions and inclusion](GapCount.lean) and [the translation of partition conventions](Wang624.lean).

## Theorem

For every multiple of four $n\ge 4096$,

$$
2^{\lceil n^2/128\rceil}\le D(n)\le 2^{n^2}.
$$

Consequently $\log_2 D(4k)=\Theta((4k)^2)$ as $k\to\infty$. The formal statements are [Growth.explicit_bounds](ExpGrowth.lean#L48) and [Growth.log_gap_theta](ExpGrowth.lean#L86). The threshold and constants are sufficient for the proof. Their optimal values remain undetermined.

The extra symmetry requirement alone excludes a family with a quadratic number of independent bits, even after accounting for isomorphisms. The theorem gives the order of growth of the logarithm. It leaves open the leading constant, the exact counts, and what fraction of Wang counterexamples satisfy Trotignon’s conclusion.

## Construction

Start with the 16-vertex graph $H_{16}$ in [WangDistinct.lean](WangDistinct.lean). It has a skew partition, no induced five-cycle and a complementing permutation
$r=(0\ 1\ 2\ 3)(4\ 5\ 6\ 7)(8\ 9\ 10\ 11)(12\ 13\ 14\ 15)$.
Its automorphisms are the identity and $r^2$.

Write $n=4k$ with $k\ge4$. Put $m=k-3$ and $a=\lfloor m/2\rfloor$. Form a split graph $S$ on $m$ vertices, with a clique of size $a$ and an independent set of size $m-a$. An arbitrary $a\times a$ Boolean matrix specifies the edges from the clique to the first $a$ independent vertices. If one independent vertex remains, give it no neighbors inside $S$.

Replace vertices $0,1,2,3$ by $S,\overline S,S,\overline S$, respectively. Keep the other twelve vertices as singletons. Between groups, copy each seed edge as a complete join and each nonedge as an empty join. This gives $4m+12=n$ vertices. Rotating the groups by $r$ while keeping internal indices fixed exchanges edges and nonedges. Copying the seed partition gives a skew partition. See [ExpFamily.lean](ExpFamily.lean).

## Why arbitrary matrix entries are safe

**The groups remain recognizable.** A module is a set of vertices seen uniformly by each outside vertex. Every replacement group is a module. [ExpFinite.lean](ExpFinite.lean) checks that any two seed vertices generate all 16 in at most two rounds of adding vertices that distinguish two already present. Therefore a module meeting two groups must meet all groups. If it omitted a vertex, that vertex would see both a neighbor and a nonneighbor in the module, since its seed vertex has both kinds of neighbors among the other groups. Thus a proper module meets at most one group. Applying this to automorphisms and their inverses recovers the group action. [ExpModules.lean](ExpModules.lean) proves this without restrictions on internal edges.

**No induced five-cycle appears.** The five-cycle also has no proper module of size at least two, by the same finite test. An induced five-cycle would either lie in one group or project onto five distinct seed vertices. The first case is impossible in a split graph and the second is impossible in the seed.

**The symmetry obstruction survives.** Compose a complementing permutation with the inverse of the known one. The resulting automorphism acts on the seed by the identity or $r^2$, so the complementing permutation acts by $r$ or $r^{-1}$. Taking its inverse if necessary gives the first action. If it permuted the four parts by some $\tau$, choose one vertex above each of $0,4,8,12$ and follow its first three images. The sixteen resulting colors depend only on $\tau$ and four initial colors.

For each partition type, [GapCheck.lean](GapCheck.lean) rejects all $24\cdot4^4$ possibilities. First check all required edges and nonedges between the representatives. Then each of the four colors must be possible somewhere, subject only to its relations with representatives outside its own group. No assignment passes both tests. This second step covers partitions that split groups, even when the sixteen representatives miss a part. [ExpTransfer.lean](ExpTransfer.lean) proves that the tests are necessary.

## From labeled matrices to isomorphism classes

Read the matrix back from group zero on a fixed labeled vertex set. This gives $2^{a^2}$ distinct labeled graphs. For each graph choose an isomorphism to a fixed representative of its class. The class and the underlying vertex permutation together determine the labeled graph, hence the matrix. There are at most $n!$ permutations. [Growth.factorial_bound](ExpCount.lean#L52) proves, for every $k\ge4$,

$$
2^{\lfloor(k-3)/2\rfloor^2}\le D(4k)\,(4k)!.
$$

In particular the lower exponent after division by $n!$ is $n^2/64-O(n\log n)$. This is a one-sided estimate. The Lean proof uses the simpler inequalities $9a\ge n$ and $n!\le n^n\le 2^{n\lfloor n/256\rfloor}$ for $n\ge4096$. They leave at least $\lceil n^2/128\rceil$ bits. For the upper bound, a representative’s Boolean adjacency relation takes at most $n^2$ bits.

## Scope of the literature check

Four Tavily queries and a follow-up web search located no public proof of this growth rate. [Cao, Chen and Wang, p. 3](https://arxiv.org/pdf/2312.10413#page=3) already discuss the distinction between ordinary and preserved partitions. They cite a [2023 manuscript, reference 2](https://arxiv.org/pdf/2312.10413#page=13) that was unavailable for inspection. Priority remains unresolved.

## Reproduction

Run `lake env bash /path/to/check_exponential.sh` from a Lean 4.33.1 project with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The script uses a fresh directory for compiled modules and treats warnings as errors. The last module prints the axiom dependencies. The optional `python3 check_exponential.py` independently replays the finite tests, checks matrix recovery through order 36 and evaluates several examples of the counting bound. Lean does not depend on Python.
