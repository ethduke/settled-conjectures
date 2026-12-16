# The gap between the two counts tends to infinity

For positive multiples of four, let $T(n)$ and $W(n)$ count **isomorphism classes** of counterexamples to [Trotignon 3.2](https://arxiv.org/pdf/1308.6139#page=10) and [Wang 6.24](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=136), respectively. They share the hypotheses of self-complementarity and absence of an induced five-cycle. Trotignon requires a skew or symmetric partition. Wang requires a rectangle or diamond partition whose four parts are permuted by some isomorphism to the complement. The ordinary partition types agree after relabeling the parts, as proved in [Wang624.lean](Wang624.lean).

Consequently every graph counted by $T(n)$ is counted by $W(n)$. The difference counts graphs having an ordinary partition of a required type but lacking **any** such partition preserved by **any** complementing permutation.

## Theorem

For every $k\ge 4$,

$$
 W(4k)-T(4k)\ \ge\ \binom{k-1}{3}
 =\frac{(k-1)(k-2)(k-3)}6.
$$

Thus the difference is strictly positive and tends to infinity. For instance, from order 64 onward, every multiple of four has at least 455 such extra classes, exceeding the exact difference of 442 at order 16 from the [earlier classification](https://github.com/ethduke/settled-conjectures/tree/v1.7.0/trotignon-1308.6139#exactly-443-classes-for-wang). This says nothing about monotonicity between consecutive admissible orders.

| Order | Guaranteed extra classes from this construction |
| ---: | ---: |
| 16 | 1 |
| 20 | 4 |
| 24 | 10 |
| 32 | 35 |
| 64 | 455 |
| 100 | 2,024 |

The first row counts the seed only. The cubic expression is a lower bound. The [exponential growth theorem](EXPONENTIAL_GAP.md) determines the order of growth of the logarithm.

## Construction and proof

**1. The seed and its four cycles.** Use $H_{16}$ of [WangDistinct.lean](WangDistinct.lean). With the least significant bit corresponding to vertex 0, its adjacency rows are

```
34246 58721  9529 46484  9836 45846 35219 60489
26223 12592 39327 50368 26152  5054 39298 19691
```

Let $r=(0\ 1\ 2\ 3)(4\ 5\ 6\ 7)(8\ 9\ 10\ 11)(12\ 13\ 14\ 15)$. The earlier Lean proofs establish that $r$ exchanges edges and nonedges, that the automorphisms are exactly the identity and $r^2$, and that $H_{16}$ has a skew partition and no induced five-cycle.

**2. Replace vertices by groups.** Choose positive integers $t_0,t_1,t_2,t_3$ summing to $k$. Replace vertex $i$ by a group of $t_{\lfloor i/4\rfloor}$ vertices. Make the group a clique for even $i$ and independent for odd $i$. Between different groups put every possible edge if their original vertices were adjacent and no edges otherwise. The resulting graph has $4k$ vertices. The map $(i,j)\mapsto(r(i),j)$ flips every pair, including pairs in the same group. Pulling back the four parts of the seed's skew partition gives an ordinary skew partition.

Two vertices are twins if every third vertex has the same adjacency to both. Vertices in one group are twins. An induced five-cycle has no twins, so a five-cycle would have to use five different groups and project to an induced five-cycle in the seed. This is impossible.

**3. Recover the groups intrinsically.** Every two distinct seed vertices have a third vertex distinguishing them, a finite check in [GapBase.lean](GapBase.lean). Since the groups are nonempty, the twin classes are exactly the constructed groups. Any isomorphism between two expansions induces an automorphism of the seed. Both seed automorphisms preserve each of the four cycles as a set. Hence the ordered sizes are recoverable, and distinct ordered quadruples produce nonisomorphic graphs.

Every complementing permutation similarly acts on the groups by $r$ or $r^{-1}$. Indeed, compose it with the inverse of the explicit complementing map to get an automorphism, then descend to the seed. If a complementing permutation permutes the parts, its inverse does too. We may therefore assume its action on groups is $r$.

**4. Exclude a preserved partition, even one that splits groups.** Color the vertices by the four parts and write $p$ for the coloring. Preservation means that $p(fx)=\tau(p(x))$ for a permutation $\tau$ of the four labels. Pick one vertex above each of $0,4,8,12$. Apply $f$ successively one, two and three times to each of them. This gives one representative above each seed vertex. Their colors are determined by $\tau$ and the four starting colors. We do not require that the fourth iterate return to the same vertex.

For each type of partition check all $24\cdot4^4=6144$ possibilities. For a diamond, in zero-based Wang labels, require edges between 0 and 1 and nonedges between 2 and 3. For a rectangle, require edges between 0 and 1 and between 2 and 3, and nonedges between 0 and 2 and between 1 and 3. Two necessary tests suffice.

1. All representative pairs satisfy the prescribed conditions.
2. For every color $c$ there exists a group $i$ in which a vertex of color $c$ could coexist with the other fifteen representatives. Ignore **all** constraints inside group $i$.

The second test is necessary because every part is nonempty. The representative chosen in a group need not have the same color as the vertex witnessing that fact. In particular this argument never assumes that the projected coloring is surjective or constant on groups.

| Type | Assignments | Pass test 1 | Pass both |
| --- | ---: | ---: | ---: |
| Diamond | 6,144 | 264 | 0 |
| Rectangle | 6,144 | 144 | 0 |

[GapCheck.lean](GapCheck.lean) kernel-checks rejection of all candidates. [GapRigidity.lean](GapRigidity.lean) proves why any preserved partition would pass. The intermediate counts in the table come from the independent [Python replay](check_gap.py).

**5. Count without overcounting.** The ordered quadruples correspond to three cuts in the $k-1$ spaces between $k$ objects. Each of these quadruples yields a distinct Wang class with an ordinary skew partition. No class from Trotignon's set can be among them, since a skew partition transfers across any graph isomorphism. [GapCount.lean](GapCount.lean) proves an injection from the disjoint union of Trotignon classes and the cut choices into Wang classes. Its cardinality gives the bound.

## Lean declarations and verification

- [Definitions of the two quotients](GapCount.lean#L15) use graph isomorphism, with no extra structure retained.
- [Gap.cubic_bound](GapCount.lean#L102) proves the additive inequality $T(4k)+\binom{k-1}{3}\le W(4k)$.
- [Gap.strict_of_dvd](GapCount.lean#L113) proves the strict inequality.
- [Gap.tends_to_infinity](GapCount.lean#L128) proves that for every bound, the gap exceeds it for every sufficiently large $k$.
- [GapAudit.lean](GapAudit.lean) expands the predicates, checks quotient finiteness and instantiates the result.

Use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From the root of a Lake project with that dependency run

```bash
lake env bash /path/to/check_gap.sh
python3 /path/to/check_gap.py
```

The shell script builds the full dependency chain in a fresh directory. The Python script is optional. The proof does not depend on either the earlier 443-class enumeration or the separate construction of common counterexamples. The finite module also ran on RunPod using Lean 4.33.1. The entire proof uses only the standard Lean axioms reported in the build log.

## Scope and priority

Four Tavily searches on December 16, 2026 and a follow-up web search located no public proof of this all-orders inequality or the growth bound. [Cao, Chen and Wang, p. 3](https://arxiv.org/pdf/2312.10413#page=3) already report examples separating ordinary and preserved partitions in general. Their [reference 2](https://arxiv.org/pdf/2312.10413#page=13) cites a 2023 manuscript unavailable for comparison. No priority claim is made. Codex developed the construction and formal proof in response to the project maintainer's question. Independent human review of the translation of the conjectures remains pending.
