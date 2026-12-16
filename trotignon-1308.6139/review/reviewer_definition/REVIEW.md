# Independent AI review of Wang’s partition definition

**Verdict.** I found no discrepancy between the Lean predicates and the best-supported interpretation of [Wang’s Conjecture 6.24, p. 121](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=136). The source leaves the quantifiers implicit. I recommend stating the convention explicitly with any count or asymptotic claim.

> Following Wang’s Figure 1.10 and the proof of Lemma 5.6, we call a partition self-complementary if some isomorphism from the graph to its complement permutes its four parts as an unordered family. All counts for Wang’s conjecture use this convention.

For a surjective coloring $p$ with four colors, this means $p(σv)=τ(p(v))$ for all $v$, for some antimorphism $σ$ and permutation $τ$ of the colors. This is precisely `Wang.PreservesParts`. The other definitions agree with Wang’s [induced-subgraph convention](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=38) and [four nonempty parts and cross relations](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=109).

## Why the distinction matters

- **Merely requiring another partition of the same type on the same blocks is automatic.** Swapping the roles of the pairs exchanges complete and empty relations. This literal reading of the [accepted manuscript, p. 5](https://ira.lib.polyu.edu.hk/bitstream/10397/107545/1/Cao_Self-complementary_Pseudo_Split.pdf#page=5) would imply $W=T$ and would contradict [Figure 4](https://arxiv.org/pdf/2312.10413#page=3).
- **The action may permute parts.** I matched the vertex positions in [Wang’s Figure 1.10](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=34) with the [drawing source for Figure 4](https://arxiv.org/src/2312.10413). Among all $8!$ permutations exactly four are antimorphisms. All four swap the blocks {1,4} and {2,3}, and swap {5,8} and {6,7}. None preserve panel (b), where the singleton {5} has no possible image block. This rules out fixing blocks individually or requiring a four-cycle.
- **One partition fixed by every antimorphism would contradict [Wang’s Lemma 5.6](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=110).** Take a clique $C_i$ and independent set $I_i$ with indices modulo six, joining $C_i$ to $I_j$ when $j-i$ belongs to {0,1,4}. The map $C_i↦I_i$, $I_i↦C_{i+3}$ preserves the diamond given by parity in each half. Composing it with simultaneous shift by one or simultaneous swap of 2 and 5 yields two more antimorphisms. Together these act transitively, forcing four equal blocks. None of the 15,400 partitions into triples is invariant under all three.
- **Requiring each prescribed antimorphism to work, even with its own partition, also changes the minimum.** A separate 12-vertex example in the test has no induced five-cycle. The cyclic shift by one complements it. Its only invariant four-part system is residues modulo four, which satisfy neither pattern. The cube of the shift preserves a diamond. The proof can use this cube under the existential interpretation.

The original 16-vertex witness lacks ordinary partitions. Its refutation and the upper bound of 16 on minimum order survive any additional preservation condition. The matching lower bound, 443 classes and growth theorem should be attributed to the stated interpretation. The examples cannot establish authorial intent with certainty. This is an AI review, separate from independent human review.

## Reproduction

Run `python3 -B check_definition.py` with Python 3.10 or later. The [test](check_definition.py) uses only the standard library and requires no project graph data. See [recorded output](check.log). These finite examples are computational checks.
