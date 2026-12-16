# Independent AI review of all-orders and growth results

I found no counterexample to the stated all-orders, cubic or exponential results under the project's partition convention. This pass reviewed the mathematical logic and attacked its vulnerable steps computationally. The separate clean build, human review of the conjectures and novelty search are outside this pass.

## All-orders argument

[AllOrders.lean](../../AllOrders.lean#L52) constructs a common witness, with the two converse implications separately constrained by the conjectures' domains. [OrdersInduction.lean](../../OrdersInduction.lean#L40) carries each actual witness through states with *at least* the required labels seen and permissions remaining. Spurious permissions cannot exclude a real witness. Both stopping positions are forbidden for surjective assignments.

- [review.py](review.py) compares the published cyclic coordinates against the packed Lean edge table and verifies the complementing map. The 1,204,116 unordered pair checks cover m from 2 through 39, plus 59 and 113.
- [replay.py](replay.py) extracts just the state sets from the three certificates. It derives successors using the cyclic graph and direct pair restrictions. It ignores all generator-supplied hints and all stored transition masks. The [replay log](replay.log) covers 5,106 skew, 2,213 symmetric and 9,863 cycle entries, totaling 72,211 legal state and label transitions across the tested geometries. The observed geometries stabilize by m = 6. The proof of coverage for unbounded m rests on the Lean induction.

## Cubic and exponential bounds

[GapBuild.lean](../../GapBuild.lean#L106) uses the two seed automorphisms to recover *ordered* sizes, since both preserve each orbit. Positive ordered sizes give the claimed binomial coefficient. [GapCount.lean](../../GapCount.lean#L17) counts ordinary isomorphism classes. An ordinary skew partition excludes every new class from the image of the Trotignon classes.

The exponential construction permits arbitrary edges in a group for automorphism descent, with the split condition used to exclude induced five-cycles. [ExpModules.lean](../../ExpModules.lean#L27) applies primeness and an omitted outside vertex. [ExpTransfer.lean](../../ExpTransfer.lean#L108) tests missing labels separately. The argument allows groups that meet multiple color classes.

I checked the latter obstruction by a different method in [review.py](review.py). For each group i take the nonempty **set** of labels appearing anywhere in it. When an antimorphism maps group i onto the next, the next set is exactly the image under a label permutation. Four shifts preserve the set, even when they move its individual elements. Each cross-group pair of sets must obey the required relations on its full Cartesian product. I tested every such assignment for all 24 permutations and both partition types, ignoring internal edges. For H16 and each candidate 2 and 5, no compatible assignment has union all four labels. Exhaustive subset tests found no proper nontrivial module, and permutation backtracking found just the two inverse complementing actions. A four-vertex path passed as a positive control. See [review.log](review.log).

[ExpCount.lean](../../ExpCount.lean#L52) retains a permutation along with a graph class. This is essential. At n = 28 the matrices with a single one at (0,0) and (1,0) give distinct labeled graphs but isomorphic unlabeled graphs. Swap the first two local vertices in all four enlarged groups. This example was verified in [adversarial.py](adversarial.py). The factorial loss safely handles it. For n at least 4096 and divisible by four, the available lower exponent has coefficient at least 1/81 − 1/256, which exceeds 1/128 with ample room for upward rounding. The theta statement is about the logarithm, gives no leading constant and implies no limit on T/W by itself.

## Berge and wording

H16 contains the induced seven-cycle (1,0,2,4,9,12,14). Each substitution contains the seed on a transversal. The existing exponential family therefore contains no Berge member. [Independent chordless-cycle checks](adversarial.log) confirm indices 2 and 5 are Berge and exhibit ordinary skew partitions. The planned new proof must use a different seed, update the finite checks and prove closure under substitution for every odd hole and antihole. The existing [SeedAudit.lean](../../SeedAudit.lean) concerns two-round closure only. In the ordinary mathematical argument, an induced cycle of length at least five has no nontrivial proper module, so an odd hole would be contained in a single group or project to an odd hole of the seed. Complementing the entire graph then handles antiholes. This extension is not part of the current formal result.

[STRICT_GAP.md, line 27](../../STRICT_GAP.md#L27) should point to the exponential theorem when bundled with it. The statement that growth could be higher is outdated.

Run each Python script with assertions enabled. The first two use the standard library. The last uses NetworkX 3.5.
