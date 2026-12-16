# Exact counterexample orders for two self-complementary graph conjectures

For each of [Trotignon’s Conjecture 3.2](https://arxiv.org/pdf/1308.6139#page=10) and [Wang’s Conjecture 6.24](https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf#page=136), the positive counterexample orders are exactly

$$
\{16,20,24,28,\ldots\}=\{n\in\mathbb N:16\le n,\ 4\mid n\}.
$$

At each order **one graph witnesses both failures**. In particular, this gives infinitely many pairwise nonisomorphic common counterexamples, since an isomorphism preserves the number of vertices. This is an existence result at each order. It leaves the number and structure of all examples at larger orders undetermined.

## The formal statements

All three are in [AllOrders.lean](AllOrders.lean).

| Theorem | Conclusion |
| --- | --- |
| `Orders.joint_all_orders` | A common witness for every multiple of four from 16 |
| `Trotignon.counterexample_order_iff` | The exact set of orders in Trotignon’s domain |
| `Wang.counterexample_order624_iff` | The exact set of orders in Wang’s positive even domain |

The forward construction works without any order-16 classification. For the converses we use the existing [Trotignon](TrotignonMinimality.lean) and [Wang](WangMinimum.lean) minimum proofs. In the even-order case, every nontrivial cycle of a complementing permutation has length divisible by four. At most one vertex is fixed. Even order excludes that fixed point, so four divides the order.

## How to build the graph

Write the order as $8m$ or $8m+4$, with $m\ge2$. Here is a description in cyclic coordinates. Lean uses the equivalent column ordering below and defines the edges directly by a finite table.

1. Take $4m$ vertices $L_i$ forming a cycle and $4m$ vertices $H_i$ forming the complement of a cycle. Indices start at zero.
2. On each side put consecutive vertices $2r,2r+1$ into a block. Join low block $r$ to high block $s$ exactly when $(r+s)\bmod 2m<m$.
3. For the second order add $a,b,c,d$ with edges $ab,ac,cd$. Their neighbors among the original vertices are as follows. Ranges include both endpoints.

| Vertex | Indices on the low side | Indices on the high side |
| --- | --- | --- |
| $a$ | $0$ through $2m-1$ | All except $0,4m-1$ |
| $b$ | $2m-1,2m$ | $2m$ through $4m-1$ |
| $c$ | $2m$ through $4m-1$ | All except $2m-1,2m$ |
| $d$ | $0,4m-1$ | $0$ through $2m-1$ |

The complementing permutation sends $L_i$ to $H_i$, sends $H_i$ to $L_{i+2m}$ modulo $4m$, and cycles the four extra vertices when present. [OrdersFlip.lean](OrdersFlip.lean) checks that its fourth power is the identity and that it reverses adjacency on distinct vertices.

## Why finite computation covers every order

For $0\le i<m$, column $i$ has eight roles. For $h,e\in\{0,1\}$, role $2h+e$ denotes $L_{2(hm+i)+e}$ and role $4+2h+e$ denotes $H_{2(hm+m-1-i)+e}$. The reversed high order makes adjacency depend on the roles, whether a column is first or last, and whether the two columns are equal, consecutive or farther apart.

The proof treats a proposed partition as a surjective four-label assignment. A proposed induced five-cycle gives five distinct required labels, with a skip option for every other vertex. Pairwise restrictions encode each forbidden pattern. Each state records labels seen and the remaining allowed labels for each of 44 types of future vertices. These types cover four extras and eight roles in five column categories. A state with more permission bits and more seen bits safely covers one with fewer bits of each kind.

[OrdersCheck.lean](OrdersCheck.lean) checks each successor, including both choices of continuing and ending the interior columns. The certificates contain 5,106 skew, 2,213 symmetric and 9,863 cycle state entries. [OrdersSound.lean](OrdersSound.lean) proves the bit operations preserve the relevant permissions. [OrdersScan.lean](OrdersScan.lean) connects positions to fields. [OrdersInduction.lean](OrdersInduction.lean) proves by induction that every proposed solution stays covered until the end. At both possible endpoints, every certified state lacks at least one required label. [OrdersObstructions.lean](OrdersObstructions.lean) applies this contradiction to all three patterns. Even an ordinary rectangle or diamond is impossible, so Wang’s additional symmetry condition cannot be met.

## Reproduction

Use Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the root of a Lake project with that dependency, run the following with the path adjusted to this directory.

```bash
lake env bash /path/to/check_orders.sh
```

The script uses a fresh build directory and compiles the 14 required modules. The final three axiom reports should list only `propext`, `Classical.choice` and `Quot.sound`. The kernel evaluates the finite certificates using `decide +kernel`. No external solver or Python program is trusted. For optional regeneration in a working copy, run `python3 generate_orders.py` in this directory with Python 3.10 or newer. This rewrites the three certificate sources.

## Prior work

Four Tavily searches and a web search on December 15, 2026 found no earlier public proof of this exact spectrum. [Cao, Chen and Wang, reference 2](https://arxiv.org/pdf/2312.10413#page=13) cite a 2023 manuscript on Trotignon’s conjecture which was unavailable for comparison. Priority remains unconfirmed.
