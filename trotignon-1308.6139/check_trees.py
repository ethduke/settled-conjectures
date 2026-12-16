"""Reproduce and compare the seven decision trees in TrotignonMinimality.lean.

Run with Python 3.10 or newer. This script only reads the Lean file. The kernel
checks the trees independently, including every leaf and all branch coverage.
"""

import re
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path


def partition(V, n, rows, inv):
    # Flood-fill from the lowest vertex inside x.
    def comp(x, r):
        c = q = x & -x
        while q:
            b = q & -q
            t = r[b.bit_length() - 1] & x & ~c
            c |= t
            q = q ^ b | t
        return c

    U = (1 << n) - 1

    def pack(kind, gs):
        return kind + 4 * (
            sum(t << (2 * i) for i in V for t, g in enumerate(gs) if g >> i & 1)
            + (
                sum(((g & -g).bit_length() - 1) << (4 * t) for t, g in enumerate(gs))
                << 32
            )
        )

    # X = A union B. Split X in the graph and its complement in the inverse graph.
    for x in range(1, U):
        y = U ^ x
        if x.bit_count() < 2 or y.bit_count() < 2:
            continue
        a = comp(x, rows)
        if a != x:
            c = comp(y, inv)
            if c != y:
                return pack(1, [a, x ^ a, c, y ^ c])
    # X = A union C. Put vertex 0 in A by symmetry. Rows into Y must
    # consist of two nonempty complementary sets, both realized.
    for x in range(1, U, 2):
        y = U ^ x
        b = rows[0] & y
        if not b or b == y:
            continue
        d = b ^ y
        a = 0
        for i in V:
            if x >> i & 1:
                v = rows[i] & y
                if v == b:
                    a |= 1 << i
                elif v != d:
                    break
        else:
            if a != x:
                return pack(2, [a, b, x ^ a, d])
    raise ValueError(rows)


def make(shape, other=False):
    n = sum(shape)
    V = range(n)
    name = "s" + "_".join(map(str, shape))
    perm = []
    blocks = []
    for k in shape:
        a = len(perm)
        perm += list(range(a + 1, a + k)) + [a]
        blocks.append(list(range(a, a + k)))
    # Keep one Boolean per orbit of unordered pairs. Each step flips it.
    orbs = []
    lits = {}

    def add(i, j):
        a, b = i, j
        k = 0
        if (i, j) in lits:
            return
        while (a, b) not in lits:
            lits[a, b] = lits[b, a] = (len(orbs), k % 2)
            a, b = perm[a], perm[b]
            k += 1
        assert k % 2 == 0
        orbs.append((i, j, k))

    for block in blocks:
        for i, j in combinations(block, 2):
            add(i, j)
    for x, y in combinations(blocks, 2):
        for i in x:
            for j in y:
                add(i, j)
    normalized = shape == (4, 4, 4)
    start = 6 if normalized else 0
    # In the three-block case the first six bits are fixed by the Lean
    # normalization lemma. Only the last opposite pair is free.
    # Tabulate induced pentagons by the last bit their witness needs.
    pents = [{} for _ in range(len(orbs) + 1)]
    for group in combinations(V, 5):
        for rest in permutations(group[1:]):
            if rest[0] > rest[-1]:
                continue
            c = (group[0],) + rest
            wanted = {}
            for a, b in combinations(range(5), 2):
                v, flip = lits[c[a], c[b]]
                bit = flip ^ (b - a in (1, 4))
                if (v < start and bit != (not (other and v == 5))) or (
                    v in wanted and bit != wanted[v]
                ):
                    break
                wanted[v] = bit
            else:
                pents[max(wanted) + 1][tuple(sorted(wanted.items()))] = 4 * sum(
                    u << (4 * i) for i, u in enumerate(c)
                )
    triggers = [{} for _ in pents]
    for k, entries in enumerate(pents):
        for desired, code in entries.items():
            free = ((1 << k) - 1) ^ sum(1 << v for v, _ in desired)
            fixed = sum(bit << v for v, bit in desired)
            x = free
            while True:
                triggers[k][x | fixed] = code
                if not x:
                    break
                x = (x - 1) & free
    counts = Counter()

    def tree(k, values):
        z = triggers[k].get(values)
        if z is None and k == len(orbs):
            rows = [0] * n
            inv = [0] * n
            for (u, v), (idx, flip) in lits.items():
                (rows if (values >> idx & 1) ^ flip else inv)[u] |= 1 << v
            z = partition(V, n, rows, inv)
        if z is not None:
            counts[z % 4] += 1
            return f"(leaf {z})"
        i, j, d = orbs[k]
        return (
            f"(fork {i + j * 16 + d * 256} "
            + tree(k + 1, values)
            + " "
            + tree(k + 1, values | 1 << k)
            + ")"
        )

    t = tree(start, 31 if other else (1 << start) - 1)
    if other:
        name = "mixed"
    print(name, sum(counts.values()), "leaves", dict(counts))
    return name, t


def main():
    source = Path(__file__).with_name("TrotignonMinimality.lean").read_text()
    for sh in [(4,), (8,), (4, 4), (12,), (8, 4), (4, 4, 4)]:
        for other in [False, True] if sh == (4, 4, 4) else [False]:
            name, expected = make(sh, other)
            tree = source.split(f"def tree_{name} : Tree :=", 1)[1].split(
                "theorem checked_", 1
            )[0]
            if re.sub(r"\s+", " ", tree).strip() != expected:
                raise ValueError(f"Different certificate for {name}")
    print("All seven trees match.")


if __name__ == "__main__":
    main()
