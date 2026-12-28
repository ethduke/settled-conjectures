"""Finite checks for CycleHardness.lean and the fixed-k argument in DETAILS.md.

Cycles are given by their lengths. `dist` minimizes the block costs of `word_metric`
over all set partitions. Standard library only. Takes a few seconds.
"""
import random
from functools import lru_cache
from itertools import combinations, combinations_with_replacement


def cost(lengths, k):
    """Cost of one block: one move only for a single cycle of length at most k."""
    if len(lengths) == 1 and lengths[0] <= k:
        return 1
    weight = sum(lengths) + len(lengths)
    return max(2, -(-(weight - 2) // (k - 1)))


def dist(lengths, k):
    n = len(lengths)

    @lru_cache(None)
    def best(mask):
        if not mask:
            return 0
        rest = [i for i in range(n) if mask >> i & 1]
        first, rest = rest[0], rest[1:]
        return min(cost([lengths[i] for i in (first, *c)], k)
                   + best(mask & ~sum(1 << i for i in (first, *c)))
                   for r in range(len(rest) + 1) for c in combinations(rest, r))
    return best((1 << n) - 1)


def splits(a, b):
    """Does the list a split into triples of sum b?"""
    if not a:
        return True
    return any(a[0] + a[i] + a[j] == b and
               splits([x for t, x in enumerate(a) if t not in (0, i, j)], b)
               for i, j in combinations(range(1, len(a)), 2))


def reduce_length(l, k):
    while l >= 2 * k:
        l -= k - 1
    return l


def dynamic(lengths, k):
    """The fixed-k algorithm: count vectors, one open block (size 0, 1 or more; weight)."""
    short = [reduce_length(l, k) for l in lengths]
    saved = sum((l - s) // (k - 1) for l, s in zip(lengths, short))
    sizes = sorted(set(short))

    def close(size, weight):
        if size == 0:
            return 0
        if size == 1 and weight <= k + 1:
            return 1
        return max(2, -(-(weight - 2) // (k - 1)))

    @lru_cache(None)
    def go(counts, size, weight):
        ans = close(size, weight) if not any(counts) else 10 ** 9
        if any(counts) and size:
            ans = close(size, weight) + go(counts, 0, 0)
        for i, c in enumerate(counts):
            if c:
                nxt = counts[:i] + (c - 1,) + counts[i + 1:]
                ans = min(ans, go(nxt, min(2, size + 1), weight + sizes[i] + 1))
        return ans
    return saved + go(tuple(short.count(s) for s in sizes), 0, 0)


def reduction():
    count = [0, 0]

    def check(a, m, b):
        t = 2 * m * b + 3
        d = dist([2 * x + 2 * t - 1 for x in a], b + 3 * t)
        yes = splits(a, b)
        assert d >= 2 * m and (d == 2 * m) == yes, (a, b, d)
        count[yes] += 1

    # m = 2: every multiset of 6 numbers with sum 2b, numbers above b included
    for b in range(9):
        for a in combinations_with_replacement(range(2 * b + 1), 6):
            if sum(a) == 2 * b:
                check(list(a), 2, b)
    # m = 3: random
    for _ in range(60):
        b = random.randint(4, 12)
        while True:
            a = [random.randint(0, b) for _ in range(8)]
            if 0 <= 3 * b - sum(a) <= b:
                break
        check(a + [3 * b - sum(a)], 3, b)
    print("reduction: %d split, %d do not" % (count[1], count[0]))


def fixed_k(trials=1500):
    for _ in range(trials):
        k = random.randint(2, 8)
        a = [random.randint(2, 3 * k) for _ in range(random.randint(0, 5))]
        long = random.randint(2 * k, 4 * k)
        assert dist(a + [long], k) == dist(a + [long - (k - 1)], k) + 1, (k, a, long)
        assert dynamic(a + [long], k) == dist(a + [long], k), (k, a, long)
        assert dynamic(a, k) == dist(a, k), (k, a)
    assert dynamic([2, 2], 5) == 2
    print("fixed k: %d random inputs" % trials)


if __name__ == "__main__":
    random.seed(1)
    reduction()
    fixed_k()
