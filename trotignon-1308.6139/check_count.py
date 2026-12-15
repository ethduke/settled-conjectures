"""Optional independent replay of the Wang order-16 counting certificates with Python 3.10+.

Run from any directory. Only the Lean kernel is needed for the actual proofs.
The normalizations and their proofs are in the Lean sources.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
V = range(16)


def read(name):
    return (ROOT / (name + ".lean")).read_text()


def catalog():
    blocks = [int(n, 16) for n in re.findall(r"0x[0-9a-f]+", read("WangData").split("def matrix")[0])]
    return [tuple(blocks[i//32] >> (256*(i%32)+16*j) & 65535 for j in V)
            for i in range(443)]


graphs = catalog()
seen = set()


def replay(name, shape, negative):
    # Build the orbit questions from scratch in lexicographic order.
    s = []
    for length in shape:
        a = len(s)
        s.extend([*range(a + 1, a + length), a])
    index = {}
    for i, j in combinations(V, 2):
        if (i, j) in index:
            continue
        k = len(index)
        value = 0
        while (i, j) not in index:
            index[i, j] = index[j, i] = k, value
            i, j, value = s[i], s[j], value ^ 1
    ids = sorted({k for k, _ in index.values()})
    queries = {k: n for n, k in enumerate(ids)}
    fixed = {}
    for i in range(16 - shape.count(4) * 4, 16, 4):
        fixed[queries[index[i, i+1][0]]] = 1
        fixed[queries[index[i, i+2][0]]] = int(i < 16 - 4 * negative)
    text = read("WangFour" + str(negative) if shape == [4]*4 else "WangShort")
    defs = dict(re.findall(r"def (wcase\w+) : Cert :=(.*?)theorem ok_", text, re.S))
    counts = Counter()

    def need(u, v, edge):
        k, flip = index[u, v]
        assert fixed[queries[k]] ^ flip == edge

    def leaf(code, extra):
        z, tag = divmod(code, 4)
        counts[tag] += 1
        if tag in (0, 3):
            length = 5 if tag == 0 else 16
            p = [(z >> (4*i)) & 15 for i in range(length)]
            assert len(set(p)) == length
            for i, j in combinations(range(length), 2):
                if tag == 0:
                    need(p[i], p[j], j-i in (1, 4))
                else:
                    seen.add(extra)
                    need(i, j, graphs[extra][p[i]] >> p[j] & 1)
        else:
            p = [(z >> (2*i)) & 3 for i in V]
            assert len(set(p)) == 4
            t = [z >> (48 + 2*i) & 3 for i in range(4)]
            assert sorted(t) == list(range(4)) and all(p[s[i]] == t[p[i]] for i in V)
            rules = [(0, 1, True)]
            if tag == 2:
                rules.extend([(3, 2, True), (0, 2, False), (3, 1, False)])
            else:
                rules.append((2, 3, False))
            for a, b, edge in rules:
                for i in V:
                    if p[i] == a:
                        for j in V:
                            if p[j] == b:
                                need(i, j, edge)

    def walk(tokens):
        op = next(tokens)
        if op in defs:
            subtree = iter(re.findall(r"\w+", defs[op]))
            walk(subtree)
            assert next(subtree, None) is None
        elif op == "leaf":
            leaf(int(next(tokens)), int(next(tokens)))
        else:
            assert op == "fork"
            q = int(next(tokens))
            assert q not in fixed
            for b in [0, 1]:
                fixed[q] = b
                walk(tokens)
            del fixed[q]

    walk(iter([name]))
    print(name, [counts[k] for k in range(4)])
    return counts


def signature(r):
    # Coarse invariant for pruning only. Resolve every tie by backtracking.
    return [tuple(sorted(r[j].bit_count() for j in V if r[i] >> j & 1)) for i in V]


def maps(r, s):
    left, right = signature(r), signature(s)
    options = [[j for j in V if left[i] == right[j]] for i in V]
    order = sorted(V, key=lambda i: len(options[i]))
    p = [-1]*16

    def go(d):
        if d == 16:
            yield tuple(p)
            return
        i = order[d]
        for j in options[i]:
            if j not in p and all((r[i] >> v ^ s[j] >> p[v]) & 1 == 0 for v in order[:d]):
                p[i] = j
                yield from go(d+1)
                p[i] = -1

    yield from go(0)


def check_symmetry(r, s):
    blocks = []
    used = set()
    for i in V:
        if i not in used:
            block = []
            while i not in used:
                used.add(i)
                block.append(i)
                i = s[i]
            blocks.append(block)
    for t in permutations(range(4)):
        for seeds in product(range(4), repeat=len(blocks)):
            groups = [0]*4
            for seed, block in zip(seeds, blocks):
                x = seed
                for i in block:
                    groups[x] |= 1 << i
                    x = t[x]
                if x != seed:
                    break
            else:
                if not all(groups):
                    continue
                a,b,c,d = groups
                if any(r[i] & b != b for i in V if a >> i & 1):
                    continue
                # An edge from C to D rules out a diamond.
                assert any(r[i] & d for i in V if c >> i & 1)
                # A missing D-C edge or an A-C or D-B edge rules out a rectangle.
                assert (any(r[i] & c != c or r[i] & b for i in V if d >> i & 1) or
                        any(r[i] & c for i in V if a >> i & 1))


def lower():
    buckets = {}
    counts = Counter()
    for r in graphs:
        assert all(not (r[i] >> i & 1) for i in V)
        assert all(not ((r[i] >> j ^ r[j] >> i) & 1) for i,j in combinations(V,2))
        for group in combinations(V,5):
            mask = sum(1 << i for i in group)
            assert not all((r[i] & mask).bit_count() == 2 for i in group)
        bucket = buckets.setdefault(tuple(sorted(signature(r))), [])
        for prev in bucket:
            assert next(maps(r, prev), None) is None
        bucket.append(r)
        complement = tuple(65535 ^ v ^ (1 << i) for i,v in enumerate(r))
        anti = list(maps(r, complement))
        assert anti
        counts[len(anti)] += 1
        for p in anti:
            check_symmetry(r,p)
    print("Classes grouped by number of complementing permutations", sorted(counts.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    total = Counter()
    for shape in [[16], [8,8], [8,4,4], [4]*4]:
        for q in range(shape.count(4)//2 + 1):
            suffix = "_" + str(q) if 4 in shape else ""
            total.update(replay("wcase" + "".join(map(str,shape)) + suffix, shape, q))
    print("C5, diamond, rectangle, isomorphism", [total[k] for k in range(4)])
    assert seen == set(range(443))
    lower()
    print("Verified all 443 representatives and the seven coverage trees.")
