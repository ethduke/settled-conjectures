"""Optional independent replay of the order-16 certificates with Python 3.10+.

Run from any directory. Only the Lean kernel is needed for the actual proofs.
The normalizations and the stabilizer proof are in the Lean sources.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
V = range(16)


def read(name):
    return (ROOT / (name + ".lean")).read_text()


def rows(name, var):
    match = re.search(r"def " + var + r" : Fin 16 → ℕ := !\[([^\]]+)\]", read(name))
    return list(map(int, match[1].split(",")))


G = rows("TrotignonSelfComplementary", "rows")
H = rows("WangDistinct", "wrow")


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
    text = read("Order16Four" + str(negative) if shape == [4]*4 else "Order16Cycles")
    defs = dict(re.findall(r"def (case\w+) : Cert :=(.*?)theorem ok_", text, re.S))
    counts = Counter()

    def need(u, v, edge):
        k, flip = index[u, v]
        assert fixed[queries[k]] ^ flip == edge

    def leaf(code):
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
                    need(i, j, G[p[i]] >> p[j] & 1)
        else:
            p = [(z >> (2*i)) & 3 for i in V]
            assert len(set(p)) == 4
            rules = [(0, 1, tag == 2), (2, 3, True)]
            if tag == 2:
                rules.extend([(0, 3, False), (1, 2, False)])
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
            leaf(int(next(tokens)))
            next(tokens)  # Auxiliary masks are recomputed from colors above.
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


def wang():
    s = [4*(i//4) + (i+1)%4 for i in V]
    assert max(r.bit_count() for r in G) == 9
    assert H[8].bit_count() == 10
    assert all((H[i] >> j ^ H[s[i]] >> s[j]) & 1 for i, j in combinations(V, 2))
    for group in combinations(V, 5):
        mask = sum(1 << i for i in group)
        assert not all((mask & H[i]).bit_count() == 2 for i in group)
    for t in permutations(range(4)):
        for seeds in product(range(4), repeat=4):
            p = [v for x in seeds for v in (x, t[x], t[t[x]], t[t[t[x]]])]
            if len(set(p)) != 4:
                continue
            for rules in [[(0, 1, 1), (2, 3, 0)],
                          [(0, 1, 1), (3, 2, 1), (0, 2, 0), (3, 1, 0)]]:
                assert any((H[i] >> j & 1) != b for a, c, b in rules
                           for i in V if p[i] == a for j in V if p[j] == c)
    print("Wang: checked the graph and 6,144 seed assignments.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    total = Counter()
    for shape in [[16], [8, 8], [8, 4, 4], [4]*4]:
        for k in range(shape.count(4)//2 + 1):
            suffix = "_" + str(k) if 4 in shape else ""
            total.update(replay("case" + "".join(map(str, shape)) + suffix, shape, k))
    print("C5, skew, symmetric, isomorphism:", [total[k] for k in range(4)])
    assert sum(total.values()) == 150950 and total[3] == 96
    wang()
