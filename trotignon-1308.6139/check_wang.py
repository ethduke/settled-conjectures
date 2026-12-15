"""Rebuild the WangMinimum.lean certificates using Python 3.10+.

Only used to reproduce the data. Lean checks coverage and every witness.
"""

from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import re


def pack(xs, width):
    return sum(x << (width * i) for i, x in enumerate(xs))


def make(shape, mixed=False):
    n = sum(shape)
    vertices = range(n)
    blocks = []
    s = []
    for length in shape:
        block = list(range(len(s), len(s) + length))
        blocks.append(block)
        s.extend(block[1:] + block[:1])

    # Adjacency on each pair orbit is determined by one bit.
    orbits, pairs = [], {}
    for i, j in combinations(vertices, 2):
        if (i, j) in pairs:
            continue
        a, b, k = i, j, 0
        while (a, b) not in pairs:
            pairs[a, b] = pairs[b, a] = (len(orbits), k % 2)
            a, b, k = s[a], s[b], k + 1
        assert k % 2 == 0
        orbits.append((i, j, k))

    fixed = {}
    if shape == (4, 4, 4):
        for i in (0, 4, 8):
            fixed[pairs[i, i + 1][0]] = 1
            fixed[pairs[i, i + 2][0]] = int(i != 8 or not mixed)

    # Each witness specifies a partial assignment sufficient to certify it.
    witnesses = {}

    def add(code, constraints):
        needs = {}
        for i, j, edge in constraints:
            index, flip = pairs[i, j]
            bit = edge ^ flip
            if index in fixed:
                if bit != fixed[index]:
                    return
            elif needs.setdefault(index, bit) != bit:
                return
        witnesses.setdefault(tuple(sorted(needs.items())), code)

    for group in combinations(vertices, 5):
        for rest in permutations(group[1:]):
            if rest[0] < rest[-1]:
                c = group[:1] + rest
                add(4 * pack(c, 4), ((c[i], c[j], j - i in (1, 4))
                                     for i, j in combinations(range(5), 2)))

    # The first label on each cycle and the action on labels determine p.
    diamond = [(0, 1, 1), (2, 3, 0)]
    rectangle = [(0, 1, 1), (0, 2, 0), (3, 2, 1), (3, 1, 0)]
    for tau in permutations(range(4)):
        for seeds in product(range(4), repeat=len(blocks)):
            p = []
            for seed, block in zip(seeds, blocks):
                label = seed
                for _ in block:
                    p.append(label)
                    label = tau[label]
                if label != seed:
                    break
            else:
                if len(set(p)) < 4:
                    continue
                reps = [p.index(t) for t in range(4)]
                z = pack(p, 2) + (pack(reps, 4) << 32) + (pack(tau, 2) << 48)
                for kind, rules in enumerate([diamond, rectangle], 1):
                    add(4 * z + kind, ((i, j, edge) for a, b, edge in rules
                                       for i in vertices if p[i] == a
                                       for j in vertices if p[j] == b))

    counts = Counter()

    def tree(options):
        if () in options:
            code = options[()]
            counts[code % 4] += 1
            return f"(leaf {code})"
        # Prefer questions that occur in many short witnesses.
        score = Counter()
        for needs in options:
            for v, _ in needs:
                score[v] += 1 << (len(orbits) - len(needs))
        pivot = max(score, key=score.get)
        children = [{}, {}]
        for needs, code in options.items():
            free = tuple(x for x in needs if x[0] != pivot)
            for bit in (0, 1):
                if (pivot, 1 - bit) not in needs:
                    children[bit].setdefault(free, code)
        i, j, d = orbits[pivot]
        return f"(fork {i + 16*j + 256*d} {tree(children[0])} {tree(children[1])})"

    result = tree(witnesses)
    name = "mixed" if mixed else "s" + "_".join(map(str, shape))
    print(name, sum(counts.values()), "leaves (pentagon, diamond, rectangle)",
          tuple(counts[k] for k in range(3)))
    return name, result


def certificates():
    # The 12-cycle reduces to three 4-cycles by taking its cube in Lean.
    for shape in [(4,), (8,), (4, 4), (8, 4), (4, 4, 4)]:
        yield make(shape)
    yield make((4, 4, 4), True)


if __name__ == "__main__":
    source = Path(__file__).with_name("WangMinimum.lean").read_text()
    for name, expected in certificates():
        actual = source.split(f"def cert_{name} : Tree :=", 1)[1].split("theorem verified_", 1)[0]
        if re.sub(r"\s+", " ", actual).strip() != expected:
            raise ValueError(f"Certificate mismatch for {name}")
    print("All six trees match.")
