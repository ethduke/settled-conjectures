"""Independent replay of the finite obstruction. Python 3.10+."""
from itertools import combinations, permutations, product
from pathlib import Path
from math import comb
import re

if not __debug__:
    raise RuntimeError('Enable assertions')
src = Path(__file__).with_name("WangDistinct.lean").read_text()
rows = list(map(int,re.search(r'def wrow .*?!\[([^\]]+)\]',src,re.S).group(1).split(',')))
assert len(rows) == 16
vertices = range(16)
labels = range(4)

def edge(i, j):
    return bool(rows[i] >> j & 1)

def rot(i):
    return (i // 4)*4 + (i+1)%4

for i,j in combinations(vertices, 2):
    assert edge(i,j) == edge(j,i) != edge(rot(i),rot(j))
    assert any(edge(i,k) != edge(j,k) for k in vertices if k not in (i,j))

def count(rectangle):
    # Use disjoint, unordered pairs of labels in Wang's convention.
    ones = {(0,1),(2,3)} if rectangle else {(0,1)}
    zeros = {(0,2),(1,3)} if rectangle else {(2,3)}
    def compatible(i, a, j, b):
        pair = tuple(sorted((a,b)))
        return pair not in (zeros if edge(i,j) else ones)
    total = legal = full = 0
    for perm in permutations(labels):
        for seeds in product(labels, repeat=4):
            total += 1
            lab = []
            for c in seeds:
                for _ in range(4):
                    lab.append(c)
                    c = perm[c]
            if not all(compatible(i,lab[i],j,lab[j]) for i,j in combinations(vertices,2)):
                continue
            legal += 1
            # A label may occur anywhere in a fibre, even if the chosen
            # representative has a different label. Ignore the entire fibre.
            possible = {c for c in labels if any(
                all(compatible(i,c,j,lab[j]) for j in vertices if i != j)
                for i in vertices)}
            if len(possible)==4:
                full += 1
    assert total == 6144 and full == 0
    return total,legal,full

for r in (False,True):
    print('rectangle' if r else 'diamond', '(tried, pair-consistent, all labels possible)', count(r))
for k in range(4,22):
    profiles = {(i,j-i,l-j,k-l) for i,j,l in combinations(range(1,k),3)}
    assert len(profiles) == comb(k-1,3)
    assert all(min(p) >= 1 and sum(p) == k for p in profiles)
print('Checked positive ordered profiles through order 84.')
