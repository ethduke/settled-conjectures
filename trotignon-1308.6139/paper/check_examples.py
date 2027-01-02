"""Recheck the two examples directly from the TeX table with Python 3.10+.
Run without -O. This script checks the witnesses, not the classification."""
from pathlib import Path
import re
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError('Use Python without -O')
tex = Path(__file__).with_name('main.tex').read_text()
rows = [int(x) for line in tex.splitlines() if line.count('&') == 9 and '--' in line
        for x in re.findall(r'&(\d+)', line)]
assert len(rows) == 32
G,H = rows[:16],rows[16:]
V = range(16)
for R, length in [(G,8),(H,4)]:
    rot = [i+1 if (i+1)%length else i+1-length for i in V]
    def edge(i,j):
        return (R[i] >> j) & 1
    assert all(0 <= R[i] < 65536 and not edge(i,i) for i in V)
    for i,j in combinations(V,2):
        assert edge(i,j) == edge(j,i) != edge(rot[i],rot[j])
    for S in combinations(V,5):
        assert any(sum(edge(i,j) for j in S) != 2 for i in S)
print('Both graphs are self-complementary and induced-C5-free.')

def connected(rows, mask):
    seen = mask & -mask
    todo = seen
    while todo:
        bit = todo & -todo
        fresh = rows[bit.bit_length()-1] & mask & ~seen
        seen |= fresh
        todo = (todo ^ bit) | fresh
    return seen == mask

complement = [~r & ~(1 << i) for i,r in enumerate(G)]
for X in range(1,65535):
    Y = 65535 ^ X
    assert connected(G,X) or connected(complement,Y)
    patterns = {G[i]&Y for i in V if X >> i & 1}
    if len(patterns)==2:
        m,n = patterns
        assert not (m and n and (m^n)==Y)
print('G has neither ordinary partition.')

deg = [r.bit_count() for r in H]
assert {r.bit_count() for r in G} == {6,9}
assert [i for i in V if deg[i]==10] == [8,10]
fixed = {8}
for v in [4,0,1,2,3,5,6,7,9,10,11,12,13,14,15]:
    assert [i for i in V if i not in fixed and deg[i]==deg[v] and
            all(edge(i,j)==edge(v,j) for j in fixed)] == [v]
    fixed.add(v)
assert [i for i in V if deg[i]==7 and not edge(i,8)] == [4]

def partitions(parts):
    A,B,C,D = parts
    def all_edges(P,Q,b):
        return all(edge(i,j)==b for i in P for j in Q)
    cd = all_edges(C,D,1)
    return (cd and all_edges(A,B,0),
            cd and all_edges(A,B,1) and all_edges(A,D,0) and all_edges(B,C,0))

assert partitions([[0,1,2,3,4,5,8,9,12,13],[11],[6,10,14],[7,15]])[0]
count = 0
for pi in permutations(range(4)):
    for seed in product(range(4),repeat=4):
        parts = [[] for _ in range(4)]
        for b,c in enumerate(seed):
            for j in range(4):
                parts[c].append(4*b+j)
                c = pi[c]
        assert not all(parts) or not any(partitions(parts))
        count += 1
assert count == 6144
print('H is distinct, has a skew partition and passes all 6144 exclusions.')
