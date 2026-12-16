"""Small independent checks. Lean proves the unrestricted results.
Run with Python 3.10+ alongside check_gap.py and WangDistinct.lean.
"""
from itertools import combinations, product
from math import factorial
from check_gap import edge, rot, vertices

if not __debug__:
    raise RuntimeError("Enable assertions")


def cycle(i, j):
    return (i - j) % 5 in (1, 4)


def check_closure(order, adj):
    def sep(i, j, k):
        return k not in (i, j) and adj(i, k) != adj(j, k)
    for i, j in product(range(order), repeat=2):
        if i == j:
            continue
        first = {k for k in range(order) if sep(i, j, k)}
        reached = first | {i, j} | {k for k in range(order)
                                    if any(sep(i, a, k) for a in first)}
        assert len(reached) == order
    print("All ordered pairs close in at most two rounds at order", order)


check_closure(16, edge)
check_closure(5, cycle)
for i in vertices:
    assert {edge(i, j) for j in vertices if i != j} == {False, True}
for p in product((True, False), repeat=5):
    assert any(p[i] == p[j] and cycle(i, j) != p[i]
               for i, j in combinations(range(5), 2))
print("All 32 proposed split partitions of C5 rejected.")


def sample(k):
    m = k - 3
    a = m // 2
    V = [(i, x) for i in vertices for x in range(m if i < 4 else 1)]
    assert len(V) == 4*k
    def spin(v):
        return rot(v[0]), v[1]
    assert set(map(spin, V)) == set(V)
    for bits in product((True, False), repeat=a*a):
        def adj(v, w):
            (i, x), (j, y) = v, w
            if i != j:
                return edge(i, j)
            if x == y:
                return False
            x, y = sorted((x, y))
            inside = y < a or (x < a and y < 2*a and bits[x*a + y-a])
            return inside == (i % 2 == 0)
        for v, w in combinations(V, 2):
            assert adj(v, w) == adj(w, v) != adj(spin(v), spin(w))
        assert bits == tuple(adj((0, x), (0, a+y))
                             for x, y in product(range(a), repeat=2))
    print("Order", 4*k, "checked", 2**(a*a), "matrices")


for k in range(4, 10):
    sample(k)

for n in (512, 1024, 2048, 4096, 8192):
    a = (n//4-3)//2
    guaranteed = a*a - (factorial(n)-1).bit_length()
    if guaranteed > 0:
        print(f"Order {n} guarantees at least 2^{guaranteed} classes by the factorial bound.")
    if n >= 4096:
        assert guaranteed >= (n*n+127)//128
