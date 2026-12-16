"""Run with Python 3.10+. Uses only the standard library. No graph catalog or Lean certificates."""
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def adjacent(rows, i, j):
    return (rows[i] >> j) & 1

def flips(rows, s):
    V = range(len(rows))
    assert sorted(s) == list(V)
    return all(adjacent(rows, i, j) != adjacent(rows, s[i], s[j]) for i, j in combinations(V, 2))

def check_graph(rows):
    n = len(rows)
    assert all(0 <= r < (1 << n) and not adjacent(rows, i, i) for i, r in enumerate(rows))
    assert all(adjacent(rows, i, j) == adjacent(rows, j, i) for i, j in combinations(range(n), 2))

def no_five(rows):
    # Every simple 2-regular graph of order five is a cycle.
    return all(any(sum(adjacent(rows, i, j) for j in S) != 2 for i in S)
               for S in combinations(range(len(rows)), 5))

def partition(parts):
    return frozenset(frozenset(block) for block in parts)

def fixed(P, s):
    return partition([s[i] for i in block] for block in P) == P

def kind(rows, P):
    assert len(P) == 4 and all(P)
    def complete(A, B):
        return all(adjacent(rows, i, j) for i in A for j in B)
    def empty(A, B):
        return not any(adjacent(rows, i, j) for i in A for j in B)
    found = set()
    for A,B,C,D in permutations(P):
        if complete(A, B) and empty(C, D):
            found.add("diamond")
        if complete(A, B) and complete(D, C) and empty(A, C) and empty(D, B):
            found.add("rectangle")
    return found

def figure():
    # Paper vertex numbers 1,...,8 are converted to 0,...,7.
    E = [(1,2),(2,3),(3,4),(5,6),(6,7),(7,8)] + list(product((1,4), (5,6,7,8)))
    rows = [0]*8
    for i,j in E:
        rows[i-1] |= 1 << (j-1)
        rows[j-1] |= 1 << (i-1)
    check_graph(rows)
    A = partition([(0,3),(1,2),(4,7),(5,6)])
    B = partition([(0,3),(1,2),(4,),(5,6,7)])
    assert all("diamond" in kind(rows, P) for P in (A,B))
    anti = [s for s in permutations(range(8)) if flips(rows,s)]
    assert len(anti) == 4
    assert all(fixed(A,s) and not fixed(B,s) for s in anti)
    for s in anti:
        for x,y in [({0,3},{1,2}),({4,7},{5,6})]:
            assert {s[i] for i in x} == y and {s[i] for i in y} == x
    print("Figure 4: 40320 permutations, 4 antimorphisms, 4 preserve (a), 0 preserve (b).")

def universal_partition():
    # Clique C_i = i, independent vertices I_i = 6+i (indices modulo 6).
    V = range(12)
    def edge(i,j):
        if i>j:
            i,j = j,i
        return i!=j and i<6 and (j<6 or (j-i)%6 in {0,1,4})
    rows = [sum(1<<j for j in V if edge(i,j)) for i in V]
    check_graph(rows)
    assert no_five(rows)
    s = tuple(i+6 if i<6 else (i+3)%6 for i in V)
    shift = tuple(i//6*6 + (i+1)%6 for i in V)
    swap = tuple(i//6*6 + {2:5,5:2}.get(i%6,i%6) for i in V)
    # Three antimorphisms already suffice to rule out a common partition.
    anti = [s,tuple(shift[i] for i in s),tuple(swap[i] for i in s)]
    assert all(flips(rows,t) for t in anti)
    P = partition([range(i,i+6,2) for i in (0,1,6,7)])
    assert "diamond" in kind(rows,P) and fixed(P,s)
    # Any common partition is invariant under shift and s, transitive together.
    reached = {0}
    for _ in V:
        reached |= {f[i] for i in reached for f in (s,shift)}
    assert reached == set(V)
    # Transitivity forces four equal blocks, each of size three.
    # Enumerate each 3+3+3+3 unordered partition by taking the least unused vertex.
    def triples(S):
        if not S:
            yield ()
            return
        a = min(S)
        for b,c in combinations(sorted(S-{a}),2):
            T = frozenset((a,b,c))
            for rest in triples(S-T):
                yield (T,)+rest
    count = 0
    for blocks in triples(set(V)):
        count += 1
        assert not all(fixed(frozenset(blocks),f) for f in anti)
    assert count == 15400
    print("Split order 12: a preserved diamond exists. No common partition for three antimorphisms.")

def designated_permutation():
    rows = [3988,212,3667,848,2383,3392,1342,1283,1273,1037,997,53]
    check_graph(rows)
    assert no_five(rows)
    s = tuple((i+1)%12 for i in range(12))
    cube = tuple(s[s[s[i]]] for i in range(12))
    assert flips(rows,s) and flips(rows,cube)
    # A transitive 12-cycle preserving four parts must cycle the parts.
    # Thus residues modulo four form the only such partition, up to labels.
    R = partition([range(i,12,4) for i in range(4)])
    assert fixed(R,s) and not kind(rows,R)
    labels = (0,1,2,1,0,3)*2
    P = partition([i for i in range(12) if labels[i]==k] for k in range(4))
    assert "diamond" in kind(rows,P) and fixed(P,cube)
    print("C5-free order 12: the specified 12-cycle preserves no suitable partition. Its cube preserves a diamond.")

if __name__ == "__main__":
    figure()
    universal_partition()
    designated_permutation()
