"""Four parts, all 729 cross-adjacency signatures and every label action.
A complete cross pair is +1, an empty one is -1, a mixed one is 0."""
import collections
from itertools import permutations,combinations,product
V=range(4)
E=list(combinations(V,2))
def pair(p,e):return tuple(sorted(p[i] for i in e))
def apply(p,S):return frozenset(pair(p,e) for e in S)
templates={}
for name,plus,minus in [('diamond',[(0,1)],[(2,3)]),('rectangle',[(0,1),(2,3)],[(0,2),(1,3)])]:
    for lab in permutations(V):templates[(apply(lab,plus),apply(lab,minus))]=name
count=collections.Counter()
for z in product((-1,0,1),repeat=6):
    r=dict(zip(E,z))
    for p in permutations(V):
        if any(r[pair(p,e)]!=-r[e] for e in E):continue
        kinds=set()
        roles=set()
        for (plus,minus),name in templates.items():
            if any(r[e]!=1 for e in plus) or any(r[e]!=-1 for e in minus):continue
            kinds.add(name)
            if apply(p,plus)==minus and apply(p,minus)==plus:roles.add(name)
        if kinds and not roles:
            assert kinds=={'diamond'}
            assert any(p[a]==d and p[d]==a and p[b]==b and p[c]==c and
                       r[tuple(sorted((a,b)))]==r[tuple(sorted((a,c)))]==-1 and
                       r[tuple(sorted((d,b)))]==r[tuple(sorted((d,c)))]==1
                       for a,b,c,d in permutations(V))
        else:
            assert kinds==roles
        count[tuple(sorted(kinds)),tuple(sorted(roles))]+=1
print('Tested',3**6*24,'signature/action combinations')
for k,v in count.items():print(k,v)
