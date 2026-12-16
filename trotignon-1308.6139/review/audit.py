"""Untrusted, independent finite checks. Build cuts.cpp first. Run with Python 3.10+ and NetworkX 3.5."""
from pathlib import Path
import csv,re,subprocess,itertools,collections
import networkx as nx
here=Path(__file__).resolve().parent
src=here.parent
if not __debug__: raise RuntimeError("Assertions must be enabled")
def masks(G):
    return [sum(1<<v for v in G[u]) for u in range(len(G))]
def graph(rows):
    G=nx.Graph()
    G.add_nodes_from(range(len(rows)))
    G.add_edges_from((u,v) for u,r in enumerate(rows) for v in range(len(rows)) if (r>>v)&1)
    assert masks(G)==rows
    return G
def scan(gs):
    buf=''.join(' '.join(map(str,masks(g)))+'\n' for g in gs)
    z=subprocess.run([here/'cuts'],input=buf,text=True,check=True,capture_output=True)
    rows=[tuple(map(int,line.split()[:6])) for line in z.stdout.splitlines()]
    assert len(gs)==len(rows)
    return rows
def named(filename,decl):
    s=(src/filename).read_text()
    return graph(list(map(int,re.search('def '+decl+r' .*?!\[([^\]]+)\]',s,re.S)[1].split(','))))
G16=named("TrotignonSelfComplementary.lean","rows")
H16=named("WangDistinct.lean","wrow")
control=scan([nx.path_graph(4),nx.cycle_graph(5),nx.cycle_graph(7),nx.complement(nx.cycle_graph(7))])
assert control[0][-1]>0 and control[1][1:3]==(5,5) and control[2][1:3]==(7,0) and control[3][1:3]==(0,7)
print('Positive controls passed for preserved partitions, C5, C7 and complement of C7')
gs=nx.read_graph6(src/'wang16.g6')
table=list(csv.reader(open(src/'wang16.csv')))[1:]
raw=(src/'WangData.lean').read_text().split('def matrix')[0]
chunks=b''.join(int(word,16).to_bytes(1024,'little') for word in re.findall('0x[0-9a-f]+',raw))
assert len(gs)==len(table)==443
for i,g in enumerate(gs):
    assert len(g)==16 and masks(g)==list(map(int,table[i][2:])) and int(table[i][0])==i
    assert b''.join(r.to_bytes(2,'little') for r in masks(g))==chunks[i*32:(i+1)*32]
print('All 443 matrices match Graph6, CSV, and the packed Lean data')
# A different invariant from the Lean catalog. Confirm every tie by exact isomorphism testing.
buckets=collections.defaultdict(list)
for i,g in enumerate(gs):
    inv=tuple(sorted((g.degree[v],nx.triangles(g,v),tuple(sorted(g.degree[u] for u in g[v]))) for v in g))
    buckets[inv].append(i)
ties=0
for bucket in buckets.values():
    for i,j in itertools.combinations(bucket,2):
        ties+=1
        assert not nx.vf2pp_is_isomorphic(gs[i],gs[j]),(i,j)
print('All pairs nonisomorphic. Pairs requiring exact VF2++ after invariants:',ties)
ans=scan(gs)
only=[]
with (here/'cuts.csv').open('w') as out:
    print('index,antimorphisms,shortest_odd_hole,shortest_odd_antihole,skew_splits,rectangle_cuts,preserved_pairs',file=out)
    for i,(a,h,t,s,r,p) in enumerate(ans):
        print(i,a,h,t,s,r,p,sep=',',file=out)
        assert a>0 and a==int(table[i][1]) and h!=5 and h==t and p==0
        if not (s or r):only.append(i)
assert only==[48] and nx.vf2pp_is_isomorphic(gs[48],G16)
print('No preserved partition in',len(gs),'graphs across',sum(a[0] for a in ans),'complementing permutations')
print('Unique class with no ordinary partition:',only,'isomorphic to G16')
print('Shortest odd hole lengths (0 means absent):',collections.Counter(x[1] for x in ans))
print('Berge count:',sum(h==t==0 for a,h,t,s,r,p in ans))
print('Candidate 2:',ans[2])
assert ans[2][0:3]==(2,0,0) and ans[2][3]>0
# Reconstruct the all-orders family from the cyclic description.
def joint(n):
    m=n//8
    u=4*m
    g=nx.Graph()
    g.add_nodes_from(range(n))
    for i,j in itertools.combinations(range(u),2):
        g.add_edge(i,j) if j-i in [1,u-1] else g.add_edge(i+u,j+u)
    g.add_edges_from((i,j+u) for i in range(u) for j in range(u) if (i//2+j//2)%(2*m)<m)
    if n%8:
        a,b,c,d=range(2*u,n)
        g.add_edges_from([(a,b),(a,c),(c,d)])
        for i in range(u):
            g.add_edge(i,a if i<u//2 else c)
            g.add_edge(i+u,d if i<u//2 else b)
            if i in [u//2-1,u//2]:g.add_edge(i,b)
            else:g.add_edge(i+u,c)
            if i in [0,u-1]:g.add_edge(i,d)
            else:g.add_edge(i+u,a)
    return g
for n,x in zip((16,20,24),scan([joint(n) for n in (16,20,24)])):
    assert x[0]>0 and x[1]!=5 and x[3:]==(0,0,0),(n,x)
    print('All-orders family',n,x)
def inflate(g,m,bit):
    vs=[(i,j) for i in range(16) for j in range(m if i<4 else 1)]
    y=nx.empty_graph(len(vs))
    for u,v in itertools.combinations(y,2):
        i,b=vs[u];j,c=vs[v]
        if i!=j:
            yes=g.has_edge(i,j)
        else:
            inside=(c<m//2 or (b<m//2 and c<2*(m//2) and bit))
            yes=(inside==(i%2==0))
        if yes:y.add_edge(u,v)
    return y
for label,base in [('H16',H16),('Berge 2',gs[2])]:
    probes=[inflate(base,m,b) for m in (2,3) for b in (False,True)]
    result=scan(probes)
    for x in result:
        assert x[0] and x[1]!=5 and x[3] and x[-1]==0
        if label=='Berge 2':assert x[1:3]==(0,0)
    print('Both matrices at orders 20 and 24:', label,result)
print('All direct cut checks passed')
