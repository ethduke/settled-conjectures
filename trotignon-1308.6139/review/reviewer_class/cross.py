import csv, itertools, re, sys
from pathlib import Path
import networkx as nx
if not __debug__:raise RuntimeError('Use assertions')
src=Path(sys.argv[1])
data=list(csv.DictReader(open(src/'wang16.csv')))
rows=[[int(r[f'row{i}']) for i in range(16)] for r in data]
Gs=nx.read_graph6(src/'wang16.g6')
def matrix(g):return [sum(1<<j for j in g[i]) for i in range(len(g))]
assert len(Gs)==443 and [matrix(g) for g in Gs]==rows
raw=(src/'WangData.lean').read_text().split('def matrix')[0]
packed=[int(n,16) for n in re.findall(r'0x[0-9a-f]+',raw)]
assert all(sum(x<<(16*j) for j,x in enumerate(row))==(packed[i//32]>>(256*(i%32)))%2**256 for i,row in enumerate(rows))
s=(src/'TrotignonSelfComplementary.lean').read_text()
g16=list(map(int,re.search(r'def rows .*?!\[([^\]]+)\]',s,re.S)[1].split(',')))
g=nx.Graph();g.add_nodes_from(range(16));g.add_edges_from((i,j) for i,j in itertools.combinations(range(16),2) if g16[i]>>j&1)
assert matrix(g)==g16
iso=nx.vf2pp_isomorphism(g,Gs[48])
assert iso and all((g16[i]>>j&1)==(rows[48][iso[i]]>>iso[j]&1) for i in range(16) for j in range(16))
print('G16 to index 48', [iso[i] for i in range(16)])
# Compare each previously reported induced hole result after separate perfectness test.
profiles=list(csv.DictReader(open('profiles.csv')))
old=list(csv.DictReader(open('../cuts.csv')))
assert len(old)==len(profiles)==443
for i,(u,v) in enumerate(zip(profiles,old)):
    assert int(u['index'])==int(v['index'])==i
    assert int(u['minimal_imperfect_order'])==int(v['shortest_odd_hole'])==int(v['shortest_odd_antihole'])
    assert int(u['antimorphisms'])==int(v['antimorphisms'])==int(data[i]['complementing_permutations'])
    assert int(u['partition_type'])==int(int(v['skew_splits'])>0)==int(i!=48)
print('Graph6, CSV, packed catalog and prior computational checks agree for all 443 rows.')
print('Induced nonempty subgraphs checked',65535*len(profiles))
