"""Search for failure of two tempting strengthenings to the formalized statements."""
from review import src,csv,re,combinations
from itertools import product
import networkx as nx
table=list(csv.reader(open(src/'wang16.csv')))[1:]
H=list(map(int,re.search(r'def wrow .*?!\[([^\]]+)\]',(src/'WangDistinct.lean').read_text(),re.S)[1].split(',')))
def graph(rows):
    g=nx.Graph()
    g.add_nodes_from(range(len(rows)))
    g.add_edges_from((i,j) for i,j in combinations(g,2) if rows[i]>>j&1)
    return g
for name,rows in [('H16',H)]+[(str(i),list(map(int,table[i][2:]))) for i in (2,5)]:
    g=graph(rows)
    witnesses=[min((c for c in nx.chordless_cycles(y) if len(c)>=5 and len(c)%2),key=len,default=None) for y in (g,nx.complement(g))]
    print(name, 'shortest odd holes in graph and complement',witnesses)
    if name!='H16':assert witnesses==[None,None]
    ordinary=[]
    for mask in range(1,65535):
        if not 2<=mask.bit_count()<=14:continue
        sides=[g.subgraph(i for i in g if ((mask>>i)&1)==b) for b in (0,1)]
        if not nx.is_connected(sides[0]) and not nx.is_connected(nx.complement(sides[1])):
            ordinary=[list(nx.connected_components(sides[0])),list(nx.connected_components(nx.complement(sides[1])))]
            break
    print(name,'ordinary skew split',ordinary)
    assert ordinary
def matrix_graph(R):
    # 28 vertices, four groups of size four, 12 singletons
    vertices=[(i,j) for i in range(16) for j in range(4 if i<4 else 1)]
    def adj(x,y):
        (i,a),(j,b)=x,y
        if i!=j:return (H[i]>>j)&1
        a,b=min(a,b),max(a,b)
        inside=b<2 or (a<2 and R[a][b-2])
        return inside!=(i%2==1)
    g=nx.Graph()
    g.add_nodes_from(vertices)
    g.add_edges_from((x,y) for x,y in combinations(vertices,2) if adj(x,y))
    return g
g,h=matrix_graph([[1,0],[0,0]]),matrix_graph([[0,0],[1,0]])
f={(i,j):(i,1-j if i<4 and j<2 else j) for i,j in g}
assert g.edges!=h.edges and nx.relabel_nodes(g,f).edges==h.edges
print('Explicit matrix collision at order 28, handled by the factorial bound')
