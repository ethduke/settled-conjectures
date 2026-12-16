from itertools import permutations,product,combinations
import networkx as nx
rows=[2752,2684,2818,2546,3082,1994,43,3881,172,3239,688,671]
v=range(len(rows))
def edge(u,w):return bool(rows[u]>>w&1)
assert all(edge(u,w)==edge(w,u)!=edge((u+1)%12,(w+1)%12) for u,w in combinations(v,2))
G=nx.Graph()
G.add_nodes_from(v);G.add_edges_from((u,w) for u,w in combinations(v,2) if edge(u,w))
assert not any(len(c)==5 for c in nx.chordless_cycles(G))
def check(p,rect):
 for i,j in permutations(v,2):
  a,b=p[i],p[j]
  if (a,b)==(0,1) and not edge(i,j):return False
  if (a,b)==(3,2) and edge(i,j)!=rect:return False
  if rect and (a,b) in ((0,2),(3,1)) and edge(i,j):return False
 return True
def preserving(k):
 for tau in permutations(range(4)):
  for s in product(range(4),repeat=k):
   p=list(s)
   for i in range(k,12):p.append(tau[p[i-k]])
   if len(set(p))<4 or not all(p[(i+k)%12]==tau[p[i]] for i in v):continue
   for rect in [False,True]:
    if check(p,rect):yield ('R' if rect else 'D', tau,p)
if __name__=='__main__':
 for k in (1,3):
  ps=list(preserving(k)); print(k,len(ps),ps[:1])
 print('antimorphisms',len(list(nx.vf2pp_all_isomorphisms(G,nx.complement(G)))))
