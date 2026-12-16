"""Fresh consistency checks of cyclic coordinates, set-valued support and growth constants."""
from pathlib import Path
from itertools import combinations,permutations,product
from collections import Counter
import re,csv
src=Path(__file__).resolve().parents[2]
raw=int(re.search(r'def row.*?(0x[a-f0-9]+)',(src/'OrdersCheck.lean').read_text())[1],16)
def edges(m,x,y):
    assert x<y
    a,b=x//8,y//8
    p=24+x%8 if a==m else (0 if a==0 else 16 if a==m-1 else 8)+x%8
    q=(1 if b==m else 5 if a==b else 13 if b==a+1 and b!=m-1 else 21 if b==a+1 else 37 if b==m-1 else 29)+y%8
    return bool(raw>>(45*p+q)&1)
def cyclic(m,x):
    col,r=divmod(x,8)
    if col==m:return (2,r)
    side,h,e=r//4,r//2%2,r%2
    return (side,2*(h*m+ (m-1-col if side else col))+e)
def public(m,u,v):
    if u>v:u,v=v,u
    (a,i),(b,j)=u,v
    if a==2:return (i,j) in [(0,1),(0,2),(2,3)]
    if b==2:
        if a==0:return [i<2*m,i in (2*m-1,2*m),i>=2*m,i in (0,4*m-1)][j]
        return [i not in (0,4*m-1),i>=2*m,i not in (2*m-1,2*m),i<2*m][j]
    if a==b:return (j-i in (1,4*m-1)) != bool(a)
    return (i//2+j//2)%(2*m)<m
def spin(m,a,i):
    return [(1,i),(0,(i+2*m)%(4*m)),(2,(i+1)%4)][a]
def cyclic_check():
    tested=0
    for m in [*range(2,40),59,113]:
        n=8*m+4
        vs=[cyclic(m,x) for x in range(n)]
        assert len(set(vs))==n and all((a==2)==(x>=8*m) for x,(a,i) in enumerate(vs))
        sv=[spin(m,*u) for u in vs]
        assert set(vs)==set(sv)
        for i,j in combinations(range(n),2):
            e=edges(m,i,j); tested+=1
            assert e==public(m,vs[i],vs[j])!=public(m,sv[i],sv[j]),(m,i,j)
    print(tested,'pair comparisons of table, cyclic description and complementing maps OK')
def domains(rows):
    # S_i consists of all labels seen at any vertex in group i. Four shifts
    # preserve S_i, but need not preserve individual labels. Every pair in
    # S_i x S_j must fit adjacency. This allows arbitrary interior edges.
    n=len(rows)
    counts=Counter()
    for r in (0,1):
        # 0 skew: AB empty, CD full. 1 symmetric: AB, CD full, BC, DA empty.
        full=[(2,3)] if not r else [(0,1),(2,3)]
        empty=[(0,1)] if not r else [(1,2),(0,3)]
        def can(s,t,e):
            bad=empty if e else full
            return all(not (((s>>i)&1 and (t>>j)&1) or ((s>>j)&1 and (t>>i)&1)) for i,j in bad)
        rules=[[[can(s,t,e) for e in (0,1)] for t in range(16)] for s in range(16)]
        for tau in permutations(range(4)):
            shift=[sum(1<<tau[i] for i in range(4) if (s>>i)&1) for s in range(16)]
            blocks=[]
            for s in range(1,16):
                b=[s]
                for t in range(3):b.append(shift[b[-1]])
                if shift[b[-1]]==s:blocks.append(b)
            def search(parts,seen):
                i=len(parts)
                if i==n:
                    counts[(r,seen==15)]+=1
                    return
                for block in blocks:
                    vals=parts+block
                    if all(rules[vals[x]][vals[y]][(rows[x]>>y)&1] for x in range(i,i+4) for y in range(x)):
                        search(vals,seen|block[0]|block[1]|block[2]|block[3])
            search([],0)
    return counts
def seedcheck():
    table=list(csv.reader(open(src/'wang16.csv')))[1:]
    H=list(map(int,re.search(r'def wrow .*?!\[([^\]]+)\]',(src/'WangDistinct.lean').read_text(),re.S)[1].split(',')))
    V=range(16)
    # P4 with antimorphism (0 1 2 3) taking edges to nonedges.
    p=[(1<<1)|(1<<2),1,1|(1<<3),1<<2]
    assert all(domains(p)[(r,True)] for r in (0,1))
    for name,rows in [('H16',H)]+[(str(i),list(map(int,table[i][2:]))) for i in (2,5)]:
        assert all(any((rows[x]&m) not in (0,m) for x in V if not (m>>x)&1) for m in range(1,65535) if m.bit_count()>1)
        def iso(prefix):
            i=len(prefix)
            if i==16:
                yield prefix; return
            for j in V:
                if j in prefix:continue
                if rows[j].bit_count()+rows[i].bit_count()!=15:continue
                if all(((rows[i]>>x)^(rows[j]>>y))&1 for x,y in enumerate(prefix)):
                    yield from iso(prefix+[j])
        assert sorted(iso([]))==sorted([[4*(i//4)+(i+d)%4 for i in V] for d in (1,-1)])
        support=domains(rows)
        assert all(not support[(r,True)] for r in (0,1))
        print(name,'prime; both complementing permutations checked; domain solutions (kind, full)',support)
    return H
if __name__=='__main__':
    cyclic_check()
    seedcheck()
