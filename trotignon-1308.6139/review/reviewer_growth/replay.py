"""Verify all three state sets directly against cyclic-coordinate graphs.
No generator, no successor hints, no relation masks and no Lean adjacency table
are used in computing the transitions."""
from review import src,cyclic,public
from collections import Counter
import re
def slot(x,y,m):
    if y>=8*m:return 1+(y-8*m)
    if y//8==x//8:return 5+y%8
    return 13+8*(y//8==m-1)+16*(y//8>x//8+1)+y%8
def ctl(x,m):
    if x>=8*m:return 24+(x-8*m)
    return x%8+8*(x>=8)+8*(x//8==m-1)
def signatures(m):
    n=8*m+4
    vs=[cyclic(m,x) for x in range(n)]
    return {(ctl(x,m),slot(x,x,m),ctl(x+1,m),frozenset((slot(x,y,m),slot(x+1,y,m),public(m,vs[x],vs[y])) for y in range(x+1,n))) for x in range(n)}
def pair(kind,a,b,yes):
    if kind==2:return a==5 or (a!=b and (((a-b)%5 in (1,4))==yes))
    if a>b:a,b=b,a
    if (a,b)==(2,3):return yes
    if (a,b)==(0,1):return yes==bool(kind)
    if kind==1 and (a,b) in ((0,3),(1,2)):return not yes
    return True
def blocks(kind):
    db={}
    for line in (src/f'OrdersCert{kind}.lean').read_text().splitlines():
        match=re.match(r'def block\d+_(\d+) : Block := ⟨(\d+), (0x[0-9a-f]+),',line)
        if not match:continue
        q,n,word=match.groups()
        word=int(word,16)
        db[int(q)]=[(word>>(225*i))%(1<<225) for i in range(int(n))]
    assert set(db)==set(range(29))
    return db
def validate(kind,cases):
    choices=5 if kind==2 else 4
    db=blocks(kind)
    complete=(1<<choices)-1
    assert all(((db[0][0]>>(5*j)) & complete)==complete for j in range(1,45))
    assert all((s&complete)!=complete for q in (24,28) for s in db[q])
    moves=0
    for q,here,target,triples in cases:
        relevant=set()
        for a in range(choices+int(kind==2)):
            trans=[(1<<(5*u+b),1<<(5*v+b)) for u,v,e in triples for b in range(choices) if pair(kind,a,b,e)]
            for state in db[q]:
                if a<5 and not (state>>(5*here+a)&1):continue
                wanted=(state&complete) | ((1<<a)&complete)
                for pre,post in trans:
                    if pre&state:wanted|=post
                relevant.add(wanted)
                moves+=1
        for required in relevant:
            assert any((s&required)==required for s in db[target]),(q,target,required)
    print('type',kind,'entries',sum(map(len,db.values())),'legal transitions',moves,'all covered')
if __name__=='__main__':
    cases=set()
    for m in range(2,9):
        cases.update(signatures(m))
        print('m',m,'distinct transitions so far',len(cases))
    for m in (9,15,35,112):
        assert not (signatures(m)-cases)
    for kind in range(3):validate(kind,cases)
