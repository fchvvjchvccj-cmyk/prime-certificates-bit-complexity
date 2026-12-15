"""仅读入旧的独立标量公式，重建所有新增行和四面体。"""
from pathlib import Path
import sys,json
from itertools import combinations_with_replacement
import slant_verify as chk
from slant_verify import Q,Matrix,polar,pairs,split
original=chk.values
F=Q
def values(p,slant,x):
    out,sides=original(p,slant,x)
    u,v,t=p
    q,_,_,_,_,_,_,_,l,h0,j,_,m0,_,_=x
    c=6-t
    for i,s,y,Z,w,r,a in sides:
        rem=Z-(1+u+w)*r-(2+u+w)*a
        out.append(Z-u*m0-y*(2+u+w)-s*(F(11,80)+F(17,100)*(2+u+v)))
        out.append(Z+m0+(c-1-u-min(1,w))*s-l/2)
        out.extend([rem+c*r-l/2+m0,rem+(c*r-l/2)+i+s-h0,
            rem+(h0-r)-(1+c)*(y-a)+m0+j-h0,rem-(1+c)*(y-a)+i+s-r,
            rem-c*(h0-r)+m0-(1+u+w)*(j-h0),
            rem-c*(h0-r)+i+s-j-(1+u+w)*(j-h0)])
    return out,sides


chk.values=values

def face(g,t):
    def point(a,b):return a,b,-t
    A=Q(1,4)
    h=1+t
    if g==0:return [point(A,2*A),point(Q(81,100),2*A),point(A,4*A)]
    o=point(A,Q(0))
    i=point(h/3,Q(0))
    j=point(A,h-3*A)
    x=point(h/2,Q(0))
    y=point(A,h-2*A)
    return [[o,i,j],[i,j,y],[i,x,y]][g-1]

def check(i):
    g,k=divmod(i,24)
    l,b=divmod(k,8)
    S=[face(g,Q(1,10) if r>l else Q(1,100))[r-int(r>l)] for r in range(4)]
    for bit in f'{b:03b}':S=split(S,bit)
    leaves,expected,cert=json.loads(Path(f'checkpoints/joint-{i}.json').read_text())
    data={}
    for p,tr,y in cert:
        ys=[(a,Q(w)) for a,w in y]
        assert sum(w for _,w in ys)<=1
        trial=[tuple(map(Q,t)) for t in tr]
        for side,z,h,r in trial:assert side in [0,1] and 0<h<min(z,1) and 0<=r<z
        data[tuple(map(Q,p))]=chk.read(g!=1,trial,ys)
    paths=sorted(leaves)
    assert all(not v.startswith(u) for u,v in zip(paths,paths[1:]))
    assert sum(Q(1,2**len(p)) for p in paths)==1
    best=Q(1)
    for path in paths:
        T=S
        for bit in path:
            assert bit in '01'
            T=split(T,bit)
        tab={}
        V=Matrix([polar(T[j],T[k]) for j,k in pairs])
        for r,p in enumerate(T):
            for (j,k),row in zip(pairs,(V*data[p]).tolist()):tab[r,j,k]=tab[r,k,j]=row
        for a,b,c in combinations_with_replacement(range(4),3):
            best=min(best,-max(sum(t) for t in zip(tab[a,b,c],tab[b,a,c],tab[c,a,b]))/3)
    assert best==Q(expected) and best>0
    print(i,len(paths),best,flush=True)

if __name__=='__main__':
    if sys.argv[1]=='sum':
        rows=[r.split() for r in Path(sys.argv[2]).read_text().splitlines()]
        assert sorted(int(i) for i,n,v in rows)==list(range(96))
        for g in range(4):
            part=[(int(n),Q(v)) for i,n,v in rows if int(i)//24==g]
            print(g,sum(n for n,v in part),min(v for n,v in part))
    else:check(int(sys.argv[1]))
