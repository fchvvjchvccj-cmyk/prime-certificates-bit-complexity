"""在原连续证书的零高度面固定乘子，只核验向外延伸的三个系数。"""
import sys,json
from pathlib import Path
from itertools import combinations_with_replacement
from slant_verify import Q,Matrix,corners,mid,polar,split,read

def test(index):
    group=index//32
    O,X,Y,Z=corners
    a,b,c=(Q(1,3),Q(0),Q(0)),mid(O,Y),mid(O,Z)
    R=[[Y,(Q(25,48),Q(1,2),Q(0)),(Q(1,4),Q(29,32),Q(0)),(Q(1,4),Q(1,2),Q(13,32))],
       [O,a,b,c],[a,b,c,Z],[a,b,Y,Z],[a,X,Y,Z]][group]
    for bit in f"{index%32:05b}":
        R=split(R,bit)
    if all(p[2]>0 for p in R): return (0,Q(1))
    leaves,_,cert=json.loads(Path(f"checkpoints/extra-{index}.json").read_text())
    data={}
    for p,trials,y in cert:
        if Q(p[2])!=0: continue
        trials=[tuple(map(Q,t)) for t in trials]
        ys=[(i,Q(w)) for i,w in y]
        assert sum(w for _,w in ys)<=1
        data[tuple(map(Q,p))]=read(group!=1,trials,ys)
    def move(p,t):
        u,v,_=p
        if group==0:
            h=1+t*Q(64,13)
            return (O[0]+h*(u-O[0]),Y[1]+h*(v-Y[1]),-t)
        return (O[0]+(1+2*t)*(u-O[0]),(1+2*t)*v,-t)
    # 由零和正负一处的值恢复二次式。仅作多项式外推，不在外点重选分支。
    best=Q(1)
    count=0
    for path in leaves:
        S=R
        for bit in path: S=split(S,bit)
        S=[p for p in S if not p[2]]
        if not S: continue
        count+=1
        pairs=list(combinations_with_replacement(range(len(S)),2))
        rows=[polar(move(S[j],t),move(S[k],t)) for j,k in pairs for t in (Q(0),Q(1),Q(-1))]
        tab={}
        for i,p in enumerate(S):
            h=(Matrix(rows)*data[p]).tolist()
            for m,(j,k) in enumerate(pairs):
                tab[i,j,k]=tab[i,k,j]=h[3*m:3*m+3]
        for i,j,k in combinations_with_replacement(range(len(S)),3):
            R0=[[sum(terms)/3 for terms in zip(*items)]
                for items in zip(tab[i,j,k],tab[j,i,k],tab[k,i,j])]
            for col,(v0,vp,vm) in enumerate(zip(*R0)):
                assert v0 < -Q(1,4000000)
                d=max(Q(0),(vp-vm)/2)
                e=max(Q(0),(vp+vm)/2-v0+(Q(1,2) if col==0 else 0))
                if d+e: best=min(best,-v0/(d+e/1000))
    return count,best

if sys.argv[1]=="sum":
    rows=[r.split() for r in Path(sys.argv[2]).read_text().splitlines()]
    assert sorted(int(i) for i,_,_ in rows)==list(range(160))
    for g in range(5):
        part=[(int(n),Q(x)) for i,n,x in rows if int(i)//32==g]
        print(g,sum(n for n,x in part),min(x for n,x in part),int(min(x for n,x in part)*10**12))
else:
    print(sys.argv[1],*test(int(sys.argv[1])))
