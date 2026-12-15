"""从截面定义重建新薄层，仅读旧的齐次行，不调用支撑搜索或对偶规划。"""
import sys,json
from itertools import combinations_with_replacement,combinations
from pathlib import Path
from slant_verify import read,Q,polar,Matrix,pairs,split

def layer(h,group):
    u,v=Q(1,4),Q(1,2)
    def vertex(x,y):return (x,y,-h)
    lower=vertex(u,0*h)
    corner=vertex(u,1+h-2*u)
    right=vertex((1+h)/2,0*h)
    cross=vertex((1+h)/3,0*h)
    left=vertex(u,1+h-3*u)
    a=Q(41,32)+2*h
    return [[vertex(u,v),vertex((a-v)*2/3,v),vertex(u,a-3*u/2)],
            [lower,cross,left],[cross,left,corner],[cross,right,corner]][group]

def mother(i,d):
    g=i//24
    j=i//8%3
    A,B=layer(Q(0),g),layer(d,g)
    return [A[l] for l in range(j+1)]+[B[l] for l in range(j,3)]

def volume(d):
    for g in [0,1]:
        axes=[0] if g==0 else [1,2,3]
        total=Q(0)
        for k in axes:
            for j in range(3):
                S=mother(24*k+8*j,d)
                v=Matrix([[Q(1),*x] for x in S]).det()
                assert v
                total+=abs(v)
        start=Q(13,32) if g==0 else Q(1,2)
        rate=Q(2) if g==0 else Q(1)
        slope=Q(3,2) if g==0 else Q(2)
        assert total==((start+rate*d)**3-start**3)/(slope*rate)
        print("六倍体积",g,total)

def check(i,d):
    S=mother(i,d)
    for bit in format(i%8,"03b"):S=split(S,bit)
    leaves,exact,cert=json.loads(Path(f"checkpoints/strip-{d.denominator}-{i}.json").read_text())
    data={}
    for point,trials,weights in cert:
        tt=[tuple(map(Q,t)) for t in trials]
        ww=[(j,Q(w)) for j,w in weights]
        assert sum(w for _,w in ww)<=1
        for side,z,t,r in tt:
            assert side in [0,1] and 0<t<min(1,z) and 0<=r<z and z<=10
        data[tuple(map(Q,point))]=read(i//24!=1,tt,ww)
    keys=sorted(leaves)
    assert all(not b.startswith(a) for a,b in zip(keys,keys[1:]))
    assert sum(Q(1,2**len(k)) for k in keys)==1
    worst=Q(1)
    for key in keys:
        U=S
        for bit in key:
            assert bit in "01"
            U=split(U,bit)
        V=Matrix([polar(U[j],U[k]) for j,k in pairs])
        tab={}
        for r,p in enumerate(U):
            for (j,k),w in zip(pairs,(V*data[p]).tolist()):tab[r,j,k]=tab[r,k,j]=w
        for a,b,c in combinations_with_replacement(range(4),3):
            worst=min(worst,-max(sum(t) for t in zip(tab[a,b,c],tab[b,a,c],tab[c,a,b]))/3)
    assert worst>0 and worst==Q(exact)
    print(i,len(keys),worst,flush=True)

d=Q(1,int(sys.argv[1]))
if sys.argv[2]=="sum":
    volume(d)
    rows=[r.split() for r in Path(sys.argv[3]).read_text().splitlines()]
    assert sorted(int(r[0]) for r in rows)==list(range(96))
    for k in range(4):
        part=[(int(n),Q(v),int(i)) for i,n,v in rows if int(i)//24==k]
        print(k,sum(n for n,v,i in part),min((v,i) for n,v,i in part))
else:check(int(sys.argv[2]),d)
