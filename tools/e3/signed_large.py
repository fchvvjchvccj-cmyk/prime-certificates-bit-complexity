"""直接曲线支撑的完整整数基。默认在 517 上做 641 维约化。"""
from math import comb
from time import monotonic
import sys
from flint import fmpz_mat
from signed_grid import SUPPORTS

def direct(P,C,k,l,idx,rows=None):
    a,b,path=SUPPORTS[idx]
    assert not b
    E=1+P*k
    assert C%E==0 and (E*(1+P*l)-C)%(E*E)==0
    pts=[(i,j) for j,w in enumerate(path) for i in range(w)]
    n=len(pts)
    col={p:h for h,p in enumerate(pts)}
    B=fmpz_mat(n,n)
    m0=abs(C)**a
    z=pow(P,-1,m0)
    total=0
    start=monotonic()
    for r,(i,j) in enumerate(pts):
        h=min(i,j)
        power=max(a-i-h,0)
        total+=power
        s=abs(C)**power
        # 目标基为 (x+z)^(i-h) (y+z)^(j-h) ((x+z)(y+z)-Cz²)^h。
        for t in range(h+1):
            v=comb(h,t)*pow(-C*z*z,t,m0)*s
            for u in range(i-t+1):
                for w in range(j-t+1):
                    q=col[u,w]
                    B[r,q]=(B[r,q]+v*comb(i-t,u)*comb(j-t,w)*pow(z,i+j-2*t-u-w,m0))%m0
        assert int(B[r,r])==s or s==m0
        B[r,r]=s
        # 各行减去低次的整行，保持同一三角行列式。
        for t in range(r-1,-1,-1):
            if not B[r,t]:continue
            d=int(B[t,t])
            c=(int(B[r,t])+d//2)//d
            if c:
                for q in range(t+1):
                    B[r,q]-=c*B[t,q]
    assert prod_diag(B)==abs(C)**total
    print("基",n,total,monotonic()-start,flush=True)
    if rows is not None:
        assert 0<rows<=n
        assert all(B[i,j]==0 for i in range(rows) for j in range(rows,n))
        B=fmpz_mat([[B[i,j] for j in range(rows)] for i in range(rows)])
        n=rows
        pts=pts[:rows]
        print("子格",n,flush=True)
    L,U=B.lll(transform=True,delta=.76,eta=.501)
    assert U*B==L
    hits=0
    for i in range(n):
        value=sum(L[i,j]*k**u*l**v for j,(u,v) in enumerate(pts))
        assert value%(E**a)==0
        norm=sum(abs(L[i,j]) for j in range(n))
        if 0<norm<abs(E)**a:
            assert value==0
            if hits==0:
                print("首行一范数",norm,"上限",abs(E)**a,"非零系数数",sum(bool(L[i,j]) for j in range(n)))
                with open("checkpoints/short-"+str(n)+".txt","w") as out:
                    print(list(L.tolist()[i]),file=out)
                    print(list(U.tolist()[i]),file=out)
            hits+=1
    print("成功短行",hits,"总秒数",monotonic()-start,flush=True)

def prod_diag(B):
    d=1
    for i in range(B.nrows()): d*=B[i,i]
    return d

if __name__=="__main__":
    direct(4,129,-1,1,1,int(sys.argv[1]) if len(sys.argv)>1 else None)
