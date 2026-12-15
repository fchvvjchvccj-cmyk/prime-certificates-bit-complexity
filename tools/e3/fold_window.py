"""本地维护的条件证书复验。只读使用 E0a 的基构造、整数根程序和云端 FLINT。"""
from pathlib import Path
from math import prod, gcd
from sys import argv
import json
from flint import fmpz_mat, fmpz_poly
from hidden_grid import base
from cubic_lattice import roots, taylor, exact

def grid(C,P,tag,m=32,k=7,beta=(176,1),J=256,limit=None):
    b=C.bit_length()
    h=(b+J-1)//J
    s=m+1
    assert gcd(C,P)==1
    rows,sc,mod=base(C,P,1,0,k,m)
    a0,z=beta
    active=skip=uses=0
    polys={}
    hits=set()
    path=Path('checkpoints')/(tag+'-grid')
    path.mkdir(exist_ok=True)
    for i in reversed(range(J)):
        l=i*h
        if l>=a0:
            continue
        U,V=1<<(l+h),1<<(b-l)
        w=[V**max(0,k-j)*U**max(0,j-k) for j in range(s)]
        assert s**s*2**(m*s//2)*prod(w)**2<P**(m*s)
        active+=1
        if U<=1+P:
            skip+=1
            continue
        chk=path/str(i)
        if chk.exists():
            a=json.loads(chk.read_text())
        else:
            mat=fmpz_mat([[x*y for x,y in zip(row,w)] for row in rows])
            out=mat.lll(delta=0.76,eta=0.501,gram='approx')
            rows=[[exact(int(out[j,g]),w[g]) for g in range(s)] for j in range(s)]
            a=rows[0]
        assert 0<sum(abs(x)*y for x,y in zip(a,w))<P**m
        p=tuple(x*y for x,y in zip(a,sc))
        assert all(taylor(p,1,j)%mod[j]==0 for j in range(s))
        if p not in polys:
            rr=sorted(roots(p,b)[0])
            assert rr==sorted(int(x) for x,_ in fmpz_poly(list(p)).roots() if 0<=x<1<<b)
            polys[p]=rr
        for r in polys[p]:
            if (1<<l)<=r<U and 1<r<C and r<(1<<a0) and r%P==1 and C%r==0:
                hits.add(r)
        if not chk.exists():
            tmp=chk.with_suffix('.tmp')
            tmp.write_text(json.dumps(a))
            tmp.replace(chk)
        uses+=1
        if limit and uses==limit:
            print('检查点',tag,i,flush=True)
            return None
    print('窗口',tag,b,h,active,skip,uses,len(polys),sorted(hits),flush=True)
    return hits
