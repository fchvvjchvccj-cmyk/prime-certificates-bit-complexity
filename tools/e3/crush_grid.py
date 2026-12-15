"""本地维护的条件证书复验。只读使用 E0a 的基构造、整数根程序和云端 FLINT。"""
from pathlib import Path
from math import prod, gcd
from sys import argv
import json
from flint import fmpz_mat, fmpz_poly
from hidden_grid import base
from cubic_lattice import roots, taylor, exact

def frob(n):
    def mul(x,y):
        a,b=x
        c,d=y
        return ((a*c+6*b*d)%n,(a*d+b*c)%n)
    r=(1,0)
    for h in bin(n)[2:]:
        r=mul(r,r)
        if h=='1':
            r=mul(r,(3,1))
    return r==(3,n-1)

def grid(C,P,tag,m=12,k=3,beta=(9,32),J=256,limit=None):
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
        if z*l>=b*a0 or (1<<(z*l))>C**a0:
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
            if (1<<l)<=r<U and 1<r<C and r**z<=C**a0 and r%P==1 and C%r==0:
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

def run(tag,j,limit=None):
    t=int((Path('checkpoints')/tag).read_text())
    C,D,n,P=4*t+1,3*t+1,24*t+7,1<<j
    assert P>7 and t%P==0 and C>=2**768 and P**9>=C*C
    assert gcd(n,2*3*5*7*13)==1
    assert pow(5,2*t,C)==C-1
    if tag=='scalar':
        assert pow(3,(n-1)//2,n)==n-1
        assert P**50>=C**12 and P**50*C**38>=(4*n)**50
        hit=grid(C,P,tag,24,9,(19,50),limit=limit)
        assert hit==set() or (limit and hit is None)
        return
    assert pow(5,3*t//2,D)==D-1 and frob(n)
    z=pow(5,t//P,C*D)
    assert pow(pow(z,4,C),P//2,C)==C-1 and pow(pow(z,3,D),P//2,D)==D-1
    assert C**145>(4*n)**144
    print('三项通过',tag,n.bit_length(),C.bit_length(),D.bit_length(),j,n,flush=True)
    hit=grid(C,P,tag,limit=limit)
    assert hit==set() or (limit and hit is None)

if __name__=='__main__':
    run(argv[1],int(argv[2]),int(argv[3]) if len(argv)>3 else None)
