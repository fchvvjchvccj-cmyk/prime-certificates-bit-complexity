"""公共曲线在零点二重消失的分支，用两个平移中心恢复 k。"""
from math import comb,gcd
from pathlib import Path
from time import monotonic
from resource import getrusage,RUSAGE_SELF
from flint import fmpz_mat,fmpz_poly
from lift_grid import read,split
from cubic_lattice import roots,taylor
import json

def solve(n,A,comp):
    P,C,t=read(n)
    assert all(not v or h==0 or i>=2 for (i,h),v in A.items())
    a0,a1=A[0,0],A[1,0]
    m=abs(a0)
    g=gcd(m,a1)
    assert gcd(C,m)==gcd(a1//g,m)==1
    # 复用生成关系时的公开窗口，仍需验证整除。
    j=P.bit_length()-1
    a=comp['a']
    U=2**(a+1)
    s,b,d=5,4,22
    z=-pow(P,-1,C**s)%C**s
    w=-(a0//g)*pow(a1//g,-1,m**b)%m**b
    D=d+1
    goal=(P<<a)**s*2**(a*b)
    det=C**(s*(s+1)//2)*m**sum(max(b-2*i,0) for i in range(D))*U**(d*D//2)
    assert D**D*2**(d*D//2)*det**2*g**(2*b*D)<goal**(2*D)
    rows=[]
    for i in range(D):
        row=[0]*D
        for h in range(i,-1,-1):
            u,v=C**max(s-h,0),m**max(b-2*h,0)
            if h==i:
                row[h]=u*v
                continue
            p,q=-taylor(row,z,h)%u,-taylor(row,w,h)%v
            row[h]=(p+u*((q-p)*pow(u,-1,v)%v)+u*v//2)%(u*v)-u*v//2
        rows.append([x*U**i for i,x in enumerate(row)])
    mat=fmpz_mat(rows)
    start=monotonic()
    L=mat.lll(delta=0.76,eta=0.501,gram='approx')
    elapsed=monotonic()-start
    ok=[]
    values=[]
    for vec in L.tolist():
        H=sum(abs(int(x)) for x in vec)
        if not 0<H*g**b<goal:
            continue
        c=[int(x)//U**i for i,x in enumerate(vec)]
        assert all(v*U**i==vec[i] for i,v in enumerate(c))
        assert all(taylor(c,z,i)%C**max(s-i,0)==0 and taylor(c,w,i)%m**max(b-2*i,0)==0 for i in range(D))
        ok.append(H)
        values.append(c)
    assert ok
    c=values[0]
    R=sorted(roots(c,a+1)[0])
    assert R==sorted(int(i) for i,_ in fmpz_poly(c).roots() if 0<=i<U)
    found=[]
    for k in R:
        if k<2**a or (a0+a1*k)%(k*k) or C%(1+P*k):
            continue
        pair=split(n,P*(1+P*k))
        if pair:
            found.append([k,*pair])
    print('二次恢复',D,g,len(ok),len(R),len(found),min(ok).bit_length(),round(elapsed,4),getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
    assert found
    return dict(roots=R,found=found,heights=ok,poly=c,lll=elapsed)
if __name__=='__main__':
    n=int(Path('checkpoints/0.n').read_text())
    comp=json.loads(Path('checkpoints/component-0-62-10-1-3.json').read_text())
    A={tuple(key):v for key,v in comp['relation']}
    out=solve(n,A,comp)
    dst=Path('checkpoints/recovered.json')
    tmp=dst.with_suffix('.tmp')
    tmp.write_text(json.dumps(out))
    tmp.replace(dst)
