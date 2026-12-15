"""无进位后直接消元。只用已读整数，不读取样例参数。"""
from math import isqrt
from pathlib import Path
from flint import fmpz_poly as poly
from cubic_lattice import roots
from lift_grid import read,digits,split

def solve(n):
    P,C,t=read(n)
    u,v,_,_=digits(P,t)
    T=(t-u-P*v)//(P*P)
    R=poly([0,1])
    A=u+R*(R-1)
    c=u-R*R
    b=R*A-v
    w=P*(A-c)-R-1
    f=R*(w*c+2*A-P*b)
    g=R*w*b-T
    F=g*g+c*f*g-b*f*f
    if not T:
        return []
    assert int(F[0])==T*T and F.degree()<=13
    out=[]
    cfs=list(map(int,F.coeffs()))
    rr=sorted(roots(cfs,P.bit_length())[0])
    assert rr==sorted(int(x) for x,_ in F.roots() if 0<=x<1<<P.bit_length())
    for r in rr:
        if not 0<r<P:
            continue
        a,d=int(c(r)),int(b(r))
        if a*a+4*d<0:
            continue
        y=isqrt(a*a+4*d)
        for k in set([(a+y)//2,(a-y)//2]):
            if k<1 or k*k!=a*k+d:
                continue
            l=int(A(r))-k
            s=1+P*l-r
            e=1+P*k
            x=1+P*e*r
            if l>=1 and r<=s and C%e==0 and x*(1+P*e*s)==n:
                out.append((k,r,l,x))
    return out

if __name__=='__main__':
    for i in range(5):
        n=int(Path('checkpoints',str(i)+'.n').read_text())
        P,C,t=read(n)
        u,v,D,k0=digits(P,t)
        got=solve(n)
        assert got
        k,r,l,x=got[0]
        assert k0 is not None
        print('消元',i,len(got),k,r,l,k0-k,split(n,P*(1+P*k)) is not None,flush=True)
