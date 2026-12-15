"""连续区间、小合数、负侧、牛顿区间、退化点与事后核验。"""
from race_interval import *
from fractions import Fraction
from flint import fmpz
from pathlib import Path
from itertools import product

def sweep():
    # 前三项分母、找到证书、其中 A 立方不及 n。最后两项分别为固定链与合数。
    total=passed=small=first=bad=0
    bins=[0,0,0]
    for n in range(10003,200001,8):
        b=smooth(n)
        ok=bool(b and any(smoothcheck(n,pow(i,(n-1)//(b[0]*b[1]),n)) for i in (2,3,5,7)))
        hit=make(n)
        if hit:assert read(n,hit[0])
        if not fmpz(n).is_prime():
            assert not ok and not hit
            bad+=1
            continue
        total+=1
        if hit:first+=1
        if not ok:continue
        passed+=1
        if b[0]**3<n:
            small+=1
            bins[0]+=int(b[3][2]==0)
            bins[1]+=int(not fmpz(b[1]).is_prime())
            bins[2]+=int(b[3][1]>0)
    print('sweep',total,passed,small,first,bad,bins)
    paths=0
    for n in range(5,2000,2):
        if not fmpz(n).is_prime():
            if smooth(n):
                for z in range(n):
                    paths+=1
                    assert not smoothcheck(n,z)
    print('all residues',paths)

def windows():
    c=0
    for L,t,u,s,Y,W in product(range(1,5),range(1,6),range(1,6),(-1,1),range(4,19),range(3)):
        if Y<2*(W+1):continue
        for F in range(max(L*(Y-W),2*L+2),L*(Y+W)+1):
            x,y=1+t*F,s+u*F
            n=x*y
            D=t*u*L*L
            V=L*(u*x+t*y)
            U=L*abs(u-s*t)
            lo=Y-W-1
            assert D*lo**2<=n<=D*(Y+W+1)**2
            delta=V**2-4*D*n
            assert delta==U**2 and 1<gcd(n,V+U)<n
            J=ceildiv(n,lo**3)
            assert isqrt(4*D*n)<=V<=isqrt(4*D*n)+J
            a=Fraction(D*Y*Y+n,Y)
            assert (a-V)*Y==(t*(L*Y-F)-1)*(u*(L*Y-F)-s)
            err=Fraction(D*(W+1)**2,Y)
            for _ in range(2):
                assert a-err<=V<=a+J
                a=(a+4*D*n/a)/2
                err=err**2/(4*D*lo)
            if F%L==0 and F//L>=4:
                A=F//L
                C,l,r=band(n,A,L,s)
                assert l<=D<=r and A*D+C==V
                assert exclude(n,A,L,s,10000)[0]>1
                if L>1:assert screen(n,A,L,L,s,10000)[0]>1
            c+=1
    print('windows',c)

def sparse():
    for p in range(23,1000,2):
        if not fmpz(p).is_prime():continue
        for q in range(isqrt(p-1)+1,p):
            if (p-1)%q or not fmpz(q).is_prime():continue
            R=(p-1)//q
            if R%2 or R//2<=4 or not fmpz(R//2).is_prime():continue
            z=next(i for i in range(2,p) if pow(i,q,p)==1)
            print('rare',p,q,R,z)
            return

def audit():
    n=int(Path('../checkpoints/n8').read_text())
    assert make(n)
    for s in (1,-1):
        for p,_ in fmpz(n-s).factor():
            if p==2:continue
            assert fmpz(p).is_prime()
            assert p%1024 not in (1,1023)
    assert 512**9<64*n
    for h in range(2,8):
        m=2<<h
        for i in range(1,m):
            for j in range(1,m//i+1):
                assert not smallprime((m*i+1)*(m*j+1),m//2)
    print('old gate ruled out')
    for b in (80,820,131072):
        K=16384
        J=ceildiv(b,K)
        tau=128*b+2
        R=(20*K+10)*J+4
        print('meters',b,(b+2)*tau,97*b+2+2*tau+b+3,(2*J+2)*R,(K*J-1)*(2*J+2)*R)
    for b,c in ((80,188),(820,2001)):print('body',b,c*(b+2)*(128*b+2))
if __name__=='__main__':
    audit()
    sparse()
    sweep()
    windows()
