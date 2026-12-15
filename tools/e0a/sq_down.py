"""两条枚举、Jacobi 符号及七的局部表。"""
from math import gcd,isqrt
from collections import Counter
from flint import fmpz
from shift_check import setup

def run():
    limit=10**12
    shapes={3*t*t for t in range(2,isqrt(limit//3)+1,2)}
    exc=set()
    smooth=set()
    cnt=Counter()
    d=2
    while d**3-d<=limit:
        k=d*d-1
        x,y,u,v=0,1,2,k
        j=1
        while True:
            j+=1
            x,y,u,v=y,k*y-x,v,k*v-u
            H=d*y
            if H>limit:break
            assert (1+d*x*H)*(1+d*(k*y-x)*H)==H**4-H**2+1
            f=Counter({int(p):e for p,e in fmpz(H).factor()})
            assert any(e%2!=(p==3) for p,e in f.items()) or 3 not in f
            if set(f)<={2,3}:smooth.add(H)
            assert v*v-(k*k-4)*y*y==4
            assert (y-[0,1,-1][j%3])%(k+1)==(v-[2,-1,-1][j%3])%(k+1)==0
            cnt[d%2,d%3==0,j%3==0,j%4]+=1
            if isqrt(y)**2==y:cnt['平方']+=1
            if 3*isqrt(v//3)**2==v:cnt['三倍']+=1
            exc.add(H)
        d+=1
    assert smooth=={6,16,24,288} and not exc&shapes
    print(len(exc),len(shapes),smooth,cnt)
    for d in range(3,100,2):
        k=d*d-1
        x,y=0,1
        U=[]
        for _ in range(129):
            U.append(fmpz(x))
            x,y=y,k*y-x
        for i in range(1,129,2):
            for j in range(1,129,2):
                assert U[i].jacobi(U[j])==fmpz(i).jacobi(fmpz(j))
    for t in range(2,402,2):
        H,N,T=setup(t)
        fac=fmpz(N).factor()
        divisors=[1]
        for p,e in fac:
            divisors=[x*int(p)**j for x in divisors for j in range(e+1)]
        assert not any(x%H==1 and 1<x<N for x in divisors)
    print('独立方向与符号通过')
    for j in range(7):
        row=[]
        for i in range(0,32,2):
            t=next(t for t in range(2,225,2) if t%32==i and t%7==j)
            H,N,T=setup(t)
            s=0
            for p,e in fmpz(N).factor():
                assert p.is_prime()
                p=int(p)
                assert p%24==1
                s+=e*next(h for h in range(24) if pow(T,h,p)==pow(7,(p-1)//24,p))
            row.append(s%24)
            if H**2%7==4:assert gcd(s,24)==1 and s%3==1
        print('模七',j,row)
if __name__=='__main__':run()
