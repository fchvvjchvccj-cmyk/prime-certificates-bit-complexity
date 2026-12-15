"""重新核验直接证书、错误分支、局部重数、伴随迹和辅助证书。"""
from math import gcd
from sys import argv
from twin_race import source, base
from recover_trace import D, aux, grid
from recover_checks import jacobi
from cubic_gate import prime_small
from cubic_recover import factors
import json


def direct(n,F,r,t):
    m = 2*r-1
    x = D(t,F//4,n)
    y = D(x,m,n)
    z = D(y,2*m+1,n)
    P = ((y*y-2)**2+x*x-4)%n
    assert P==D(x,2*m-1,n)*D(x,2*m+1,n)%n
    return (z+x)%n==0 and gcd(P,n)==1


def short(n,F,r,t):
    x = D(t,F//4,n)
    return (D(x,2*r-1,n)+x)%n==0 and gcd(x,n)==1


def companion(t,m,n):
    # 返回 m 和 m−1 的两项。最后一位为一，保留终点父结点。
    a,b = 2,t%n
    for digit in bin(m)[2:-1]:
        c = (a*b-t)%n
        a,b = ((a*a-2)%n,c) if digit=='0' else (c,(b*b-2)%n)
    return (a*b-t)%n,(a*a-2)%n


def validate(size):
    n,F,r = source(size)
    assert 4<=F and F&(F-1)==0 and r>=F and r%2 and n+1==F*r*(4*r-3)
    (_,z),(u,rec) = json.loads((base/f'proof-{size}.json').read_text())
    assert 0<z<r
    p = 3 if size==962 else 2
    h = p
    while h**10<r**3:
        h *= p
    assert (r-1)%h==0 and gcd(r,p)==1 and grid(r,h)
    def good(z):
        return aux(r,h,z)[0] if p==3 else pow(z,h//2,r)==r-1
    assert good(z) and not good(1)
    t = (-u*u-2)%n
    assert direct(n,F,r,t)
    for name,w,*_ in rec:
        assert 0<=w<n
        if name in ('C','Efull'):
            assert direct(n,F,r,w)
        elif name in ('A','B'):
            y = D(w,1 if name=='A' else F//4,n)
            assert D(y,r,n)==0 and gcd(y,n)==1
        else:
            assert short(n,F,r,w)
    m,S = 2*r-1,4*r-3
    x = D(t,F//4,n)
    y,b = companion(x,m,n)
    v = (y*b-x)%n
    Z,d = companion(y,2*m+1,n)
    assert v==(Z-d*y)%n==D(x,S,n)
    assert short(n,4,r,v) and gcd(v,n)==1
    assert not direct(n,F,r,2) and not short(n,F,r,2)
    print('proof and companions',size,'checked',len(rec),'lower gate', (r-1)%(F//2)==0,flush=True)


def cases():
    primes = comps = reps = shared = 0
    for F in (4,8,16,32):
        for r in range(3,33,2):
            if not prime_small(r):
                continue
            m,S = 2*r-1,4*r-3
            C = r*S
            n = F*C-1
            if n>14000:
                continue
            good = prime_small(n)
            if not good:
                comps += 1
                reps += int(max(factors(n).values())>1)
            else:
                primes += 1
                shared += int(C%(r*r)==0)
            success = seeds = 0
            for t in range(n):
                x = D(t,F//4,n)
                pass1 = direct(n,F,r,t)
                pass2 = short(n,F,r,t)
                if not good:
                    assert not pass1 and not pass2
                    continue
                success += pass1
                assert pass1==short(n,F,r,D(t,S,n))
                if pass1:
                    y = D(x,m,n)
                    assert (D(x,S,n)+D(y,S,n))%n==0
                u = t
                if direct(n,F,r,(-u*u-2)%n):
                    assert jacobi(u*u+4,n)==-1
                    seeds += 1
            if good:
                assert 2*success==seeds==F*S*(r-1)//2
    assert reps and shared
    # 七模数上可让全部因子都走差支，故完整二部不可改小。
    assert short(7,4,3,3) and 7%12 not in (1,11)
    # 无单位保护，零迹通过合成数直接等式。
    assert 339==4*5*17-1 and D(D(0,9,339),19,339)==0 and not direct(339,4,5,0)
    # 混合方向。满足普通的局部双迹，但不能对每个素因子给目标方向。
    found = False
    for n in range(11,2000,12):
        if n%8!=3 or prime_small(n):
            continue
        for t in range(1,n):
            if short(n,4,3,t) and any(p%12 not in (1,11) for p in factors(n)):
                print('mixed',n,t,sorted(factors(n)))
                found = True
                break
        if found:
            break
    assert found
    print('small',primes,comps,reps,shared)


if __name__=='__main__':
    cases()
    for size in map(int,argv[1:]):
        validate(size)
