"""小范围穷举、坏消去与辅助旋转的独立回归。"""
from math import gcd
from flint import fmpz
from gauss_seed import point, D, trace, transform
from gauss_pay import prefix, ordinary, run, tw
from recover_checks import jacobi


def regression():
    # 等号时有真正的恶意迹。投到模 569 的阶十九，另一个分量恒为二。
    n = 22191
    assert n==16*19*73-1==39*569 and fmpz(569).is_prime() and 569%19==18
    t = next(t for t in range(41,n,39) if D(t,19,n)==2)
    assert t!=2 and gcd(t-2,n)==39
    print('boundary',n,t)
    assert D(5,3,9)==2 and 5%3==2
    assert 8839==8*17*65-1 and fmpz(8839).is_prime()
    assert D(trace(8839,2,1),8*65,8839)==2
    for j in range(1,64):
        assert len({transform(v,j,12) for v in range(2**12)})==2**12
    for m in range(5,200,2):
        for a,b in ((1,2),(4,7),(21,37)):
            U,V = 2*(a*a-b*b),a*a+b*b
            p = 2**127-1
            y = prefix(U,V,p,m,V.bit_length())[0]
            assert y==run(trace(p,a,b),ordinary(m),p)
    print('regression ok')


def exhaustive():
    prime = comp = repeated = mixed = rot = 0
    for r in range(3,40,2):
        if not fmpz(r).is_prime():
            continue
        for F in range(2,2*r,2):
            n = F*r*(4*r-3)-1
            if 5*F>=4*r+4 or n>24000:
                continue
            ok = bool(fmpz(n).is_prime())
            primes = [p for p,_ in fmpz(n).factor()]
            prime += ok
            comp += not ok
            repeated += any(n%(int(p)**2)==0 for p in primes)
            for x in range(n):
                if x!=2 and D(x,r,n)==2:
                    assert ok
                if x and D(x,r,n)==0:
                    assert ok
            if ok and n%4==3:
                K = F*(4*r-3)//2
                for a in range(10):
                    for b in range(10):
                        if not (a or b):
                            continue
                        z = trace(n,a,b)
                        X = D(z,2*K,n)
                        if not a*b:
                            assert X==2
                            continue
                        A = ((a*a+b*b)*D(z,K+1,n)-(a*a-b*b)*D(z,K,n))*pow(2*a*b,-1,n)%n
                        assert D(A,r,n)==0 and (X!=2)==(A!=0) and D(A,2*r-1,n)==-A%n
                        rot += 1
                        if jacobi(5,n)==-1:
                            u,v = tw(a,b,2)
                            assert jacobi(u*u+v*v,n)==-1
                            assert D(D(trace(n,u,v),K//2,n),r,n)==0
    for n in range(3,301,2):
        p = [int(q) for q,_ in fmpz(n).factor()]
        for j in range(1,23):
            if gcd(j,n)!=1:
                continue
            for x in range(n):
                if x!=2 and D(x,j,n)==2:
                    assert any((x-2)%q for q in p)
                    mixed += gcd(x-2,n)!=1
    assert repeated and mixed
    print('prime composite repeated mixed rotation',prime,comp,repeated,mixed,rot)


if __name__=='__main__':
    regression()
    exhaustive()
