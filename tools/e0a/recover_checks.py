"""独立小例和失败路径。按模数位宽记录完整仿射乘法循环的双栈主体费用。"""
from math import gcd
from fractions import Fraction as Q
from recover_trace import issue, chain, binary, inputs, semi, D, power, grid
from hidden_select import small
from cubic_gate import prime_small
from cubic_recover import factors


def jacobi(x,n):
    assert n>0 and n%2
    x %= n
    s = 1
    while x:
        while x%2==0:
            x //= 2
            if n%8 in (3,5):
                s = -s
        if x%4==3 and n%4==3:
            s = -s
        x,n = n%x,x
    return s if n==1 else 0


def local():
    repeated = tested = 0
    for n in range(7,800,4):
        F = (n+1)&(-n-1)
        C = (n+1)//F
        for r in factors(C):
            for s in range(2,F.bit_length()):
                f = 1<<s
                for t in range(n):
                    x = D(t,f//4,n)
                    if D(x,r,n)==0 and gcd(x,n)==1:
                        assert all(p%(f*r) in (1,f*r-1) for p in factors(n))
                        if not prime_small(n):
                            assert any(1<d<n and n%d==0 and d%(f*r)==1 for d in range(2,n))
                if prime_small(n):
                    ok = 0
                    for u in range(n):
                        passed = issue(n,C,F,r,f,u,chain)[-1]
                        if passed:
                            assert jacobi(u*u+4,n)==-1
                        ok += passed
                    assert ok*2*r==(n+1)*(r-1)
                    tested += 1
                    repeated += int(C%(r*r)==0)
    print('prime counts',tested,'repeated r',repeated)
    assert repeated
    n = 29*83
    t = next(t for t in range(n) if gcd(t,n)==1 and D(t,7,n)==0)
    assert all(p%56 not in (1,55) for p in (29,83))
    print('double fails',n,t)
    for n in range(3,32,2):
        for t in range(n):
            for m in range(1,260,2):
                assert chain(t,m,n)[0]==binary(t,m,n)[0]==D(t,m,n)
    # r 未证素时，短式能以 r 的真因子通过。
    assert any(gcd(x,83)==1 and D(x,7,83)==0 and D(x,49,83)==0 for x in range(83))
    for c,h in [(49,3),(343,3),(91,3),(247,3),(25,3),(51319,9)]:
        small(c,h)


def kernel(m,ell,block=64):
    # 预置二十四轨，逐位模乘每位一次固定仿射更新，首尾各补一次初始化及归位。
    return m*2*((ell+2+block-1)//block)*(4*25*(ell+4)+4)


def ledger():
    n,C,F,H = inputs()
    r = semi(C,H)[0]
    p = C//r
    g,b,l = n.bit_length(),C.bit_length(),r.bit_length()
    A = 1
    while A**10<r**3:
        A *= 2
    assert (r-1)%A==0 and grid(r,A)
    a = next(a for a in range(2,100) if jacobi(a,r)==-1)
    z,proj = power(a,(r-1)//A,r)
    aux = A.bit_length()-2
    assert pow(z,A//2,r)==r-1
    u = next(u for u in range(n) if jacobi(u*u+4,n)==-1)
    x,projT,val,ok = issue(n,C,F,r,4,u,chain)
    assert ok and chain(x,r,n)[0]==0 and gcd(x,n)==1 and grid(n,4*r)
    print('extra',a,u,A.bit_length()-1,proj,aux,projT,val)
    for name,R,s,y,pro,check,prob,pre,rate,ps,pt in [
            ('A',C,(p-1)*(r-1),b,743,215,Q(4,9),Q(1),Q(F*(C-1),2*n),1,1727),
            ('A-chain',C,(p-1)*(r-1),b,743,215,Q(4,9),Q(1),Q(F*(C-1),2*n),1,1526),
            ('B/C',r,r-1,l,311,145,Q(2,3),Q(1),Q((n+1)*(r-1),2*r*n),962,766),
            ('B/C-chain',r,r-1,l,311,145,Q(2,3),Q(1),Q((n+1)*(r-1),2*r*n),859,654),
            ('D',r,r-1,l,311,145,Q(2,3),Q(1),Q((n+1)*(r-1),2*r*n),964,766),
            ('extra',r,r-1,l,proj,aux,Q(1,2),Q(1,2),Q((n+1)*(r-1),2*r*n),projT,val)]:
        for sieve in (False,True):
            tracepre = Q(n+1,2*n) if sieve else Q(1)
            qz = Q(s,2**y)*prob
            qt = Q(n,2**g)*rate
            qa = pre/prob/qt
            qn = tracepre/rate
            square = 1/rate
            ka = qa*kernel(pro+check,y)
            kn = qn*kernel(ps+pt-1,g)+square*kernel(1,g)
            kv = kernel(check,y)+kernel(pt,g)
            print(name,'sieve',sieve,'gen mul',float(qa*(pro+check)+qn*(ps+pt-1)+square),
                  'gen body',round(ka+kn),'ver body',kv,'sum body',round(ka+kn+kv),
                  'coins',float((y+g*qz)/(qz*qt)),'jacobi',float(square if sieve else 0))


if __name__=='__main__':
    local()
    ledger()
