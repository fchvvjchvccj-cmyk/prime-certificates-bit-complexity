"""用二次代数的原始乘法独立核查计数，不以推导出的阶条件代替验算。"""
from math import gcd, prod, isqrt
from itertools import combinations
from fractions import Fraction
from twin_check import jac

def prime(n):
    return n>1 and all(n%i for i in range(2,isqrt(n)+1))

def power(D,n,k):
    def mul(a,b):
        u,v = a
        x,y = b
        return ((u*x-v*y*D)%n,(u*y+v*x+v*y*D)%n)
    x = (1,0)
    t = (0,1)
    while k:
        if k%2:
            x = mul(x,t)
        t = mul(t,t)
        k //= 2
    return x

def actual(n,x):
    D = (x*x+4)%n
    return gcd(x,n)==1 and jac(D,n)==-1 and power(D,n,n)==(D,n-1)

def v2(x):
    return (x&-x).bit_length()-1

def counts(n,ps):
    hs = [gcd(p+1,(n-p)//(p-1)) for p in ps]
    loc = [h//2-int(p%4==1) if v2(h)==v2(p+1) else 0 for p,h in zip(ps,hs)]
    return hs,loc,prod(loc)*(len(ps)%2)

def local(n,p,x):
    D = (x*x+4)%p
    return jac(D,p)==-1 and power(D,p,n)==(D,p-1)

def crt(ps,z):
    n = prod(ps)
    return sum(x*(n//p)*pow(n//p,-1,p) for x,p in zip(z,ps))%n

def verify_primes():
    cases = 0
    for p in range(3,400,2):
        if not prime(p):
            continue
        xs = [x for x in range(p) if jac(x*x+4,p)==-1]
        N = (p-jac(-1,p))//2
        assert len(xs)==N
        for x in xs:
            D = (x*x+4)%p
            assert power(D,p,p)==(D,p-1)
            assert power(D,p,(p*p-1)//2)==(p-1,0)
        qs = [r for r in range(3,p+2,2) if prime(r) and (p*p-1)%r==0]
        tests = {r:{x for x in xs if power(x*x+4,p,(p*p-1)//r)!=(1,0)} for r in qs}
        for k in range(1,len(qs)+1):
            for S in combinations(qs,k):
                size = len(set.intersection(*(tests[q] for q in S)))
                rate = prod(Fraction(q-1,q) for q in S)
                assert (size-N*rate)**2 <= (2**k-prod(Fraction(q+1,q) for q in S))**2*p
                if all((p+1)%q==0 for q in S):
                    assert 2*size==(p+1)*rate
                cases += 1
    print('联合计数',cases)

def mixed():
    # 共同系数 220528，三个乘数分别为 1、31、211。
    ps = [220529,6836369,46531409]
    n = prod(ps)
    assert all(prime(p) and (n-1)%(p-1)==0 for p in ps)
    hs,loc,num = counts(n,ps)
    assert hs==[30]*3 and loc==[14]*3 and num==2744
    a,b = [100027,190887,9010658],[59175,46284,3042959]
    for i,p in enumerate(ps):
        assert (a[i]**2+1)%p==0
        t = b[i]**2+2
        assert (t*t-t-1)%p==0
    from itertools import product
    from twin_machine import Tape
    for mask in product([0,1],repeat=3):
        x = crt(ps,[(a,b)[m][i] for i,m in enumerate(mask)])
        d = gcd(x*x+1,n)
        assert actual(n,x) and d==prod(p for p,m in zip(ps,mask) if m==0)
        # 同一普通参数转为整宽物理种子，再从装帧状态开始模拟。
        k = 16384
        X = x*pow(2,k//2,n)%n
        run = Tape(n,X,k)
        assert run.N==1 and run.accept()
        assert run.symbols(True,1)==(d==1 or d==n)
        print('精确存活',n,hs,loc,num,x,d,X,run.scans)

def check():
    verify_primes()
    assert jac(5,33)==-1 and jac(5,3)==-1 and jac(5,11)==1 and not actual(33,1)
    for ps in ([3,11,17],[7,13,19],[5,13,17,29],[5,17,29],[3,5,17,257]):
        n=prod(ps)
        if any((n-1)%(p-1) for p in ps):
            continue
        hs,loc,num = counts(n,ps)
        assert [sum(local(n,p,x) for x in range(1,p)) for p in ps]==loc
        assert sum(actual(n,x) for x in range(n))==num
        print('全枚举',n,hs,loc,num)
    mixed()
    for ps in ([97,673,8161],):
        print('旧例',ps,counts(prod(ps),ps))
if __name__=='__main__':
    check()
