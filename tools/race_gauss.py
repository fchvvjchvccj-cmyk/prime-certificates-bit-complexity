"""第 25 轮。固定表生成、独立分圆验算与双差检验。仅在云端运行。"""
from math import gcd, isqrt
from race_gauss_fixed import (read, Y0, add, scale, red, shape, short, pair, finish,
    candidates, accept, produce, deterministic, scalar)
from collections import Counter

AUX = (29,43,71)
ONE = (1,0,0,0,0,0)
ZERO = (0,)*6

def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))

def logs(l):
    for g in range(2,l):
        table = {pow(g,i,l):i for i in range(l-1)}
        if len(table)==l-1:
            print("generator",l,g)
            return table

LOG = {l:logs(l) for l in AUX}

def mul(a,b,p=0):
    t = [0]*7
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            t[(i+j)%7] += x*y
    return red(tuple(x-t[6] for x in t[:6]),p)

def power(a,e,p=0):
    v = ONE
    while e:
        if e&1:
            v = mul(v,a,p)
        a,e = mul(a,a,p),e//2
    return v

def z(e):
    return power((0,1,0,0,0,0),e%7)

def sig(a,e=-1):
    t = ZERO
    for j,c in enumerate(a):
        t = add(t,scale(c,z(j*e)))
    return t

def chi(l,n):
    return LOG[l][n%l]%7

def leg(l,n):
    return (-1)**(LOG[l][n%l]+(n//2)*(l//2))

def jac(l):
    a = ONE
    for r in range(1,6):
        j = ZERO
        for x in range(2,l):
            j = add(j,z(chi(l,x)+r*chi(l,1-x)))
        assert mul(j,sig(j))==scale(l,ONE)
        a = mul(a,j)
    assert mul(a,sig(a))==scale(l**5,ONE)
    # 独立直接计算七次 Gauss 和幂，在长度 l 的循环卷积后消去常向量。
    u = [ZERO]+[z(chi(l,x)) for x in range(1,l)]
    f = u
    for _ in range(6):
        h = [ZERO]*l
        for i,b in enumerate(f):
            for j,c in enumerate(u):
                h[(i+j)%l] = add(h[(i+j)%l],mul(b,c))
        f = h
    assert len(set(f[1:]))==1 and f[0]==add(f[1],scale(l,a))
    print("A",l,a)
    return mul(a,a)

U = {l:jac(l) for l in AUX}
T = add(z(1),z(-1))
T2 = mul(T,T)

def embed(t):
    a,b,c = t
    return add(scale(a,ONE),add(scale(b,T),scale(c,T2)))

def trace(v):
    a = add(v,sig(v))
    b,c = -a[3],a[2]-a[3]
    t = (a[0]+b-2*c,b,c)
    assert embed(t)==a
    return t

def base(i,j):
    v = mul(power(U[i],2),power(U[j],7))
    h = i**10*j**35
    a = trace(v)
    g = gcd(h,*a)
    assert Y0[i,j]==tuple(x//g for x in a)+(h//g,)
    print("Y0",i,j,tuple(x//g for x in a),h//g)
    return v,h

TAB = {(i,j):base(i,j) for i in AUX for j in AUX}

def select(n):
    return [(i,j) for i,j in TAB if n%i and n%j and chi(i,n) and leg(j,n)==-1]

def get(v,h,n):
    assert gcd(h,n)==1
    return red(scale(pow(h,-1,n),v),n)

def verify(n,i,j):
    a,b,m = shape(n)
    d = a*b//14
    v = get(*TAB[i,j],n)
    y0 = read(i,j,n)
    assert y0==red(trace(v),n)
    y,_ = pair(y0,m,n)
    t = scale(-1,z(2*chi(i,n)))
    target = red(trace(t),n)
    c = short(y,a,b,n)
    p,r = pair(y0,d*m,n)
    assert c==p and red(trace(power(v,d*m,n)),n)==c
    hit = c==target
    oriented = hit and r==red(trace(mul(v,t,n)),n)
    if prime(n):
        assert oriented and power(v,d*m,n)==red(t,n)
        u = power(v,m,n)
        assert power(u,a*b,n)==ONE
        for h in (2,7):
            assert mul(add(power(u,a*b//h,n),scale(-1,ONE)),ONE,n)!=ZERO
        assert power(u,a*b//2,n)==red(scale(-1,ONE),n)
        assert power(u,a*b//7,n)==red(mul(t,t),n)
    return hit,oriented,y

def local(q):
    e = 1 if q%7 in (1,2,4) else -1
    for l in AUX:
        if l==q:
            continue
        v = get(U[l],l**5,q)
        assert power(v,(q**3-e)//14,q)==red(scale(leg(l,q),z(-3*e*chi(l,q))),q)
        if q%7==6:
            assert power(v,(q+1)//14,q)==red(scale(leg(l,q),z(chi(l,q))),q)

def divisors(n):
    for x in range(2,isqrt(n)+1):
        if n%x==0:
            yield x,n//x
            yield n//x,x

def possible(n):
    a,b,_ = shape(n)
    l = a*b
    return all(pow(x,3,l) in (1,l-1) for x,y in divisors(n))

def regression(limit):
    stats = Counter()
    for q in range(3,limit+1,2):
        if prime(q) and q!=7:
            local(q)
    for n in range(13,limit+1,14):
        a,b,m = shape(n)
        l = a*b
        ij = select(n)
        pr = prime(n)
        expect = pr and b==7 and (a<=4 or any(leg(l,n)==-1 for l in AUX))
        assert scalar(n)==expect
        stats["scalar",expect] += 1
        cert = produce(n)
        assert (cert is not None)==deterministic(n)==(pr and bool(ij))
        assert accept(n,cert)==(cert is not None)
        for bad in ((),(0,0),(-1,0,0),(0,0,n),(0,0,0,0)):
            assert not accept(n,bad)
        old = n%24==7
        stats['class',pr,old,bool(ij)] += 1
        for i,j in ij:
            hit,orient,y = verify(n,i,j)
            stats['hits',pr,hit,orient] += 1
            if hit:
                assert possible(n)
                if not pr:
                    print("composite terminal",n,i,j,orient)
        if not possible(n):
            continue
        real = set()
        for x,y in divisors(n):
            if pow(x,3,l)==1:
                assert pow(y,3,l)==l-1
                assert (y-x-n+1)%(2*a*a)==0
                if x%b==1:
                    assert (y-x-n+1)%(2*l*l)==0
                assert (y-x)%b in (1,b-2)
                real.add((x,y))
        assert bool(real)!=pr
        for lifted in (0,1,2):
            found,ct,roots = finish(n,lifted)
            assert real<=found and bool(found)==bool(real)
            if ij:
                stats['count',lifted,pr] += ct
                stats['roots',lifted,pr] += roots
        if not pr:
            stats['admissible composites'] += 1
    print(stats)
    for n in (3583,1567,139,97,1651,13201,14299,125,29,43,71):
        ij = select(n)
        print("example",n,shape(n),ij, (verify(n,*ij[0]),finish(n),finish(n,False)) if ij and n%14==13 else 'fallback')

if __name__=='__main__':
    import sys
    regression(int(sys.argv[1]))
