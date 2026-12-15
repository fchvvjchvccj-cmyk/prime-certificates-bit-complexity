"""七次互反预筛。运算基底为 1 至 ζ⁵，补充律显式换到 ζ 至 ζ⁶。"""
from functools import lru_cache
from math import prod
from collections import Counter
from lucas_pi import ref

one = ref.ONE
z = ref.z
mul = ref.mul
add = ref.add
scale = ref.scale
sub = lambda a,b:add(a,scale(-1,b))
omega = sub(one,z(1))
eta = [add(z(i),z(-i)) for i in (1,2)]


def adj(a):
    b = one
    for j in range(2,7):
        b = mul(b,ref.sig(a,j))
    return b


def norm(a):
    return mul(a,adj(a))[0]


wbar = adj(omega)
units = [(i,j,mul(ref.power(eta[0],i),ref.power(eta[1],j))) for i in range(7) for j in range(7)]


def moments(a):
    t = [x-a[0] for x in a[1:]]+[-a[0]]
    return tuple(sum(x*j**k for j,x in enumerate(t,1)) for k in range(6))


@lru_cache(None)
def primary(key):
    b,c,*_ = moments(key)
    k = -c*pow(b,-1,7)%7
    t = mul(key,z(k))
    for i,j,u in units:
        _,r,s,_,w,_ = moments(mul(t,u))
        if not (r%7 or s%7 or w%7):
            return k,i,j,mul(z(k),u)
    raise AssertionError("无主伴随元")


def remainder(a,b,N,stats):
    v = mul(a,adj(b))
    q = [x//N for x in v]+[0]
    r = [x%N for x in v]+[0]
    order = sorted(range(7),key=r.__getitem__)
    # 候选共用二次项，差值只需线性比较。
    mu = offset = low = pick = 0
    for h,i in enumerate(order[:-1],1):
        offset += 2*(7*r[i]-sum(r))+6*N
        r[i] += N
        if offset<low:
            low,pick = offset,h
    for i in order[:pick]:
        q[i] -= 1
    u = tuple(x-q[6] for x in q[:6])
    stats["digits"] += max(abs(x).bit_length() for x in q)
    stats["steps"] += 1
    r = sub(a,mul(u,b))
    assert 27*norm(r)<=8*N
    return r


def seventh(v,n,stats=None):
    if stats is None:
        stats = Counter()
    if n<=1 or n%7==0:
        raise ValueError("分母不合法")
    a,b = sub(scale(v,one),z(1)),scale(n,one)
    ans = 0
    while True:
        N = norm(b)
        if N==1:
            return ans%7
        g = remainder(a,b,N,stats)
        if not any(g):
            return None
        j = 0
        while sum(g)%7==0:
            t = mul(g,wbar)
            assert all(x%7==0 for x in t)
            g = tuple(x//7 for x in t)
            j += 1
        stats["strip"] += j
        k,u,w,t = primary(tuple(x%7 for x in g))
        B,C,_,D,_,F = moments(b)
        assert C%7==0 and N%7==1
        h = pow(B,-1,7)
        ans += j*(4*((N+6)//7)-(C//7)*h)-k*((N-1)//7)
        ans -= (u*(F-2*D)+w*(3*D-3*F))*h
        a,b = b,mul(g,t)


def jac(a,b):
    sign = 1
    while b>1:
        a %= b
        if not a:
            return 0
        while a%2==0:
            a //= 2
            if b%8 in (3,5):
                sign = -sign
        if a%4==b%4==3:
            sign = -sign
        a,b = b,a
    return sign


def direct(v,p):
    # 仅用于素数端对照，六次环内直接提取终端。
    a = sub(scale(v,one),z(1))
    t = mul(a,ref.sig(a,-1),p)
    h = mul(ref.sig(t,2),ref.sig(t,4),p)
    u = ref.get(mul(mul(a,a,p),h,p),mul(t,h,p)[0],p)
    w = mul(ref.power(u,2,p),ref.sig(u,-4),p)
    w = ref.power(w,(p+1)//14,p)
    x = mul(w,ref.sig(w,-2),p)
    j = [ref.red(z(i),p) for i in range(7)].index(mul(x,x,p))
    d = mul(mul(w,ref.sig(w,2),p),ref.sig(w,4),p)
    neg = ref.power(d,7,p)==ref.red(scale(-1,one),p)
    return j,neg


if __name__=="__main__":
    for p in (13,41,83,97,139,293,503):
        stats = Counter()
        for v in range(p):
            a = seventh(v,p,stats)
            j,q = direct(v,p)
            assert 4*a%7==j and q==(jac(sum(v**i for i in range(7)),p)==-1),(v,p,a,j,q)
        print(p,stats,flush=True)
