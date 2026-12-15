"""高斯短字。分块有限域给成对独立的候选，首个合格范数只付一次长投影。"""
from functools import lru_cache
from fractions import Fraction as Q
from math import factorial,isqrt
from flint import fmpz
from random import Random
from sys import argv
from pathlib import Path
from twin_race import source
from recover_trace import D


def lengths(g):
    h = ((g**9-1).bit_length()+1)//2
    d = 16+2*(((g**9-1).bit_length()+3)//4)
    return h,d


def mod(x,p):
    while x.bit_length()>=p.bit_length():
        x ^= p<<(x.bit_length()-p.bit_length())
    return x


@lru_cache(None)
def field(b):
    # 若有真因子，必有一个次数不超过一半的首一因子。
    for p in range(2**b+1,2**(b+1),2):
        if all(mod(p,j) for j in range(2,2**(b//2+1))):
            return p
    raise ValueError


def transform(v,j,d):
    t = (d*d-1).bit_length()
    l = d//t
    assert l
    y = 0
    for m in [t]*(l-1)+[d-t*(l-1)]:
        block,v = v%(1<<m),v>>m
        z = 0
        for i in range(t):
            if (j>>i)&1:
                z ^= block<<i
        y = (y<<m)^mod(z,field(m))
    return y


def point(u,h):
    return u%(1<<h),u>>h


def choose(word,d):
    assert 0<=word<2**(2*d)
    u,v = point(word,d)
    for j in range(d*d):
        a,b = point(u^transform(v,j,d),d//2)
        p = a*a+b*b
        if 2<p<2**d and fmpz(p).is_prime():
            return (a,b),j+1
    return None,d*d


def bounds(n,r,d):
    g = n.bit_length()
    k = (g-1)//d
    M = (n+1)//r
    assert k and 2**(k*d)<n and (n+1)%r==0 and 2**d>=10**6
    v = M*factorial(k)
    # 用整根上取整并交叉检验，两个方向分开。
    l = int(fmpz(v).root(k))+1
    assert (l-1)**k<=v<l**k
    miss = Q(d-1,d*d+d-1)
    bad = Q(2*l*d*d,2**d)
    return k,l,miss,bad


def trace(n,a,b):
    return 2*(a*a-b*b)*pow(a*a+b*b,-1,n)%n


def run(key,rounds):
    n,F,r = source(key)
    g = n.bit_length()
    h,d = lengths(g)
    k,l,miss,bad = bounds(n,r,d)
    assert miss+bad<1
    rng = Random(20261214+key)
    print('bound',key,g,2*h,2*d,k,l,float(miss),float(bad),float(1-miss-bad),
          'long',float((1-miss)/(1-miss-bad)),'bits',float(2*d/(1-miss-bad)),flush=True)
    for advanced in (True,False):
        ok = tries = 0
        seed = None
        for _ in range(rounds):
            if advanced:
                pair,j = choose(rng.getrandbits(2*d),d)
                tries += j
            else:
                pair = point(rng.getrandbits(2*h),h)
            if pair and pair!=(0,0) and D(trace(n,*pair),(n+1)//r,n)!=2:
                ok += 1
                if seed is None:
                    seed = pair
        print('filter' if advanced else 'raw',ok,rounds,tries,flush=True)
        assert seed
        if advanced:
            path = Path(f'checkpoints/prime-{key}')
            data = ' '.join(map(str,seed))
            if path.exists():
                assert path.read_text()==data
            else:
                path.with_suffix('.tmp').write_text(data)
                path.with_suffix('.tmp').replace(path)


if __name__=='__main__':
    for item in argv[2:]:
        run(int(item),int(argv[1]))
