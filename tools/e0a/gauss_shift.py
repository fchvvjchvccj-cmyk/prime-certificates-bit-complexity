"""单字平移筛。长度取渐近公式与有限口径中较短者，优先测试低编号平移。"""
from random import Random
from sys import argv
from flint import fmpz
from gauss_seed import source, field, mod, point, trace, D, lengths


def shift(i,j,t,d):
    p = field(t)
    out = 0
    for k in range(d):
        out |= ((j.bit_count()&1)<<k)
        # j 依次乘 i。取系数和作为非零二元线性泛函。
        w = 0
        for u in range(t):
            if (i>>u)&1:
                w ^= j<<u
        j = mod(w,p)
    return out


def available(g):
    l = (g-1).bit_length()
    s = (l-1).bit_length()
    return min(lengths(g)[1],2*((3*l+12*s+1)//2))


def select(x,d):
    t = (d*d-1).bit_length()
    q = 2**t
    assert 0<=x<2**d
    for k in range(q*q):
        i,j = k%q,k//q
        a,b = point(x^shift(i,j^1,t,d),d//2)
        u = a*a+b*b
        if 2<u<2**d and fmpz(u).is_prime():
            return a,b,k+1
    return 0,0,q*q


def trial(size,trials):
    n,F,r = source(size)
    d = available(n.bit_length())
    ran = Random(3749981+size)
    ok = used = misses = 0
    for _ in range(trials):
        a,b,k = select(ran.getrandbits(d),d)
        used += k
        if not a*b:
            misses += 1
        elif D(trace(n,a,b),F*(4*r-3),n)!=2:
            ok += 1
    print('single',size,d,trials,ok,misses,used,flush=True)


if __name__=='__main__':
    for item in argv[2:]:
        trial(int(item),int(argv[1]))
