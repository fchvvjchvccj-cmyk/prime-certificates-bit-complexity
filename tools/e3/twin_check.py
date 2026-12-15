"""独立朴素 Jacobi 对照与轨道枚举。"""
from math import gcd
from random import Random
from twin_machine import Tape

def jac(x,y):
    sign = 1
    x %= y
    while x:
        while not x%2:
            x //= 2
            sign *= -1 if y%8 in (3,5) else 1
        if x%4 == y%4 == 3:
            sign *= -1
        x,y = y%x,x
    return sign if y==1 else 0

def check(n,x,k):
    t = Tape(n,x,k)
    R = 1 << (k*t.N)
    try:
        z = t.accept()
        assert z == (x<n and gcd(x,n)==1 and jac(x*x*pow(R,-1,n)+4,n)==-1)
        assert t.scans <= 11*t.N+6
        if z:
            assert t.symbols(True,1)==(gcd(x*x*pow(R,-1,n)+1,n) in (1,n))
            assert t.scans<=15*t.N+8
        return t.scans,t.ambiguities
    except Exception:
        print('异常',n.bit_length(),k,n%65536,x%65536,t.scans,t.ambiguities,flush=True)
        raise

if __name__ == '__main__':
    rng = Random(13373)
    count = close = 0
    for n in range(3,128,2):
        for x in range(1<<n.bit_length()):
            _,h = check(n,x,8)
            count += 1
            close += h
    for k in (8,9,12,16,32):
        for _ in range(400):
            b = rng.randrange(4,25*k)
            n = rng.getrandbits(b) | 1 | (1<<(b-1))
            for x in (n-2,n-1,rng.getrandbits(b),1):
                _,h = check(n,x,k)
                count += 1
                close += h
    print('入口对照',count,'半差',close,flush=True)
    for k in (16384,):
        for b in (16382,16383,16384,16385,32767,32768,49151):
            n = (1<<b)-1
            print('整宽边界',k,b,check(n,n-2,k),flush=True)
