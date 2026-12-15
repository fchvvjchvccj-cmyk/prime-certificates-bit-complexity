"""固定同余搜索。概率筛只选候选，素性由独立的迹及二部证书核对。"""
from math import gcd
from pathlib import Path
from sys import argv
from flint import fmpz

base = Path("checkpoints/twin")
base.mkdir(exist_ok=True)


def params(l):
    j = (31*l+99)//100
    a = 42*l//159
    b = 16*l//233
    v = 2**(j+1)
    w = 3**a
    u = 5**b
    x = w*pow(w,-1,v)
    x += v*w*(((-1-2*x)*pow(2*v*w,-1,u))%u)
    mod = v*w*u
    first = 2**(l-1)+(x-2**(l-1))%mod
    assert x%v == 1 and x%w == 0 and (2*x+1)%u == 0
    return j,a,b,first,mod


def search(l):
    j,a,b,m0,step = params(l)
    # 先筛掉小模数禁类，避免大量大整数乘法。
    primes = [p for p in range(7,2000,2) if fmpz(p).is_prime()]
    banned = []
    for p in primes:
        bad = []
        for k in range(p):
            m = (m0+k*step)%p
            if (m+1)%p == 0 or (16*(m+1)*(2*m-1)-1)%p == 0:
                bad.append(k)
        assert len(bad)<p
        banned.append((p,bad))
    end = ((1<<l)-1-m0)//step+1
    tag = base/f'crt-{l}.txt'
    if tag.exists():
        k = int(tag.read_text())
        if k>=0:
            assert k<end
            m = m0+k*step
            r = (m+1)//2
            assert fmpz(r).is_probable_prime() and fmpz(32*r*(2*m-1)-1).is_probable_prime()
            print('candidate',l,j,a,b,k,flush=True)
            return
        start = -k-1
    else:
        start = 0
    for low in range(start,end,8192):
        live = bytearray([1])*min(8192,end-low)
        for p,bad in banned:
            for h in bad:
                i = (h-low)%p
                live[i::p] = bytes(len(live[i::p]))
        for i,x in enumerate(live):
            if not x:
                continue
            k = low+i
            m = m0+k*step
            r = (m+1)//2
            if fmpz(r).is_probable_prime() and fmpz(32*r*(2*m-1)-1).is_probable_prime():
                tag.with_suffix('.tmp').write_text(str(k))
                tag.with_suffix('.tmp').replace(tag)
                print('candidate',l,j,a,b,k,flush=True)
                return
        tag.with_suffix('.tmp').write_text(str(-low-len(live)-1))
        tag.with_suffix('.tmp').replace(tag)
    raise ValueError("区间耗尽")


if __name__=='__main__':
    for v in argv[1:]:
        search(int(v))
