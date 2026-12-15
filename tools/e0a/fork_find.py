"""寻找给定位宽的三素候选。只筛选，确定性判素另行执行。"""
from pathlib import Path
from sys import argv
from flint import fmpz
from math import isqrt

root = Path("checkpoints")


def start(g):
    h = g//2-4-36
    K = next(x for x in range(2**36+1,2**36+211,2)
             if x%3==0 and x*pow(2,h,5)%5==3 and x*pow(2,h,7)%7==2)
    return h,K


def instance(g,j):
    h,x = start(g)
    K = x+210*j
    t = K<<h
    n = 32*(t+1)*(4*t+1)-1
    assert n.bit_length()==g and t%5==3 and t%7==2 and t%3==0 and K%2
    return K,h,t,n


def sieve(g):
    h,x = start(g)
    for p in range(11,60000,2):
        if not fmpz(p).is_prime():
            continue
        roots = {1,p-1}
        disc = 9728%p
        if pow(disc,(p-1)//2,p)!=p-1:
            z = int(fmpz(disc).sqrtmod(p))
            roots.update(((-160+b)*pow(256,-1,p))%p for b in (z,-z))
        for t in roots:
            assert (t*t-1)*(128*t*t+160*t+31)%p==0
            yield p,((t*pow(2,-h,p)-x)*pow(210,-1,p))%p


def save(path,val):
    tmp = path.with_suffix('.new')
    tmp.write_text(str(val))
    tmp.replace(path)


def search(g,limit):
    path = root/f'index-{g}'
    if path.exists():
        j = int(path.read_text())
        if j>=0:
            K,h,t,n = instance(g,j)
            assert all(fmpz(v).is_probable_prime() for v in (t-1,t+1,n))
            print('resumed',g,j,h,K)
            return
        low = -j-1
    else:
        low = 0
    bans = list(sieve(g))
    batch = 2**18
    for _ in range(limit):
        alive = bytearray([1])*batch
        for p,k in bans:
            s = (k-low)%p
            alive[s::p] = bytes(len(alive[s::p]))
        for i,ok in enumerate(alive):
            if ok:
                K,h,t,n = instance(g,low+i)
                if all(fmpz(v).is_probable_prime() for v in (t-1,t+1,n)):
                    save(path,low+i)
                    print('found',g,low+i,h,K,flush=True)
                    return
        low += batch
        save(path,-low-1)
        print('saved',g,low,flush=True)


if __name__=='__main__':
    for size in argv[2:]:
        search(int(size),int(argv[1]))
