"""按固定同余寻找三迹候选，保存下一批游标。概率筛只产生候选。"""
from flint import fmpz_mod_poly_ctx,fmpz
from pathlib import Path
from sys import argv

root = Path('checkpoints')
forms = [(1,1),(-1,1),(1,-1),(-1,-1)]


def values(s,A=0):
    hs = [s*s+i*s+j for i,j in forms]
    g,b = hs[0]*hs[1],hs[2]*hs[3]
    return hs,2*(s*s-3)*g-1+A*g*b


def start(h):
    return next(k for k in range(1,3571,2) if (k<<h)%1785==6)


def sieve(h,A):
    off = start(h)
    for p in range(11,18000,2):
        if p==17 or not fmpz(p).is_prime():
            continue
        s = fmpz_mod_poly_ctx(p)([0,1])
        hs,n = values(s,A)
        v = pow(3570<<h,-1,p)
        for r in {int(x) for f in hs+[n] for x,_ in f.roots()}:
            yield p,(r-(off<<h))*v%p


def save(file,value):
    tmp = file.with_suffix('.new')
    tmp.write_text(str(value))
    tmp.replace(file)


def search(h,A,steps):
    file = root/f'valid-{h}-{A}'
    pos = int(file.read_text()) if file.exists() else -1
    off = start(h)
    if pos>=0:
        hs,n = values((off+3570*pos)<<h,A)
        assert all(fmpz(x).is_probable_prime() for x in hs+[n])
        print('resume',h,A,pos)
        return
    low = -pos-1
    block = 1<<20
    bad = list(sieve(h,A))
    for _ in range(steps):
        pool = bytearray([1])*block
        for p,k in bad:
            j = (k-low)%p
            pool[j::p] = bytes(len(pool[j::p]))
        j = pool.find(1)
        while j>=0:
            K = off+3570*(low+j)
            assert (1<<h)>16*K*K
            hs,n = values(K<<h,A)
            if all(fmpz(x).is_probable_prime() for x in hs+[n]):
                save(file,low+j)
                print('found',h,A,K,low+j,n.bit_length())
                return
            j = pool.find(1,j+1)
        low += block
        save(file,-low-1)
        print('next',h,A,low)


if __name__=='__main__':
    search(*map(int,argv[1:]))
