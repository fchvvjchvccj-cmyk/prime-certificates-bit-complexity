"""八次族独立分片筛选。只保存公开参数游标，确定性复核另做。"""
from sys import argv
from tri_search import fmpz,fmpz_mod_poly_ctx,root,start,save,values


def family(s):
    hs,_ = values(s)
    H = hs[0]
    return hs,H**4+H**2-1


def offsets(h):
    s0 = start(h)<<h
    for p in range(11,32000,2):
        if p==17 or not fmpz(p).is_prime():
            continue
        t = fmpz_mod_poly_ctx(p)([0,1])
        hs,n = family(t)
        a = pow(3570<<h,-1,p)
        for v in {int(x) for f in hs+[n] for x,_ in f.roots()}:
            yield p,(v-s0)*a%p


def hit(h,j):
    K = start(h)+3570*j
    assert (1<<h)>16*K*K
    s = K<<h
    hs,n = family(s)
    return K,n.bit_length(),all(fmpz(x).is_probable_prime() for x in hs+[n])


def search(h,limit):
    f = root/f'key-{h}'
    j = int(f.read_text()) if f.exists() else -1
    if j>=0:
        print('resume',h,j,*hit(h,j))
        return
    bad = list(offsets(h))
    low = -1-j
    for t in range(limit):
        step = min(1<<22,((1<<(h//2-2))-start(h))//3570-low)
        if step<=0:
            print('limit',h,low)
            return
        bits = bytearray([1])*step
        for p,v in bad:
            x = (v-low)%p
            bits[x::p] = bytes(len(bits[x::p]))
        j = bits.find(1)
        while j>=0:
            K,g,ok = hit(h,low+j)
            if ok:
                save(f,low+j)
                print('found',h,low+j,K,g)
                return
            j = bits.find(1,j+1)
        low += step
        save(f,-low-1)
        if t%16==0:
            print('saved',h,low)


if __name__=='__main__':
    search(*map(int,argv[1:]))
