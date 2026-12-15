"""构造真正合成的 C。用 p=1+k 和 q=1+4k 控制五的二部，最终直接复核所有等式。"""
from math import isqrt
from pathlib import Path
from flint import fmpz

def search(j,b,tag,limit):
    out=Path('checkpoints')/tag
    if out.exists():
        return int(out.read_text())
    step=1<<(j+2)
    a=isqrt(1<<(b-3))//step+1
    a+=(2-a*step)*pow(step,-1,5)%5
    def pack(i):
        k=step*(a+5*i)
        p,q=k+1,4*k+1
        C=p*q
        return p,q,(3*C+1)//4,6*C+1
    polys=list(zip(pack(0),pack(1),pack(2)))
    steps=[]
    for r in range(3,1600,2):
        if r==5 or any(r%d==0 for d in range(3,isqrt(r)+1,2)):
            continue
        for c,y,z in polys:
            A=(z-2*y+c)//2%r
            B=(y-c-A)%r
            for v in range(r):
                if (A*v*v+B*v+c)%r==0:
                    steps.append((r,v))
    size=1000000
    at=out.with_suffix('.index')
    base=int(at.read_text()) if at.exists() else 0
    while base<limit:
        sieve=bytearray(b'\1')*size
        for r,v in steps:
            l=(v-base)%r
            sieve[l::r]=bytes((size-1-l)//r+1)
        i=sieve.find(1)
        while i>=0:
            p,q,D,n=pack(base+i)
            if fmpz(p).is_probable_prime() and fmpz(q).is_probable_prime():
                C=p*q
                t=(C-1)//4
                if pow(5,2*t,q)==q-1 and fmpz(D).is_probable_prime() and fmpz(n).is_probable_prime():
                    assert pow(5,2*t,C)==C-1 and pow(5,3*t//2,D)==D-1
                    assert t%5==4 and t%(2**j)==0
                    tmp=out.with_suffix('.tmp')
                    tmp.write_text(str(t))
                    tmp.replace(out)
                    print('命中',tag,base+i,C.bit_length(),p,q,t,flush=True)
                    return t
            i=sieve.find(1,i+1)
        base+=size
        tmp=out.with_suffix('.tmp')
        tmp.write_text(str(base))
        tmp.replace(at)
        if base%10000000==0:
            print('块',tag,base,flush=True)
    print('未命中',tag,base,flush=True)
if __name__=='__main__':
    search(8,48,'mixsmall',1000000)
    search(171,769,'mix',3200000000)
