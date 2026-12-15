"""按分块筛产生可复算的实例，不用候选的可能素性代替终检。"""
from flint import fmpz
from math import gcd,isqrt
from pathlib import Path
import sys

def seek(j,b,tag):
    P=1<<j
    start=((1<<(b-3))+P-1)//P
    start+=((4-start*P)*pow(P,-1,5))%5
    out=Path('checkpoints')/tag
    if out.exists():
        return int(out.read_text())
    primes=[]
    for q in range(3,24000,2):
        if q!=5 and all(q%d for d in range(3,isqrt(q)+1,2)):
            primes.append(q)
    steps=[]
    for q in primes:
        for a,c in [(4,1),(3,1),(24,7)]:
            if a%q:
                steps.append((q,(-(a*P*start+c)*pow(5*a*P,-1,q))%q))
    size=500000
    at=out.with_suffix('.index')
    base=int(at.read_text()) if at.exists() else 0
    while base<300000000:
        bits=bytearray(b'\1')*size
        for q,i in steps:
            l=(i-base)%q
            bits[l::q]=bytes((size-1-l)//q+1)
        i=bits.find(1)
        while i>=0:
            t=(start+5*(base+i))*P
            c,d,n=4*t+1,3*t+1,24*t+7
            if all(fmpz(k).is_probable_prime() for k in [c,d,n]):
                assert 2**768<=c and pow(5,2*t,c)==c-1 and pow(5,3*t//2,d)==d-1
                print('命中',tag,j,c.bit_length(),base+i,t,flush=True)
                tmp=out.with_suffix('.tmp')
                tmp.write_text(str(t))
                tmp.replace(out)
                return t
            i=bits.find(1,i+1)
        base+=size
        tmp=at.with_suffix('.tmp')
        tmp.write_text(str(base))
        tmp.replace(at)
        print('块',tag,base,flush=True)
    raise RuntimeError

if __name__=='__main__':
    seek(int(sys.argv[1]),769,sys.argv[2])
