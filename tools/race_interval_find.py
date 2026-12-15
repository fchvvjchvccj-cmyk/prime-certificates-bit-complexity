"""只用于云端造例。证明端只读 n。"""
from race_interval import *
from pathlib import Path
from flint import fmpz
import sys

def makecase(h):
    H,w,z,R=params(h)
    def picks(large):
        step=2*H*z if large else H
        for i in range(1,w+1,2):
            p=1+i*step
            if large and not H**3//3<p<2*H**3:continue
            if not fmpz(p).is_probable_prime():continue
            if pow(5,R*H//(1 if large else 2),p)==p-1:yield p
    A=next(picks(True),0)
    g=picks(False)
    p=next(g,0);q=next(g,0)
    if not A or not p or not q:return
    for scale in (6,2,30):
        step=scale*A*p*q
        low=ceildiv(1<<(10*h-1),step)
        for u in range(low|1,(low|1)+12000,2):
            n=step*u+1
            if n%8!=3:continue
            if not fmpz(n).is_probable_prime():continue
            if n.bit_length()!=10*h or not (v:=front(n)):continue
            if v[:2]!=(A,p*q) or v[3][1]<1:continue
            if not make(n):continue
            print(h,n.bit_length(),v[3],flush=True)
            Path(f"../checkpoints/n{h}").write_text(str(n))
            return True

if __name__=="__main__":
    for s in sys.argv[1:]:
        a,b=map(int,s.split('-'))
        for i in range(a,b+1):
            if makecase(i):break
        else:print("miss",a,b)
