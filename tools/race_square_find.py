"""造例器独立存放输入。公开参数之外，只会把 n 交给验证实验。"""
from race_square import *
from flint import fmpz
from pathlib import Path

def build(h,s,kind,ix,extra=False):
    m=1<<h
    a=3 if kind=='pow' else 5
    R=rr(h)
    primes={}
    for i in sorted(set(ix)):
        # 确保混合余类，正负都用到。
        sign=-1 if kind=='tr' and i==0 else 1
        need=1+int(extra and i==0)
        got=[]
        for v in range(1,200000,2):
            if R%v:continue
            p=(m<<i)*v+sign
            if not fmpz(p).is_probable_prime():continue
            if extract(p*2+s,s,h,kind,a,i+1)[i]==p:got.append(p)
            if len(got)==need:break
        if len(got)<need:raise ValueError((h,i,sign))
        primes[i]=prod(got)
    P=prod(primes[i] for i in ix)
    e=(2*len(ix)+1)*h-7
    for j in range(20000):
        v=(2**e//(2*P))|1
        n=2*P*(v+2*j)+s
        if n%8 not in (3,5) or not fmpz(n).is_probable_prime():continue
        if not plan(n,s,h,kind,a,ix):continue
        print("input",h,s,kind,ix,n.bit_length(),[v.bit_length() for v in primes.values()],extra,flush=True)
        return n
    raise ValueError("无输入")

if __name__=='__main__':
    cases=[(24,1,'pow',(0,1),False),(48,1,'pow',(0,1),True),(64,1,'pow',(0,0),False),
           (64,-1,'pow',(0,1),True),(64,1,'tr',(0,1),False),(96,-1,'tr',(0,1),False),
           (96,1,'pow',(0,1,2),True),(128,-1,'tr',(0,1,2),False),
           (160,1,'pow',(0,1,2),False),(192,1,'pow',(0,0,1),True)]
    for i,params in enumerate(cases):
        try:n=build(*params)
        except ValueError as err:
            print("miss",params,err,flush=True)
            continue
        Path(f"../checkpoints/case{i}").write_text(repr((params[:-1],n)))
