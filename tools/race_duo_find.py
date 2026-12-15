"""在云端构造独立测试输入，筛选信息不交付证明器。"""
from race_duo import *
from flint import fmpz
from pathlib import Path
from sys import argv

def example(a):
    M=1<<a
    B=3**(a//5)
    g=4*a+a//5
    R=1
    for j in range(5,2*isqrt(g)+4,2):
        if j%3:R=lcm(R,j)
    rr=[]
    for h in range(1,2000000,2):
        if R%h or (1+M*h)%12!=5:continue
        if fmpz(M*h+1).is_probable_prime():rr.append(M*h+1)
        if len(rr)==2:break
    if len(rr)<2:return print("skip",a,rr)
    D=rr[0]*rr[1]
    t0=(1+M//2)
    v=t0+M*((pow(D,-1,B)-t0)*pow(M,-1,B)%B)
    low=(1<<(g-1))//(2*D)+1
    v+=((low-v+M*B-1)//(M*B))*(M*B)
    for i in range(100000):
        n=2*D*(v+i*M*B)-1
        if n.bit_length()!=g:return print("narrow",a)
        if parts(n)[:2]!=(M,B) or not fmpz(n).is_probable_prime():continue
        u=detect(n)
        if not u or u[3]!=D:continue
        t=first(n)
        if not t:continue
        d,x,b=t
        if pow(x*x+d,(n-1)//3,n)!=1:continue
        if not ((2*M*B*(M+1)+1)**3<=n*n and
            (2*M*B*(M+1)+1)*max(M*B+1,2*(M+1)-1)<=n):continue
        path=Path('../checkpoints/duo-'+str(a))
        tmp=path.with_suffix('.partial')
        tmp.write_text(str(n))
        tmp.replace(path)
        print("found",a,g,i,[(r-1)//M for r in rr],t)
        return
    raise ValueError(a)

for a in argv[1:]:example(int(a))
