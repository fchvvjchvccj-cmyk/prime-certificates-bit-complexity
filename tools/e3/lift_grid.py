"""独立读取 n。所有界、权重、平方根和过滤均使用整数。"""
from pathlib import Path
from math import isqrt,gcd,comb
from flint import fmpz_mat,fmpz_poly
from cubic_lattice import roots,taylor,exact
from sys import argv
import json

def read(n):
    P=(n-1)&(1-n)
    C=(n-1)//P
    assert (C-1)%P==0
    return P,C,(C-1)//P

def digits(P,t):
    a=(t+P//2)%P-P//2
    m=((t-a)//P+P//2)%P-P//2
    D=a*a-2*m
    return a,m,D,None if D<0 else (a+isqrt(D))//2

def split(n,L):
    K,v=divmod(n-1,L)
    if v or K>=L*(L-1):
        return None
    b,a=divmod(K,L)
    d=a*a-4*b
    if d<0:
        return None
    z=isqrt(d)
    if d!=z*z or (a-z)%2 or a<=z:
        return None
    x=1+L*((a-z)//2)
    y=1+L*((a+z)//2)
    if 1<x<=y<n and x*y==n:
        return x,y

def capture(C,z,U,B,d,a,name):
    D=d+1
    assert D**D*2**(d*D//2)*C**(a*(a+1))*U**(d*D)<B**(2*a*D)
    file=Path('checkpoints',name+'.vec')
    if file.exists():
        c=json.loads(file.read_text())
    else:
        rows=[]
        for j in range(D):
            row=[0]*D
            row[j]=C**max(0,a-j)
            for i in range(min(j,a)-1,-1,-1):
                M=C**(a-i)
                v=sum(row[k]*comb(k,i)*pow(z,k-i,M) for k in range(i+1,j+1))
                row[i]=(-v+M//2)%M-M//2
            rows.append([x*U**i for i,x in enumerate(row)])
        mat=fmpz_mat(rows)
        red=mat.lll(delta=0.76,eta=0.501,gram='approx')
        c=[exact(int(red[0,i]),U**i) for i in range(D)]
    assert len(c)==D and all(taylor(c,z,i)%C**(a-i)==0 for i in range(a))
    assert 0<sum(abs(x)*U**i for i,x in enumerate(c))<B**a
    b=U.bit_length()
    R=sorted(roots(c,b)[0])
    assert R==sorted(int(x) for x,_ in fmpz_poly(c).roots() if 0<=x<1<<b)
    if not file.exists():
        tmp=file.with_suffix('.tmp')
        tmp.write_text(json.dumps(c))
        tmp.replace(file)
    return [x for x in R if x<U]

def run(i):
    n=int(Path('checkpoints',str(i)+'.n').read_text())
    P,C,t=read(n)
    j=P.bit_length()-1
    assert j>=192 and (2*n)**32<=P**193
    a,m,D,k0=digits(P,t)
    print('入口',i,j,n.bit_length(),n%25,n%121,t%6,a,m,flush=True)
    if k0 is None:
        return
    z=(1+P*k0)*pow(P,-1,C**9)%C**9
    U=1<<((20*j+63)//64)
    B=1<<(87*j//64)
    cand=capture(C,z,U,B,32,9,'shift'+str(i))
    print('格根',i,cand,flush=True)
    for x in cand:
        k=k0-x
        if k<1 or k**64<P**23 or x**64>=P**20:
            continue
        e=1+P*k
        if C%e:
            continue
        pair=split(n,P*e)
        print('候选',i,k,x,bool(pair),flush=True)
        if pair:
            return k,pair
if __name__=='__main__':
    for i in map(int,argv[1:]):
        assert run(i)
