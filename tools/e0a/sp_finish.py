"""尝试找出每个窗的短向量，另由整数验证器检查全部输入，失败时二分。"""
from math import comb,isqrt
from flint import fmpz_mat,fmpz_poly
from sp_gate import setup,test
from pathlib import Path
from collections import Counter

def finish(n,k,out):
    counts=Counter()
    def visit(left,right):
        length=right-left
        if length<=128:
            print(left,right,0,file=out)
            counts['直查']+=length
            return
        center=(left+right)//2
        w=(length+1)//2
        x=1+k*center
        y=1+k*left
        for D in (6,10,14,20):
            a=max(1,round(D*(y.bit_length()-1)/n.bit_length()))
            z=(-x*pow(k,-1,n**a))%n**a
            rows=[]
            for i in range(D):
                m=n**max(0,a-i)
                rows.append([m*w**j*(comb(i,j)*pow(-z,i-j,n**a)%n**a) if i>=j else 0 for j in range(D)])
            B=fmpz_mat(rows).lll()
            counts['约化']+=1
            c=[int(B[0,j])//w**j for j in range(D)]
            if sum(abs(v)*w**j for j,v in enumerate(c))<y**a:
                print(left,right,a,*c,file=out)
                counts[D]+=1
                return
        visit(left,center)
        visit(center,right)
    limit=(isqrt(n)-1)//k
    l=1
    while l<=limit:
        b=min(l*2,limit+1)
        visit(l,b)
        l=b
    return counts

def replay(n,k,path):
    L=1
    nr=0
    for line in path.read_text().splitlines():
        l,b,a,*c=map(int,line.split())
        assert L==l and b>l
        L=b
        if not a:
            assert all(n%(1+k*i) for i in range(l,b))
            continue
        h=(l+b)//2
        z=-(1+k*h)*pow(k,-1,n**a)%n**a
        assert a>0 and any(c)
        assert sum(abs(v)*((b-l+1)//2)**i for i,v in enumerate(c))<(1+k*l)**a
        for j in range(a):
            assert sum(c[i]*comb(i,j)*z**(i-j) for i in range(j,len(c)))%n**(a-j)==0
        for t,e in fmpz_poly(c).roots():
            nr+=1
            i=int(t)+h
            assert not l<=i<b or n%(1+k*i)
    assert L==(isqrt(n)-1)//k+1
    return nr
if __name__=='__main__':
    for t,u in [(10,2),(5680,16)]:
        H,n,T=setup(t)
        s=1
        while (H+1)%7**(s+1)==0:s+=1
        K=9*u**4*7**s
        assert (H+1)%7**s==0
        path=Path('checkpoints/window-'+str(t))
        with path.open('w') as f:
            print(t,finish(n,K,f))
        print('复核',replay(n,K,path))
        def verify(nn,kk):
            assert n==nn and K==kk
            return replay(n,K,path)
        print(test(t,u,7,s,window=verify))
