"""矩形和梯形投影的有限判据。用整系数内容算全部局部指标，不分解载体。"""
from math import gcd,comb,prod
from collections import Counter
from itertools import product

def local(U,P,M,N):
    # E=MZ，或以 L=NY 展开。清分母只用当地单位和 Gauss 范数一的 E。
    m=max(i for i,j in U)
    q=max(j for i,j in U)
    d=max(i-j for i,j in U)
    c=Counter()
    n=Counter()
    for (i,j),v in U.items():
        for r in range(i+1):
            c[r,j]+=v*P**(m-i)*comb(i,r)*M**r*(-1)**(i-r)
        for r in range(j+1):
            for k in range(q-j+1):
                n[i+k,r]+=v*P**(q-j+k)*comb(q-j,k)*comb(j,r)*N**r*(-1)**(j-r)
    return m,q,d,gcd(*n.values()),gcd(*c.values())

def space(l,h,t):
    return [(i,j) for j in range(h+1) for i in range(l+t*j+1)]

def index(S,a,b,N,M,cn=1,cm=1):
    # 先合并相同幂，避免逐素数计算和重复长乘。
    def part(m,h,values,c):
        return prod((m**k//gcd(m**k,c))**v for k,v in Counter(h-i for i in values if h>i).items())
    return part(N,a,(min(i,j) for i,j in S),cn)*part(M,b,(i for i,j in S),cm)

def search(U,P,M,N,X,Y,E,F,cap):
    assert U and all(U.values()) and abs(1+P*M)==abs(N) and min(X,Y,E,F)>0
    m,q,d,cn,cm=local(U,P,M,N)
    M,N=abs(M),abs(N)
    H=max(abs(v)*X**i*Y**j for (i,j),v in U.items())
    assert q>0 and d>=0
    best=None
    for h,l,t in product(range(q+1,cap+1),range(2,cap*3+1),range(2)):
        S=space(l,h,t)
        if best and len(S)>=best[0]:continue
        V=space(l-(d if t else m),h-q,t)
        D=len(S)-len(V)
        if not V or not D:continue
        dx,dy=[sum(x[k] for x in S)-sum(x[k] for x in V) for k in [0,1]]
        # 比较平方范数界。交格指标和目标各自按两个地方分开优化。
        def choice(top,f,side):
            val=(1,1,0)
            for k in range(top+1):
                a,b=(k,0) if side else (0,k)
                bot=index(S,a,b,N,M)
                num=index(V,a,b,N,M,cn,cm)*f**(D*k)
                if num*val[1]>bot*val[0]:val=num,bot,k
            return val
        f,g,a=choice(min(l,h)-1,F,True)
        e,r,b=choice(l-1,E,False)
        if not a:continue
        left=len(S)**D*2**(D*(D-1)//2)*(X**dx*Y**dy*g*r*2**((m+q)*len(V)))**2
        right=(f*e*H**len(V))**2
        if left<right:best=(len(S),D,t,h,l,a,b,right.bit_length()-left.bit_length())
    return best

if __name__=='__main__':
    for j in [32,64,128,256]:
        P=1<<j
        k=r=1<<(3*j//8)
        E=1+P*k
        s=1+P**2-r
        F=1+P*E*r
        N=F*(1+P*E*s)
        M=(N-1)//P
        assert M%P==1 and M%E==0 and 2*N<=P**8
        U={(0,1):1,(1,0):-1}
        assert sum(v*k**i*r**b for (i,b),v in U.items())==0
        assert local(U,P,M,N)==(1,1,1,1,1)
        # 上下界留余量。只检验给定分量的第二投影门。
        result=search(U,P,M,N,2*k,2*r,P*k//2,P**2*k*r//4,16)
        print(j,N.bit_length(),result,flush=True)
        assert result
    for P in [4,8,16]:
        M=5**3*13
        N=1+P*M
        assert local({(0,0):1,(1,1):P**2,(0,1):P},P,M,N)[3]==P*N
        assert local({(0,0):1,(1,0):P},P,M,N)[4]==P*M
