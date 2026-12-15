"""多块捕获和二次收缩的实际格复核。只用公开输入构格。"""
from race_thirteen import params, project, maincheck, I, factors
from race_clasp import auxiliary, quadratic, verify, search
from cubic_lattice import roots, exact, taylor
from math import prod, gcd, isqrt, comb
from flint import fmpz_mat, fmpz_poly
from itertools import combinations

def capture(n,f,a,h,k,blocks,lo,hi):
    # 每个块给出载体、严格下界使用的整数和泰勒阶数。
    assert gcd(n,f*prod(c for c,b,t in blocks))==1
    scale=[n**max(k-j,0) for j in range(h+1)]
    M=[f**(h-j)*prod(c**max(0,t-j) for c,b,t in blocks) for j in range(h+1)]
    B=f**h*prod(b**t for c,b,t in blocks)
    V=n//lo
    wt=[hi**max(j-k,0)*V**max(k-j,0) for j in range(h+1)]
    rows=[]
    for j in range(h+1):
        r=[0]*(h+1)
        r[j]=M[j]
        for i in reversed(range(j)):
            s=sum(r[l]*scale[l]*comb(l,i)*a**(l-i) for l in range(i+1,j+1))
            r[i]=(-s*pow(scale[i],-1,M[i])+M[i]//2)%M[i]-M[i]//2
        rows.append([x*y for x,y in zip(r,wt)])
    red=fmpz_mat(rows).lll()
    v=min(([int(red[j,i]) for i in range(h+1)] for j in range(h+1)),key=lambda v:sum(map(abs,v)))
    if not 0<sum(map(abs,v))<B:return None
    p=[exact(x,w)*u for x,w,u in zip(v,wt,scale)]
    assert all(taylor(p,a,j)%M[j]==0 for j in range(h+1))
    rr,_=roots(p,n.bit_length())
    assert sorted(rr)==sorted(int(x) for x,_ in fmpz_poly(p).roots() if 0<=x<2**n.bit_length())
    return [x for x in rr if lo<=x<=hi and 1<x<n and n%x==0]

def rough(N,P,c,H):
    # 从外部传入目标所需下界。在整个区间用精确整数权重。
    B=isqrt((3*N-1)//P**4)+1
    i=H+1
    stats=[]
    while i<B:
        j=min(2*i-1,B-1)
        for h in (4,8,12,16,24,32,48,64):
            ans=capture(c,H,1,h,max(1,round(h*j.bit_length()/c.bit_length())),[],i,j)
            if ans is not None:break
        if ans is None or ans:return 0
        stats.append(h)
        i=j+1
    print("first",B,stats,flush=True)
    return B

def tri(n):
    P,C,H=params(n)
    assert n%156==145 and maincheck(n)
    data=[project(c,h,a) for c,h,a in zip(C,H,(13,13,5))]
    assert all(b for z,b in data)
    print("tri",n,P,C,H,data,flush=True)
    # 所有小因子的排除只用余类和直接整除，完全不做余因子分解。
    B=[]
    for c,h,j in zip(C,H,(7,3,3)):
        b=1
        while b**32<=c**j:b+=1
        assert all(c%r for r in range(h+1,b,h))
        B.append(max(h+1,b))
    # 必须覆盖所有窗口；未取得短向量就返回未成功。
    for l in (1,2,3):
        for ids in combinations(range(3),l):
            num=0
            misses=0
            for j in range(6):
                a=pow(n,j)
                left=2
                while left<=isqrt(n):
                    right=min(isqrt(n),2*left-1)
                    if (a-left)%(2*P)+left<=right:
                        for h in (4,8,12,16):
                            blocks=[(C[i],B[i],max(1,round(h*B[i].bit_length()/C[i].bit_length()))) for i in ids]
                            z=capture(n,2*P,a,h,h//2,blocks,left,right)
                            if z is not None:break
                        assert not z
                        misses+=z is None
                        num+=1
                    left=right+1
            print("blocks",ids,"windows",num,"miss",misses,flush=True)

def stream():
    # Euler 快速筛选仅用于找公开测试输入。
    found={}
    for n in range(613,200000000,780):
        P,C,H=params(n)
        if P<32 or P**64<n**11:continue
        if not all(pow(a,(c-1)//2,c)==c-1 for c,a in zip(C,(13,13,5))):continue
        if maincheck(n):return n

def composite():
    for n in range(145,5000000,156):
        P,C,H=params(n)
        if not I(n).is_prime():continue
        for i,(c,h) in enumerate(zip(C,H)):
            if h<4 or I(c).is_prime():continue
            w=auxiliary(c,h)
            if w:
                print("composite accepted",n,i,c,h,w,factors(c))
                return

if __name__=="__main__":
    composite()
    r=stream()
    print("stream",r)
    if r:tri(r)
    for s in (10,16,24):
        # 选择略低于六分之一次幂的公开样例。
        x=search(s,500000,True)
        if x:
            N,z,w=x
            P=1<<s
            assert verify(N,z,w,True)
            print("grid gate",N,True,flush=True)
