"""不经精确阶合成的通用双元素验算，以及带重数的余量优化。"""
from race_duo import *
from itertools import product

def refine(N,blocks):
    # 复合基元保持不分解，只有互相的最大公约数才能触发分裂。
    basis={N,*blocks}
    while True:
        pair=next(((x,y,gcd(x,y)) for x in basis for y in basis if x<y and gcd(x,y)>1),None)
        if not pair:break
        x,y,z=pair
        basis.difference_update([x,y])
        basis.update([x//z,y//z,z])
        basis.discard(1)
    return sorted(basis)

def packing(N,blocks):
    # 只用于有限标签数的离线规划，枚举每个标签由哪个基元负责。
    if not blocks:return 1
    assert all(B>1 and N%B==0 for B,L in blocks)
    basis=refine(N,[B for B,L in blocks])
    def exp(x,y):
        v=0
        while x%y==0:v+=1;x//=y
        return v
    full=[exp(N,c) for c in basis]
    size=[max([2]+[L for B,L in blocks if B%c==0]) for c in basis]
    choices=[[(i,full[i]-exp(B,c)+1) for i,c in enumerate(basis) if B%c==0] for B,L in blocks]
    lo=N
    for row in product(*choices):
        need=[0]*len(basis)
        for i,z in row:need[i]=max(need[i],z)
        r=1
        for v,y in zip(need,size):r*=y**v
        lo=min(lo,r)
    return lo

def general(n,d,pair,tags):
    # 标签依次为块、重复数、二幂粗糙性参数、根、元素编号、坐标。
    if n<=1 or n%2==0 or not 0<d<n or len(pair)!=2:return False
    N=n*n-1
    F=N&-N
    rem=N//F
    if len(tags)>n.bit_length() or gcd(d,n)>1:return False
    for a,c in pair:
        if not (0<=a<n and 0<=c<n):return False
        A=(a*a+d*c*c)%n
        if gcd(A,n)>1:return False
        x,w=power((a,c),(n+1)//2,d,n)
        if x or (d*w*w+A)%n:return False
    T=1
    for B,t,j,z,i,coord in tags:
        if not (1<B<=N and 1<=t<=N.bit_length() and 1<=j<B.bit_length()
                and 0<z<B and i in (0,1) and coord in (0,1)):return False
        for _ in range(t):
            if rem%B:return False
            rem//=B
        if pow(z,1<<(j-1),B)!=B-1:return False
        F*=((1<<j)+1)**t
        v=power(pair[i],N//B,d,n)
        T=T*(v[coord]-int(coord==0))%n
    return bool(T and (F+1)**3>N+1)
