"""单余类整数格。FLINT 只建议向量，逐窗检查精确高度、余式和全部根。"""
from math import comb,isqrt
from flint import fmpz_mat, fmpz_poly
from cubic_lattice import roots, taylor
from functools import lru_cache

@lru_cache(maxsize=64)
def basis(q,H,s):
    # 上三角消元，系数列从低到高排列。
    d=2*s+1
    n=[q**max(0,s-i) for i in range(d)]
    rows=[]
    for j in range(d):
        r=[0]*d
        r[j]=H**(d-1-j)
        for i in range(j-1,-1,-1):
            z=sum(r[l]*n[l]*comb(l,i) for l in range(i+1,j+1))
            m=H**(d-1-i)
            r[i]=(-z*pow(n[i],-1,m)+m//2)%m-m//2
        rows.append(r)
    return n,rows

def one(q,H,s,L,U):
    n,rows=basis(q,H,s)
    d=2*s+1
    V=q//L
    weights=[V**max(0,s-i)*U**max(0,i-s) for i in range(d)]
    mat=fmpz_mat([[x*y for x,y in zip(row,weights)] for row in rows])
    short=mat.lll()
    v=min(([int(short[j,i]) for i in range(d)] for j in range(d)),key=lambda z:sum(map(abs,z)))
    if not 0<sum(map(abs,v))<H**(2*s):return None
    assert all(x%y==0 for x,y in zip(v,weights))
    P=[x//y*z for x,y,z in zip(v,weights,n)]
    assert all(taylor(P,1,i)%H**(2*s-i)==0 for i in range(d))
    r,_=roots(P,q.bit_length())
    check=sorted(int(x) for x,_ in fmpz_poly(P).roots() if 0<=x<1<<q.bit_length())
    assert sorted(r)==check
    return not any(L<=x<=U and q%x==0 for x in r)

@lru_cache(maxsize=32)
def run(q,H):
    # 已证明每个素因子为 1 模 H，只需覆盖到平方根。
    L=H+1
    end=isqrt(q)
    log=[]
    while L<=end:
        width=max(1,q.bit_length()//64)
        for s in (2,3,4,5,6,7,9,11,13,16):
            U=min(end,(L<<width)-1)
            z=one(q,H,s,L,U)
            if z is not None:break
            if s in (4,7,11):width=max(1,width//2)
        if z is not True:return False,log
        log.append((L.bit_length(),U.bit_length(),2*s+1))
        L=U+1
    return True,log

def windows(q,H,stats):
    ok,log=run(q,H)
    stats.extend(log)
    return ok
