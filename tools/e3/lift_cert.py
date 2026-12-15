"""先由公开 n 恢复小候选。生成器和验证器无须知道 C 的完整分解。"""
from pathlib import Path
from math import isqrt
from flint import fmpz
from lift_grid import read,capture

def prepare():
    path=Path('checkpoints/new.n')
    if path.exists():
        return int(path.read_text())
    P=1<<193
    for k in range(2,4096,6):
        e=1+P*k
        if pow(3,(e-1)//2,e)!=e-1:
            continue
        l=(1<<1157)//(P*P*e)+1
        while l%6!=3 or (1+P*l)%5:
            l+=1
        for i in range(100000):
            n=1+P*e*(1+P*(l+30*i))
            if fmpz(n).is_probable_prime():
                path.write_text(str(n))
                return n
    raise RuntimeError

def short(n,L):
    K,b=divmod(n-1,L)
    if b or not 1<=K<L*(L-1):
        return False
    m,s=divmod(K,L)
    g=s*s-4*m
    if g<0:
        return True
    y=isqrt(g)
    return y*y!=g or (s-y)%2==1 or s<=y

def recover(n):
    P,C,t=read(n)
    # 首窗 k<4096 的捕获式也不使用预置 k。
    cand=capture(C,-pow(P,-1,C)%C,4096,P,6,1,'new')
    for k in cand:
        if 1<=k and C%(1+P*k)==0:
            return 1+P*k
    raise RuntimeError

def verify(n,e,z,A):
    P,C,t=read(n)
    if not (1<e<P*P and C%e==0 and (e-1)%P==0 and 0<z<e and 0<A<n):
        return False
    if not short(n,P*e) or pow(z,P//2,e)!=e-1:
        return False
    V=pow(A,P//2,n)
    return V!=n-1 and pow(V,e,n)==n-1

if __name__=='__main__':
    n=prepare()
    P,C,t=read(n)
    e=recover(n)
    k=(e-1)//P
    f=C//e
    z=pow(3,k,e)
    A=pow(3,f,n)
    assert n%12==C%12==5 and P==1<<193 and (2*n)**32<=P**193
    assert verify(n,e,z,A)
    assert not verify(n,e,1,A) and not verify(n,e,z,1) and not verify(n,e,z,A+n)
    assert C%5==0 and pow(3,(C-1)//2,C)!=C-1
    print('公开恢复',n.bit_length(),C.bit_length(),k,e.bit_length(),f.bit_length(),n%25,n%121)
    print('索引',((f-1)//P-((1<<1157)//(P*P*e)+1)))
    print('投影、自检、原双幂',k.bit_length()-1,f.bit_length()-1,192,192,e.bit_length()+e.bit_count()-2,n.bit_length()+C.bit_length()-4)
