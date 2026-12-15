"""固定负三判别式，短素范数点同扭转。原始字抽样与解析保证分开。"""
from race_duo_digit import *
from pathlib import Path
from random import Random

def shortcheck(n,a,c):
    if n%12!=5 or not (p:=front(n)):return False
    M,R,D,m=p
    X=n.bit_length()**6
    if a<=0 or c<=0 or a*a+3*c*c>X:return False
    alpha=mul((3,1),mul((a,c),(a,c),3,n),3,n)
    A=12*(a*a+3*c*c)**2
    if gcd(A,n)>1:return False
    x=power(alpha,m,3,n)
    z,w=power(x,D,3,n)
    return bool(x[0] and not z and (3*w*w+A)%n==0)

def word(n,rng):
    # 对角线编号按斜向增长。保留重复命中。
    from flint import fmpz
    b=n.bit_length()
    X=b**6
    l=isqrt(X).bit_length()
    k=2*l
    N=b.bit_length()**6
    h=(N-1).bit_length()
    diag=rng.getrandbits(k+h-1)
    off=rng.getrandbits(k)
    sel=rng.getrandbits(2*h)
    outputs=[]
    for i in range(N):
        z=off
        while i:
            j=(i&-i).bit_length()-1
            z^=(diag>>(h-1-j))&((1<<k)-1)
            i&=i-1
        a=z>>l;c=z% (1<<l)
        q=a*a+3*c*c
        if a and c and q<=X and fmpz(q).is_prime():outputs.append((a,c))
    if not outputs:return None
    a,c=outputs[sel%len(outputs)]
    return k+h-1+k+2*h,len(outputs),a,c,shortcheck(n,a,c)

def run():
    rng=Random(291214)
    for path in sorted(Path('../checkpoints').glob('edge-*')):
        n=int(path.read_text())
        assert not shortcheck(n,0,1)
        assert shortcheck(n,2,1)
        z=word(n,rng)
        print(n.bit_length(),z,flush=True)
        assert z and z[-1]
    for r in (3,5,7,11,13):
        n=r**3
        for d in range(1,r):
            if jac(-d,r)!=-1:continue
            for a,c in product(range(r),repeat=2):
                x=power((a,c),r*r,d,n)
                if gcd(x[0]**2+d*x[1]**2,n)>1:continue
                if power(x,n,d,n)!=(x[0],-x[1]%n):continue
                E=next(j for j in range(1,r*r) if power(x,j,d,n)==(1,0))
                if E==r*r-1:
                    assert (E+1)**3==n*n
                    print("cube",n,d,x,E)
                    break
            else:continue
            break
if __name__=="__main__":
    from itertools import product
    run()
