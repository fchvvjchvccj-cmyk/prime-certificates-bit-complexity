"""六次商投影、独验、重启记录。计 (平方, 普通乘, 求逆, gcd)。"""
from math import gcd,isqrt
from pathlib import Path
from flint import fmpz
from sp_split import setup

class Mod:
    def __init__(self,n):
        self.n=n
        self.c=[0]*4

    def sq(self,x):
        self.c[0]+=1
        return x*x%self.n

    def mul(self,x,y):
        self.c[1]+=1
        return x*y%self.n

    def dbl(self,p):
        # 两个二次式和一个线性组合平方，利用分子加分母
        x,z=p
        a=self.sq(x-8*z)
        b=self.mul(x,x-8*z)
        c=self.sq(z)
        # x²+20xz−8z² = (9b−7a)/2+216c
        f=self.mul(a,b)
        return 4*f%self.n,(self.sq(9*b-7*a+432*c)-4*f)%self.n

    def lam(self,p):
        x,z=p
        w=x+4*z
        return -self.mul(self.sq(w),w)%self.n,27*self.mul(self.sq(x),z)%self.n

    def test(self,p,a,c):
        for _ in range(max(0,2*c-1)):
            p=self.lam(p)
        for _ in range(max(0,a-1)):
            p=self.dbl(p)
        e=(8 if c else -1) if a else 0
        return (p[0]-e*p[1])%self.n==0

    def proj(self,u,v,scalar=None):
        if scalar is None:scalar=v**4
        if scalar==1:
            return u
        s,m,n=self.sq,self.mul,self.n
        d=m(u,u+1)
        e=m(d,u+1)
        B=m(d,e)
        X,Y,Z=d,e,1
        for bit in bin(scalar)[3:]:
            if not Z or not Y:
                X,Y,Z=(d,e,1) if bit=='1' else (1,1,0)
                continue
            A=s(X)
            R=s(Y)
            W=s(R)
            J=4*m(X,R)
            X=(s(3*A)-2*J)%n
            Z=2*m(Y,Z)%n
            Y=(m(3*A,J-X)-8*W)%n
            if bit=='1':
                T=s(Z)
                h=(m(d,T)-X)%n
                j=(m(e,m(Z,T))-Y)%n
                if not h:
                    if j:
                        X,Y,Z=1,1,0
                        continue
                    # 同点改用倍点
                    A=s(X)
                    R=s(Y)
                    W=s(R)
                    J=4*m(X,R)
                    X=(s(3*A)-2*J)%n
                    Z=2*m(Y,Z)%n
                    Y=(m(3*A,J-X)-8*W)%n
                    continue
                W=s(h)
                R=m(W,h)
                J=m(X,W)
                X=(s(j)-R-2*J)%n
                Y=(m(j,J-X)-m(Y,R))%n
                Z=m(Z,h)
        if not Z:return None
        den=m(B,s(m(Z,s(Z))))
        self.c[3]+=1
        if gcd(den,n)!=1:return None
        self.c[2]+=1
        return m(m(s(X),X),pow(den,-1,n))

def pair(t):
    v=t
    a,c=0,2
    while not v%2:v//=2;a+=4
    while not v%3:v//=3;c+=4
    return v,a,c

def raw(p,a,c,n):
    x,z=p
    for _ in range(max(0,2*c-1)):
        x,z=-(x+4*z)**3%n,27*x*x*z%n
    for _ in range(max(0,a-1)):
        x,z=x*(x-8*z)**3%n,64*z*(x+z)**3%n
    assert gcd(x,z,n)==1
    return (x-((8 if c else -1) if a else 0)*z)%n==0

def run(t):
    H,n,_=setup(t)
    v,a,c=pair(t)
    k=2**a*3**c
    assert k*v**4==H**2
    G=Mod(n)
    path=Path('checkpoints/cm-'+str(t))
    if path.exists():
        u,w=map(int,path.read_text().split())
        assert w==Mod(n).proj(u,v) and raw((w,1),a,c,n)
        print('重启',t)
        return
    for u in range(2, min(n-1,258)):
        w=G.proj(u,v)
        if w is None:continue
        if G.test((w,1),a,c):
            V=Mod(n)
            assert raw((w,1),a,c,n) and V.test((w,1),a,c)
            assert fmpz(n).is_prime()
            path.with_suffix('.new').write_text(f'{u} {w}')
            path.with_suffix('.new').replace(path)
            print(t,n.bit_length(),v,k,u,w,G.c,V.c)
            break
    else:
        print('耗尽',t,G.c,fmpz(n).factor())

def pure(m):
    h,n,_=setup(1<<m)
    p=(1,125) if m%3==1 else (64,1)
    g=Mod(n)
    x,z=p
    for _ in range(4):
        p=g.lam(p)
        x,z=-(x+4*z)**3%n,27*x*x*z%n
    assert (x,z)==p
    ok=g.test(p,4*m,0)
    assert raw(p,4*m,0,n)==ok
    if m<40:assert bool(fmpz(n).is_prime())==ok
    print('纯',m,n.bit_length(),ok,g.c)
    if m==417:
        assert ok
        old=int((Path(__file__).resolve().parent.parent/'shift/checkpoints/X-417-0').read_text())
        assert pow(old,h//24,n)==pow(setup(1<<m)[2],13,n)

if __name__=='__main__':
    import sys
    for t in map(int,sys.argv[1:]):run(t)
    if len(sys.argv)==1:
        for t in [1,2,3,4,10,44,82,94,240,244,423,1120,1736,5680]:run(t)
        for m in [*range(1,32),417]:pure(m)
