"""四次素元的有界下降终检和混合单字段演示。"""
from ec_grid import add,mul,power,norm,exact,sqroots,scale
from ec_gate import Mod,setup,pair
from pathlib import Path
from math import gcd
from flint import fmpz

one=(1,0)
def small(t):
    # 仅对二三光滑参数使用零分支排除
    assert pair(t)[0]==1
    a=(t,-t)
    b=power(a,2)
    pi=add(power(a,4),one)
    n=norm(pi)
    assert n==setup(t)[1]
    count=0
    for i in range(-9,10):
        for j in range(-9,10):
            k=i,j
            if norm(k)>64:continue
            count+=1
            # 判别式的平方根给两个有序因子
            d=add(mul(b,add(power(k,2),(-4,0))),scale(k,4))
            for f in sqroots(d):
                x=exact(add(mul(a,k),f),(2,0))
                if x is None:continue
                z=add(one,mul(a,x))
                if 1<norm(z)<n and exact(pi,z) is not None:
                    assert n%norm(z)==0
                    return count,norm(z)
    return count,None

def external(n,a,c,p):
    for _ in range(2*c):p=n.lam(p)
    for _ in range(a-1):p=n.dbl(p)
    return (p[0]-8*p[1])%n.n==0

def verify(t,w):
    v,a,c=pair(t)
    n=setup(t)[1]
    if v!=1 or not a or not 0<=w<n:return False
    # 四整除参数已有完整轨道排除，其余保留判别式检查
    if a<8 and small(t)[1] is not None:return False
    return external(Mod(n),a//4,(c-2)//4,(w,1))

def run(m,r):
    t=2**m*3**r
    n=setup(t)[1]
    count,f=small(t) if m<2 else (0,None)
    if f:
        print('预筛',m,r,count,f)
        return
    assert fmpz(n).is_prime() if n.bit_length()<200 else (m,r)==(417,0)
    g=Mod(n)
    for u in range(2,258):
        p=u,1
        for _ in range(3+6*r):p=g.lam(p)
        for _ in range(3*m):p=g.dbl(p)
        if not external(g,m,r,p):continue
        assert gcd(p[1],n)==1
        w=g.mul(p[0],pow(p[1],-1,n))
        v=Mod(n)
        assert external(v,m,r,(w,1)) and verify(t,w)
        x,z=w,1
        for _ in range(2*r):x,z=-(x+4*z)**3%n,27*x*x*z%n
        for _ in range(m-1):x,z=x*(x-8*z)**3%n,64*z*(x+z)**3%n
        assert (x-8*z)%n==0 and gcd(z,n)==1
        assert not verify(t,0) and not verify(t,n) and not verify(t,-1)
        Path(f'checkpoints/field-{m}-{r}').write_text(f'{u} {w}\n')
        print('通过',m,r,n.bit_length(),count,u,g.c[:2],v.c[:2])
        return
    raise RuntimeError((m,r))

def audit():
    hits=0
    for a in range(1,21):
        for c in range(11):
            t=2**a*3**c
            n=setup(t)[1]
            _,f=small(t)
            if f:
                hits+=1
                assert not fmpz(n).is_prime()
                print('真因子',a,c,f)
    print('光滑命中',hits)
    for t in (4,8,12,16,20,32,36,72,108):
        n=setup(t)[1]
        if pair(t)[0]!=1 or fmpz(n).is_prime():continue
        assert all(not verify(t,w) for w in range(256))
    for t in range(1,501):
        h,n,_=setup(t)
        for s in (1,2,3,24,73,n,2*n,533):
            assert gcd((pow(h,12*s,n*n)-1)//n,n)==gcd(s,n)
    h,n,_=setup(5)
    assert n==4657*6793 and all(fmpz(v).is_prime() for v in (4657,6793))
    assert gcd(634**12-1,n)==6793
    assert not any(1<gcd(a**12-1,n)<n for a in range(2,634))
    assert gcd((h**12-1)//n,n)==1
    for t in (1,2,4,82,94,244,5680):
        n=setup(t)[1]
        print('回归',t,n.bit_length(),gcd(n,73**2))
    for m,r in [(1,0),(2,0),(4,0),(417,0)]+[(a,c) for a in range(1,12)
            for c in range(1,7) if fmpz(setup(2**a*3**c)[1]).is_prime()]:
        run(m,r)
if __name__=='__main__':audit()
