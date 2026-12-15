"""二处局部常数、混合生成器和不依赖素性预言的端点复验。"""
from math import gcd
from pathlib import Path
from flint import fmpz

def mul(a,b):
    x,y=a
    u,v=b
    return (x*u+2*y*v)%5,(x*v+u*y)%5


def local(t):
    roots=[(1,0)]
    for _ in range(7):
        roots.append(mul(roots[-1],(0,1)))
    out=[]
    for e in (1,-1):
        x,y=roots[-e]
        v,w=roots[-2*e]
        b=((1+3*t*x+3*t*t*v)%5,(3*t*y+3*t*t*w)%5)
        i=roots.index(mul(mul(b,b),b))
        out.append(e*i%8)
    return out


def setup(t):
    H=3*t*t
    N=H**4-H**2+1
    T=t*(H**3-2*H)%N
    u=pow(T,3,N)
    assert T*T%N==H and (u*u+3*t*u+H)%N==0
    assert pow(u,4,N)==N-1 and pow(T,8,N)==H*H-1
    return H,N,T


def factors(N):
    p=2
    while p*p<=N:
        while N%p==0:
            yield p
            N//=p
        p+=1
    if N>1:
        yield N


def table():
    for t in range(1,5):
        print('五处',t,local(t))
    for a in range(2,33,2):
        t=a if a%5 else a-32
        H,N,T=setup(t)
        js=[]
        for p in factors(N):
            assert p%8==1
            js.append(next(j for j in range(8) if pow(T,3*j,p)==pow(5,(p-1)//8,p)))
        assert (sum(js)-sum(local(t)))%8==0
        print('二处代表',t,N,js,sum(js)%8)


def generate(m,r,N):
    def lift(v,i):
        for _ in range(i*m):
            v=v*v%N
        for _ in range(i*r):
            v=v*v%N*v%N
        return v
    y=lift(5**27%N,4)
    k=(-y*pow(N,-1,125))%125
    assert (y+k*N)%125==0
    return lift((y+k*N)//125,2)


def check(m,r):
    t=2**m*3**r
    H,N,T=setup(t)
    j=[None,7,13,1,19][t%5]
    X=generate(m,r,N)
    assert X==pow(5,H*(H*H-1),N)
    for f,v in [(3,H*H-1),(8,pow(T,3*j,N)),(24,pow(T,j,N))]:
        assert pow(5,(N-1)//f,N)==v
    assert pow(X,H,N)==1 and pow(X,H//2,N)==N-1 and pow(X,H//3,N)==H*H-1
    if H%24:
        assert H==12 and N==20593 and list(factors(N))==[N]
    else:
        v=X
        for _ in range(2*m-3):
            v=v*v%N
        for _ in range(2*r):
            v=v*v%N*v%N
        assert v==pow(T,j,N) and v!=1
    if not r and m in (26,417):
        raw=Path(f'../ray/checkpoints/field-{m}-1').read_text()
        assert int(raw[::-1],2)==pow(X,3,N)
    print('端点',m,r,N.bit_length(),j,6*m,6*r,max(0,2*m-3),2*r)
    Path(f'checkpoints/X-{m}-{r}').write_text(str(X))


if __name__=='__main__':
    table()
    for r,hits in enumerate([[1,2,4,10,12,13,26,417],[27,99],[2,22,28],[2,5],[13,53,83]]):
        for m in hits:
            check(m,r)
    bad=0
    for r in range(5):
        for m in range(2,24):
            H,N,T=setup(2**m*3**r)
            if not fmpz(N).is_probable_prime():
                assert pow(generate(m,r,N),H//24,N)!=pow(T,[0,7,13,1,19][(2**m*3**r)%5],N)
                bad+=1
    print('拒绝',bad)
