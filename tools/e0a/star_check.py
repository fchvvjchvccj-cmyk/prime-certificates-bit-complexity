"""从输入恢复八次族参数。前置数学定理给统一阈值，另独立运行有限版核对。"""
from itertools import product
from math import gcd,isqrt
from star_search import start,root,family
from tri_search import forms
from tri_verify import aux,auxiliary,D,poly,crt


def source(h):
    key = int((root/f'key-{h}').read_text())
    assert key>=0
    return family((start(h)+3570*key)<<h)[1]


def parse(n):
    if n<=1:
        return None
    H = isqrt(isqrt(n))
    s = isqrt(H)
    h = (s&-s).bit_length()-1
    K = s>>h
    hs,m = family(s)
    if (s<2**64 or s%1785!=6 or m!=n or hs[0]!=H or h<3 or
            16*K*K>=1<<h):
        return None
    return s,h,K,hs


def verify(n,fields):
    spec = parse(n)
    if spec is None or len(fields)!=5:
        return False
    s,h,K,hs = spec
    x,*packet = fields
    if not (0<=x<n and gcd(x-2,n)==1 and auxiliary(s,h,K,hs,packet)):
        return False
    y = D(x,s,n)
    z = D(y,s,n)
    return (x*x+y*y+z*z-x*y*z-4)%n==0


def generate(n):
    s,h,K,hs = parse(n)
    H = hs[0]
    exponent = H*(H*H+1)
    assert n+1==H*exponent and exponent%H==0 and exponent%(H*H)
    x = D(66,exponent,n)
    if gcd(x-2,n)!=1:
        return None
    return [x,*aux(h,K)]


def finite(n):
    s,_,_,hs = parse(n)
    H = hs[0]
    assert H%5==3 and H%2==1
    for r in hs:
        assert all(n%(r*a+e) for a in range(2,256,2) for e in (-1,1))
    assert (240*s*s)**4>n and n<=21*s**8
    for ids in product(range(4),repeat=3):
        p = sum(forms[i][0] for i in ids)
        t = sum(forms[i][1] for i in ids)
        r = (p*p-3)//2
        F = s*s+(4-p)*s+10-4*p+3+r-t
        den = hs[ids[0]]*hs[ids[1]]*hs[ids[2]]
        assert F%2 and 10*den>=9*s**6 and 20*abs(n-F*den)<=s**6
    stop = isqrt(n)
    pairs = 0
    for i,u in enumerate(hs):
        for j,v in enumerate(hs):
            if i==j:
                if i:
                    assert n%u not in (1,u-1)
                else:
                    for k in (-6,-2,2,6):
                        d = (1+k*k//4)*u*u+1-k
                        assert d%5==2 or d%8==5
                continue
            for e,f in product([-1,1],repeat=2):
                x = crt(e%u,u,f*n%v,v)
                for q in range(x,stop+1,u*v):
                    pairs += 1
                    assert q<=1 or n%q
    return pairs


def regress():
    # 重因子和不同局部方向都不能用一次全局非零换取全称条件。
    hs,n = family(28)
    x = 2+n//31
    assert n%961==0 and x!=2 and poly(x,28,n)==0 and gcd(x-2,n)>1
    assert not verify(n,[x,1,1,1,1])
    hs,n = family(456)
    assert all(all(u%v for v in range(2,isqrt(u)+1)) for u in hs)
    assert n%59==0
    assert poly(83355514,6,263473291)==0 and gcd(83355512,263473291)==1
    assert not verify(263473291,[83355514,0,0,0,0])
    # 平方非零也会误放局部退化分量。构造 43 阶一支、另一支取二。
    z = next(a for a in range(2,173) if pow(a,43,173)==1)
    x = crt(2,9,(z+pow(z,-1,173))%173,173)
    assert poly(x,6,9*173)==0 and (x-2)**2%(9*173) and gcd(x-2,9*173)==9
    # 只保留一份 H 的阶时再投影必然退化。
    for h in (80,116,250):
        n = source(h)
        s,_,_,hs = parse(n)
        w = generate(n)
        assert w and verify(n,w)
        H = hs[0]
        assert D(w[0],H,n)==2 and D(w[0],(n+1)//H,n)==2
        for i,b in enumerate([n,*hs]):
            for v in [-1,2,b,w[i]+b]:
                bad = w.copy()
                bad[i] = v
                assert not verify(n,bad)
        assert not verify(n,w+[0]) and not verify(n,w[:-1])
        assert not verify(n+2,w) and not verify(n-2,w)
        path = root/f'cert-{h}'
        path.write_text(' '.join(map(str,[n,*w])))
        v,*proof = map(int,path.read_text().split())
        assert verify(v,proof)
        print('verified',h,s>>h,n.bit_length(),[r.bit_length() for r in hs],
              'additional CRT checks',finite(n))


if __name__=='__main__':
    regress()
