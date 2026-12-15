"""双迹、短迹、光滑链和旧版的独立比较。按实际模数分别记录乘法与深度。"""
from fractions import Fraction as Q
from math import gcd,isqrt
from pathlib import Path
from sys import argv
from recover_pair import inputs
from recover_checks import jacobi, kernel
from recover_trace import D, power, aux, grid, chain
from twin_seed import params, base


class Graph:
    def __init__(self,n):
        self.n = n
        self.cost = self.peak = 0
        self.nodes = []

    def mul(self,x,y,minus=0):
        v,i = x
        w,j = y
        t,h = minus if type(minus)==tuple else (minus,0)
        depth = max(max(i,j)+1,h)
        self.peak = max(self.peak,depth)
        self.cost += 1
        out = ((v*w-t)%self.n,depth)
        self.nodes.append(out)
        return out

    def dbl(self,x):
        return self.mul(x,x,2)

    def diff(self,t,m):
        assert m%2 and m>0
        if m==1:
            return t
        if m==3:
            return self.mul(self.dbl(t),t,t)
        w = (isqrt(5*m*m)-m)//2
        d,e = m-w,2*w-m
        a,b,c = self.dbl(t),t,t
        while d!=e:
            if d<e:
                d,e,a,b = e,d,b,a
            if d<=4*e:
                d,b,c = d-e,self.mul(a,b,c),b
            elif d%2==0:
                d,a,c = d//2,self.dbl(a),self.mul(a,c,b)
            elif e%2:
                d,a,b = (d-e)//2,self.dbl(a),self.mul(a,b,c)
            else:
                e,b,c = e//2,self.dbl(b),self.mul(b,c,a)
        x = self.mul(a,b,c)
        if d==1:
            return x
        a,b = x,self.dbl(x)
        for bit in bin(d)[3:-1]:
            v = self.mul(a,b,x)
            a,b = (self.dbl(a),v) if bit=='0' else (v,self.dbl(b))
        return self.mul(a,b,x)

    def smooth(self,t,m):
        z = m
        for p in (3,5):
            while z%p==0:
                z //= p
        x = self.diff(t,z)
        m //= z
        while m%3==0:
            y,i = self.mul(x,x,3)
            x = self.mul(x,(y,i))
            m //= 3
        while m%5==0:
            u,k = self.mul(x,x)
            v,j = self.mul((u,k),((u-5)%self.n,k),-5)
            x = self.mul(x,(v,j))
            m //= 5
        assert m==1
        return x

    def exp(self,t,m,fast):
        start = self.cost
        x = self.smooth(t,m) if fast else self.diff(t,m)
        assert x[0]==D(t[0],m,self.n)
        if not fast:
            assert self.cost-start==chain(t[0],m,self.n)[1]
        return x


def source(length):
    if length==962:
        n,C,F,_ = inputs()
        r = (3+isqrt(9+16*C))//8
        assert C==r*(4*r-3)
        return n,F,r
    j,a,b,m0,step = params(length)
    k = int((base/f'crt-{length}.txt').read_text())
    assert k>=0
    m = m0+k*step
    assert m.bit_length()==length and (m-1)%2**(j+1)==m%3**a==(2*m+1)%5**b==0
    r = (m+1)//2
    return 32*r*(4*r-3)-1,32,r


def certify_r(r,old):
    # 仅在辅助素性验证完成后才能将 r 用于主迹判素。
    p = 3 if old else 2
    A = p
    while A**10<r**3:
        A *= p
    assert (r-1)%A==0 and gcd(p,r)==1
    for a in range(2,500):
        if gcd(a,r)>1 or (not old and jacobi(a,r)!=-1):
            continue
        z,pro = power(a,(r-1)//A,r)
        if old:
            ok,ver = aux(r,A,z)
        else:
            v,ver = z,0
            while 2**(ver+1)<A:
                v = v*v%r
                ver += 1
            ok = v==r-1
        if ok:
            assert grid(r,A)
            print('aux',p,A.bit_length(),a,pro,ver,flush=True)
            return pro,ver,Q(p-1,p),a,z
    raise ValueError


def proof(n,F,r,T,mode):
    m = 2*r-1
    S = 2*m-1
    fast = mode.startswith('E')
    direct = mode in ('C','Efull')
    G = Graph(n)
    t = (T,0)
    if not direct:
        t = G.exp(t,S,False)
        if mode=='A':
            for _ in range(F.bit_length()-3):
                t = G.dbl(t)
    emit = t[0]
    proj,prdepth = G.cost,G.peak
    def verify(g,x):
        if mode!='A':
            for _ in range(F.bit_length()-3):
                x = g.dbl(x)
        if direct:
            y = g.exp(x,m,fast)
            z = g.exp(y,2*m+1,fast)
            d = g.dbl(y)
            P = (g.mul(d,d)[0]+g.mul(x,x)[0]-4)%n
            assert P==D(x[0],S,n)*D(x[0],2*m+1,n)%n
            return (z[0]+x[0])%n==0 and gcd(P,n)==1
        if mode in ('A','B'):
            ok = g.exp(x,r,False)[0]==0
        else:
            ok = (g.exp(x,m,fast)[0]+x[0])%n==0
        return ok and gcd(x[0],n)==1
    assert verify(G,t)
    V = Graph(n)
    assert verify(V,(emit,0))
    assert G.cost==proj+V.cost
    assert not verify(Graph(n),(0,0))
    if mode=='A':
        assert (4*r)**10>=n**3
    else:
        assert n+1==F*r*S and F>=4 and n+1<(F*r)**2 and r%2==1
    return emit,proj,V.cost,prdepth,V.peak,G.peak


def costs(n,F,r,auxinfo):
    g,l = n.bit_length(),r.bit_length()
    i,j,prob,_,_ = auxinfo
    qz = Q(r-1,2**l)*prob
    qt = Q((n+1)*(r-1),2**(g+1)*r)
    raw = qz*qt
    # 二部用负 Jacobi 预筛，三部只检查单位。迹侧两者都预筛。
    na = (1 if prob==Q(1,2) else 1/prob)/qt
    nt = Q(r,r-1)
    sq = Q(2*n*r,(n+1)*(r-1))
    print('raw',float(qz),float(qt),float(raw),'retries',float(1/raw),'coins',float((l+qz*g)/raw),
          'wire',l+g,'auxchains',float(na),'tracechains',float(nt),'squares',float(sq))
    u = next(u for u in range(1,500) if jacobi(u*u+4,n)==-1 and
             gcd(D((-u*u-2)%n,(n+1)//(4*r),n),n)==1)
    T = (-u*u-2)%n
    print('seed',u,'depth auxiliary',i+j,j)
    record = []
    for mode in ('A','B','C','D','Efull','Eshort'):
        x,p,v,pd,vd,gd = proof(n,F,r,T,mode)
        if mode=='A' and n+1>=(4*r)**2:
            assert grid(n,4*r)
        gen = na*kernel(i+j,l)+sq*kernel(1,g)+nt*kernel(p+v,g)
        ver = kernel(j,l)+kernel(v,g)
        print(mode,p,v,pd,vd,gd,'one',i+j+1+p+v,'ver',j+v,'body',round(gen),ver,flush=True)
        record.append([mode,x,p,v,pd,vd,gd,round(gen),ver])
    return [u,record]


if __name__=='__main__':
    import json
    for size in map(int,argv[1:]):
        n,F,r = source(size)
        print('instance',size,n.bit_length(),F.bit_length()-1,r.bit_length(),flush=True)
        auxinfo = certify_r(r,size==962)
        out = costs(n,F,r,auxinfo)
        f = base/f'proof-{size}.json'
        data = json.dumps([auxinfo[-2:],out])
        if f.exists():
            assert f.read_text()==data
        else:
            f.with_suffix('.tmp').write_text(data)
            f.with_suffix('.tmp').replace(f)
