"""单字选向，真实六次商环上的互补投影、联合验证和独立穷举。"""
from race_hex_lattice import *
from collections import Counter

ONE = con(1)
X = rot(ONE,1)
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def jacobi(x,n):
    r = 1
    x %= n
    while x:
        if x%2==0:
            if n%8 in (3,5):
                r = -r
            x //= 2
        else:
            if x%4==n%4==3:
                r = -r
            x,n = n%x,x
    return r if n==1 else 0

def direction(n,t):
    D = t*t-t+1
    a = jacobi(D,n)
    if not a:
        return None
    _,c,_ = eisen((t-1,-1),(n,0),True)
    # ρ=1+ω，ρ̄=−ω，二次幂为 ω²。
    return next(i for i in range(6) if (-1)**i==a and 2*i%3==c)

def coeff(t):
    return (1,6*(t-1),-15*t,20,15*(t-1),-6*t,1)

class Algebra:
    def __init__(self,n,t):
        if n<=1 or gcd(n,6*(t*t-t+1))!=1:
            raise ValueError("输入或分母退化")
        self.n,self.t,self.f = n,t,coeff(t)
        self.steps = Counter()
        # f(X)+27=(X+1)h(X)，故 h(X)/27 是分母逆元。
        h = [1]
        for c in self.f[1:-1][::-1]:
            h.insert(0,c-h[0])
        assert h[0]==28
        self.g = self.red(sub(con(2),[3*pow(27,-1,n)*u for u in h]))
        self.tab = [ONE,self.g]
        for _ in range(4):
            self.tab.append(self.mul(self.tab[-1],self.g))
        assert self.poly(self.g,self.f)==con(0)
        self.orbit = [X]
        for _ in range(5):
            self.orbit.append(self.sig(self.orbit[-1]))
        assert len(set(self.orbit))==6 and self.sig(self.orbit[-1])==X

    def red(self,a):
        return tuple(v%self.n for v in a)

    def sig(self,x,k=1):
        for _ in range(k%6):
            x = self.red(linear(x,self.tab))
        return x

    def mul(self,a,b):
        self.steps["mul"] += 1
        u = [0]*11
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                u[i+j] += x*y
        for i in range(10,5,-1):
            for j in range(6):
                u[i-6+j] -= u[i]*self.f[j]
        return self.red(u[:6])

    def poly(self,x,f):
        t = con(0)
        for a in f[::-1]:
            t = self.red(sub(self.mul(x,t),con(-a)))
        return t

    def power(self,x,e):
        y = ONE
        for d in bin(e)[2:]:
            y = self.mul(y,y)
            if d=="1":
                y = self.mul(y,x)
        return y

    def inverse(self,x):
        z = ONE
        for i in range(1,6):
            z = self.mul(z,self.sig(x,i))
        h = self.mul(z,x)
        if any(h[1:]) or gcd(h[0],self.n)!=1:
            raise ValueError("非单位")
        return self.red([u*pow(h[0],-1,self.n) for u in z])

    def actions(self,y,j,rows):
        # 单份平方塔。负数通过对逆元取共轭，独立计费。
        inv = self.inverse(y)
        old = self.steps["mul"]
        out = [None]*len(rows)
        layers = max(abs(u).bit_length() for r in rows for u in r)
        for k in range(layers):
            if k:
                y,inv = self.mul(y,y),self.mul(inv,inv)
            terms = {}
            for i,r in enumerate(rows):
                for b,e in enumerate(r):
                    if abs(e)>>k&1:
                        key = (b,e<0)
                        if key not in terms:
                            terms[key] = self.sig(inv if e<0 else y,b*j)
                            self.steps["rotate"] += int(b!=0)
                        u = terms[key]
                        out[i] = u if out[i] is None else self.mul(out[i],u)
        self.steps["mixed"] += self.steps["mul"]-old
        self.steps["layers"] += layers
        return [ONE if t is None else t for t in out]

def prepare(n,parts):
    # 试除仅作正确性基线，此处未宣称大整数分解廉价。
    if len(parts)!=4 or any(u<1 or v%u for u,v in zip(parts,phi(n))):
        raise ValueError("非法分解")
    L = Lattice(n,parts)
    drops = [L.short(L.M//l) for l in factors(L.M)]
    return L,tuple(drops)

def generate(A,j,parts):
    B = Lattice(A.n,tuple(v//u for u,v in zip(parts,phi(A.n))))
    return tuple(y for a in (3,4) for y in A.actions(A.red(sub(X,con(a))),j,B.projection()))

def verify(A,j,Y,data):
    if j not in (1,5) or not 1<=len(Y)<=4:
        return False
    L,drops = data
    if L.n!=A.n:
        return False
    flags = [A.n]*len(drops)
    for y in Y:
        if len(y)!=6 or any(type(a) is not int or not 0<=a<A.n for a in y):
            return False
        try:
            z = A.actions(y,j,L.tests+drops)
        except ValueError:
            return False
        if z[:3]!=[ONE]*3:
            return False
        for i,t in enumerate(z[3:]):
            flags[i] = gcd(flags[i],*sub(t,ONE))
    return all(v==1 for v in flags)

def brute(n,M):
    # 穷举终检只用于小样例。返回找到的真因子。
    return next((x for x in range(2,n) if n%x==0 and x%M in {pow(n,j,M) for j in range(6)}),None)

def attempt(n,t,parts):
    if n<5 or gcd(n,6)!=1 or not 0<=t<n:
        return None
    j = direction(n,t)
    if j not in (1,5):
        return None
    A = Algebra(n,t)
    data = prepare(n,parts)
    try:
        Y = generate(A,j,parts)
    except ValueError:
        return None
    if verify(A,j,Y,data) and brute(n,prod(parts)) is None:
        return j,Y
    return None

def routes(limit):
    counts = Counter()
    for p in range(5,limit+1):
        if not prime(p):
            continue
        hits = Counter()
        for t in range(p):
            j = direction(p,t)
            if j is None:
                counts["degenerate"] += 1
                continue
            A = Algebra(p,t)
            assert A.power(X,p)==A.orbit[j]
            hits[j] += 1
            counts["symbols"] += 1
        eps = 1 if p%3==1 else -1
        assert hits[1]==hits[5]==(p-eps)//6
    print("directions",counts)

def certify(p,parts):
    L,drops = data = prepare(p,parts)
    M = prod(parts)
    Q = p**6-1
    count = win = 0
    for t in range(p):
        j = direction(p,t)
        if j not in (1,5):
            continue
        count += 1
        A = Algebra(p,t)
        A.steps.clear()
        Y = generate(A,j,parts)
        g = A.steps.copy()
        A.steps.clear()
        ok = verify(A,j,Y,data)
        v = A.steps.copy()
        raw = [A.red(sub(X,con(a))) for a in (3,4)]
        standard = all(any(A.power(u,Q//l)!=ONE for u in raw) for l in factors(M))
        assert ok==standard
        assert all(A.power(y,M)==ONE and A.power(y,p)==A.sig(y,j) for y in Y)
        assert all(A.actions(y,j,drops)==[A.power(y,M//l) for l in factors(M)] for y in Y)
        if ok:
            win += 1
            if win==1:
                print("plan",p,parts,t,j,len(Y),dict(g),dict(v))
    print("coverage",p,M,count,win)

def bad():
    for n in (25,35,49,55,65,77,125,175):
        for t in range(n):
            if direction(n,t) is None:
                continue
            A = Algebra(n,t)
            for q in factors(n):
                j = direction(q,t)
                assert tuple(v%q for v in A.power(X,q))==tuple(v%q for v in A.orbit[j])
            assert attempt(n,t,(2,2,1,1)) is None
    # 模 35 上一处降阶非零，另一处为零。验全坐标联合互素必须拒绝。
    A = Algebra(35,0)
    L = prepare(35,(2,1,1,1))
    assert not verify(A,1,(con(6),),L)
    assert not verify(A,1,(con(0),),L)
    assert verify(A,1,(con(34),),L)
    assert brute(35,2)==5
    print("malicious OK")

if __name__=="__main__":
    import sys
    n = int(sys.argv[1])
    routes(n)
    for p in (7,13,31,61,97):
        certify(p,phi(p))
        certify(p,(1,1,phi(p)[2],1))
        assert attempt(p,next(t for t in range(p) if direction(p,t) in (1,5)),(1,1,1,1))
    bad()
