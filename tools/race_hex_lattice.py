"""六次群环离线验证。整数欧几里得、傅里叶短基、三条关系和互补投影。"""
from math import gcd, prod, isqrt
from fractions import Fraction
from itertools import product

def norm(x):
    a,b = x
    return a*a-a*b+b*b

def times(x,y):
    a,b = x
    c,d = y
    return a*c-b*d,a*d+b*c-b*d

def size(x):
    a,b = x
    return max(abs(a),abs(b),abs(a-b))

def divpi(x):
    a,b = x
    assert (a+b)%3==0
    return (2*a-b)//3,(a+b)//3

def rotate(x):
    a,b = x
    return -b,a-b

def primary(x,y):
    c,d = y
    assert c%3 and not d%3
    j = 0
    while (x[0]+x[1])%3==0:
        x = divpi(x)
        j -= (c*c-1)//3
    while x[1]%3:
        x = rotate(x)
        j -= (c*c-c*d-1)//3
    return x,j%3

def eisen(x,y,track=False):
    # 跟踪符号时分母必须主化。只求最大公因子时先抽出公共分歧因子。
    j,steps,common = 0,0,(1,0)
    if track:
        assert y[0]%3 and not y[1]%3
    while x!=(0,0) and y!=(0,0) and not (x[0]+x[1])%3 and not (y[0]+y[1])%3:
        x,y = divpi(x),divpi(y)
        common = times(common,(1,-1))
    if not track and y!=(0,0):
        y,_ = primary(y,(1,0))
    while x!=(0,0):
        x,u = primary(x,y)
        j += u
        if size(x)<size(y):
            x,y = y,x
        t = 1 if (x[0]-y[0])%3==0 else -1
        z = t*y[0],t*y[1]
        choices = []
        for _ in range(3):
            choices.append(divpi((x[0]-z[0],x[1]-z[1])))
            z = rotate(z)
        v = min(choices,key=size)
        assert 3*size(v)<=2*size(x)
        j -= (y[0]*y[0]-1)//3
        x = v
        steps += 1
    return times(common,y),j%3 if norm(y)==1 else None,steps

def factors(x):
    d,r = 2,[]
    while d*d<=x:
        if not x%d:
            r.append(d)
            while not x%d:
                x //= d
        d += 1
    if x>1:
        r.append(x)
    return r

def phi(n):
    return n-1,n+1,n*n+n+1,n*n-n+1

def con(m):
    return (m,0,0,0,0,0)

def rel(n):
    return (n,-1,0,0,0,0)

def rot(v,i):
    return v[-i:]+v[:-i]

def ev(a,n):
    return sum(x*n**i for i,x in enumerate(a))

def linear(w,vs):
    return tuple(sum(c*x for c,x in zip(w,row)) for row in zip(*vs))

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def conv(a,b):
    return linear(b,[rot(a,i) for i in range(6)])

def tr(a):
    return 2*a[0]-a[1]

ROOTS = ((1,0),(0,1),(-1,-1))

def inv6(x,y,a,b):
    return tuple(x+(-1)**i*y+tr(times(a,ROOTS[-i%3]))+(-1)**i*tr(times(b,ROOTS[-i%3])) for i in range(6))

def split(v):
    def part(s):
        return tuple(sum(c*s**i*ROOTS[i%3][k] for i,c in enumerate(v)) for k in range(2))
    return ev(v,1),ev(v,-1),part(1),part(-1)

def exact(x,y):
    a,b = y
    t = times(x,(a-b,-b))
    h = norm(y)
    assert all(z%h==0 for z in t)
    return tuple(z//h for z in t)

def triangular(rows):
    a = [list(v) for v in rows]
    for i in range(6):
        for j in range(i+1,len(a)):
            while a[j][i]:
                q = a[i][i]//a[j][i]
                a[i],a[j] = a[j],sub(a[i],(q*x for x in a[j]))
        if a[i][i]<0:
            a[i] = tuple(-x for x in a[i])
        assert a[i][i]>0
        for j in range(i):
            q = (2*a[j][i]+a[i][i])//(2*a[i][i])
            a[j] = sub(a[j],(q*x for x in a[i]))
    return a[:6]

def det(rows):
    a = [[Fraction(x) for x in r] for r in rows]
    d = 1
    for i in range(6):
        j = next(j for j in range(i,6) if a[j][i])
        a[i],a[j] = a[j],a[i]
        d *= a[i][i]
        for k in range(i+1,6):
            q = a[k][i]/a[i][i]
            a[k] = sub(a[k],(q*x for x in a[i]))
    return abs(d)

def close(v,rows):
    # 解转置系统，按各坐标最近整数消去。
    a = [list(map(Fraction,(*r,x))) for r,x in zip(zip(*rows),v)]
    for i in range(6):
        j = next(j for j in range(i,6) if a[j][i])
        a[i],a[j] = a[j],a[i]
        a[i] = [x/a[i][i] for x in a[i]]
        for k in range(6):
            if k!=i:
                q = a[k][i]
                a[k] = sub(a[k],(q*x for x in a[i]))
    w = tuple(round(r[-1]) for r in a)
    z = sub(v,linear(w,rows))
    assert max(map(abs,z))<=3*max(abs(x) for r in rows for x in r)
    return z,w

class Lattice:
    def __init__(self,n,parts):
        self.n = n
        self.M = prod(parts)
        assert all(u>0 and v%u==0 for u,v in zip(parts,phi(n)))
        f,g,h,k = parts
        a = eisen((n,-1),(h,0))[0]
        b = eisen((n,1),(k,0))[0]
        assert norm(a)==h and norm(b)==k
        self.H2 = max(f*f,g*g,h,k)
        self.alpha = inv6(f,g,a,b)
        self.rot = [rot(self.alpha,i) for i in range(6)]
        assert ev(self.alpha,n)%self.M==0
        assert det(self.rot)==6**6*self.M
        rows = []
        for v in [con(self.M)]+[rot(rel(n),i) for i in range(6)]:
            x,y,u,w = split(v)
            assert x%f==y%g==0
            rows.append((x//f,y//g,*exact(u,a),*exact(w,b)))
        t = triangular(rows)
        assert prod(t[i][i] for i in range(6))==72
        self.basis = []
        for i,r in enumerate(t):
            assert 6%r[i]==0 and all(abs(x)<=3 for x in r[i+1:])
            v = inv6(f*r[0],g*r[1],times(a,r[2:4]),times(b,r[4:]))
            assert all(x%6==0 for x in v)
            self.basis.append(tuple(x//6 for x in v))
        assert det(self.basis)==self.M
        assert all(ev(v,n)%self.M==0 for v in self.basis)
        assert all(x*x<=49*self.H2 for v in self.basis for x in v)
        self.beta,u = close(con(self.M),self.rot)
        self.gamma,w = close(rel(n),self.rot)
        assert conv(self.alpha,u)==sub(con(self.M),self.beta)
        assert conv(self.alpha,w)==sub(rel(n),self.gamma)
        self.tests = (self.alpha,self.beta,self.gamma)

    def short(self,x):
        v = close(con(x),self.rot)[0]
        assert (ev(v,self.n)-x)%self.M==0
        return v

    def projection(self):
        Q = self.n**6-1
        out = self.tests[:1 if gcd(Q//self.M,6)==1 else 2]
        assert gcd(Q,*(ev(a,self.n) for a in out))==self.M
        return out

def audit(limit):
    print("index",det([(x,y,*a,*b) for x,y,a,b in (split(rot(con(1),i)) for i in range(6))]))
    count = 0
    for n in range(5,limit+1):
        if gcd(n,6)!=1:
            continue
        for parts in product(*[sorted(set((1,x,gcd(x,72),x//gcd(x,72)))) for x in phi(n)]):
            L = Lattice(n,parts)
            L.projection()
            count += 1
    print("bases",count)
    for n in (5,7,11,13,25,35,97,125,1651):
        l = Lattice(n,(1,1,1,1))
        print("bad6",n,gcd(n**6-1,ev(l.alpha,n)),l.projection())
    assert gcd(5**6-1,ev(Lattice(5,(1,1,1,1)).alpha,5))>1

if __name__=="__main__":
    import sys
    audit(int(sys.argv[1]))
