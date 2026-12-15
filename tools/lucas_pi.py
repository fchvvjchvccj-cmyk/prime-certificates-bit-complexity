"""第三十轮。分圆六坐标对照、三次迹曲面、无分母方向和单差验证。"""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from math import gcd, isqrt
from race_gauss_fixed import shape, finish, LOGS
with redirect_stdout(StringIO()):
    import race_gauss as ref


class Gate:
    """节点保存标准模剩余，另记乘法依赖深度。逆是单独收费的二进制扩展欧几里得。"""
    def __init__(self, n):
        self.n = n
        self.ops, self.v, self.depth = [], [], []
        self.cnt = Counter()
        self.o, self.i = self.op("zero"), self.op("one", val=1)
        self.two = self.plus(self.i, self.i)

    def op(self, name, *args, val=0):
        self.ops.append((name, args))
        self.cnt[name] += 1
        self.v.append(val % self.n)
        self.depth.append(max((self.depth[i] for i in args), default=0)+int(name in ("S", "M")))
        return len(self.v)-1

    def scalar(self, a):
        return a, self.o, self.o

    def plus(self, a, b):
        return self.op("+", a, b, val=self.v[a]+self.v[b])

    def sub(self, a, b):
        return self.op("-", a, b, val=self.v[a]-self.v[b])

    def mul(self, a, b):
        return self.op("S" if a == b else "M", a, b, val=self.v[a]*self.v[b])

    def inv(self, a):
        x, y, u, w = self.v[a], self.n, 1, 0
        while x:
            if x % 2 and y % 2:
                if x < y:
                    x, y, u, w = y, x, w, u
                x, u = x-y, (u-w) % self.n
            if y % 2 == 0:
                x, y, u, w = y, x, w, u
            x, u = x//2, (u+(u % 2)*self.n)//2
            self.cnt["half"] += 1
        j = self.op("inv", a, val=w)
        if not self.equal(self.mul(a, j), self.i):
            raise ValueError("非单位")
        return j

    def equal(self, a, b):
        self.op("test", a, b)
        return self.v[a] == self.v[b]

    def raw(self, x):
        return tuple(self.v[j] for j in x)

    def read(self, values):
        if not all(type(i) is int and 0 <= i < self.n for i in values):
            raise ValueError("越界")
        return tuple(self.op("in", val=i) for i in values)

    def add(self, x, y):
        return tuple(map(self.plus, x, y))

    def minus(self, x, y):
        return tuple(map(self.sub, x, y))

    def scale(self, x, a):
        return tuple(self.mul(i, a) for i in x)

    def sig(self, x):
        self.cnt["sig"] += 1
        a, b, c = x
        return self.plus(self.sub(a, self.plus(b, b)), self.plus(c, self.plus(c, c))), self.sub(self.o, c), self.sub(b, c)

    def trace(self, x):
        a, b, c = x
        d = self.plus(a, c)
        return self.sub(self.plus(self.plus(d, self.plus(d, d)), self.plus(c, c)), b)

    def sq(self, x):
        self.cnt["sq"] += 1
        a, b, c = x
        m, p, s = self.mul, self.plus, self.sub
        d = p(c, c)
        h, q, r, v = m(c,c), m(b,p(a,d)), m(a,s(a,b)), m(s(p(a,b),d),p(b,d))
        e = p(h,h)
        return s(p(r,q),h), s(p(q,q),h), p(s(v,q),p(h,p(e,p(e,e))))

    def times(self, x, y):
        self.cnt["times"] += 1
        a,b,c = x
        d,e,f = y
        m,p,s = self.mul,self.plus,self.sub
        u,v,w = m(a,d),m(b,e),m(c,f)
        r = s(s(m(p(a,b),p(d,e)),u),v)
        h = s(s(m(p(a,c),p(d,f)),u),w)
        t = s(s(m(p(b,c),p(e,f)),v),w)
        return s(p(u,t),w),s(p(r,p(t,t)),w),p(s(p(h,v),t),p(w,p(w,w)))

    def norm(self, x):
        y = self.sig(x)
        return self.times(self.times(x,y),self.sig(y))[0]

    def lift(self, v):
        # 方向从节点 (2,2,2) 出发。系数由二次项除三次项得到。
        t = self.trace(v)
        h = self.trace(self.sq(v))
        q = self.sub(self.plus(h,h),self.mul(t,t))
        return self.add(self.scalar(self.two), self.scale(v,self.mul(q,self.inv(self.norm(v)))))

    def sample(self, z):
        j, = self.read((z,))
        r = self.mul(j,j)
        c = self.plus(r,self.i)
        g = self.sub(self.o,j)
        d = (c,g,self.o)
        w = (self.sub(g,self.i),j,self.o)
        u = self.sq(w)
        t = self.plus(self.two,self.two)
        v = self.times(self.times(u,(self.sub(self.o,t),self.o,self.i)),self.sig(self.sig(d)))
        # 直接使用原始分母的范数，方向在个别种子上会穿过节点。
        return self.add(self.scalar(self.two), self.scale(v,self.inv(self.norm(d))))

    def mark(self, x):
        return self.equal(self.trace(self.sq(x)), self.plus(self.norm(x), self.plus(self.two,self.two)))

    def pi(self, x, star=False):
        # 先算相邻两项积，再旋转得到第三个交叉项。
        y = self.sig(x)
        if star:
            y = self.sig(y)
        t = self.times(x,y)
        w = self.sig(t)
        if not star:
            w = self.sig(w)
        return self.minus(self.minus(self.times(x,t),w),y)

    def dbl(self, x):
        return self.minus(self.sq(x),self.scalar(self.two))

    def seven(self, x):
        a = self.sq(x)
        u = self.plus(self.plus(self.two,self.two),self.plus(self.two,self.i))
        v = self.times(self.minus(a,self.scalar(u)),a)
        v = self.times(self.add(v,self.scalar(self.plus(u,u))),a)
        return self.times(self.minus(v,self.scalar(u)),x)

    def power(self, x, e):
        a, b = x, self.dbl(x) if e>1 else x
        for bit in bin(e)[3:]:
            c = self.minus(self.times(a,b),x)
            a,b = (self.dbl(a),c) if bit=="0" else (c,self.dbl(b))
        return a

    def pack(self, x):
        v = self.minus(x,self.scalar(self.two))
        for j in range(3):
            if not self.equal(v[j],self.o):
                h = self.inv(v[j])
                return j,tuple(self.mul(v[i],h) for i in range(3) if i!=j)
        raise ValueError("无图册")

    def unpack(self, j, w):
        if j not in (0,1,2) or len(w)!=2:
            raise ValueError("非法图册")
        v = list(w)
        v.insert(j,self.i)
        return self.lift(tuple(v))

    def target(self, x, signed):
        # 第一个平方锁定第七次根，后检查三个符号之和。
        r = self.dbl(x)
        t = (self.o,self.i,self.o)
        for j in range(3):
            u = self.dbl(t)
            if all([self.equal(a,b) for a,b in zip(r,u)]):
                inv = self.minus(self.add(self.sq(t),t),self.scalar(self.two))
                f = self.trace(self.times(x,inv))
                if signed:
                    return self.equal(f,self.sub(self.o,self.i))
                return self.equal(f,self.plus(self.two,self.i))
            t = self.sig(t)
        return False

    def stats(self):
        last = {i:j for j,(_,args) in enumerate(self.ops) for i in args}
        live, peak = set(),0
        for j,(_,args) in enumerate(self.ops):
            assert set(args)<=live
            live.add(j)
            peak = max(peak,len(live))
            for i in set((*args,j)):
                if last.get(i,j)==j:
                    live.discard(i)
        c = self.cnt
        return (max(self.depth),c["S"],c["M"],c["sig"],c["inv"],c["half"],peak,len(self.ops))

def params(n):
    if n<=1 or n%14!=13:
        raise ValueError("形状")
    a,b,m = shape(n)
    k = 0
    while b>1:
        b //= 7
        k += 1
    return a,k,m


def onegap(n,l):
    # 正向因子为 1 模 l，反向因子为负一模 l。
    lo,hi = (l-1)-n//(l-1), n//(l+1)-(l+1)
    stride = 2*l*l
    for d in range(lo+(n-1-lo)%stride,hi+1,stride):
        if abs(d)>=n-1:
            continue
        v = d*d+4*n
        if isqrt(v)**2==v:
            return False
    return True


def end(g,x,mode):
    a,k,_ = params(g.n)
    if not g.mark(x):
        return False
    for _ in range(k-1):
        x = g.seven(x) if mode=="A" else g.pi(x)
    if mode=="C":
        # 纯七幂只用 2 倍奇模。入口限定二进赋值恰为一，方便直接复用原双差。
        return a==2 and g.target(x,False) and not finish(g.n)[0]
    for _ in range(a.bit_length()-2):
        x = g.dbl(x)
    return g.target(x,True) and onegap(g.n,a*7**k)


def choose(n):
    for l in ref.AUX:
        if n%l and LOGS[l][n%l]%7:
            u = ref.mul(ref.U[l],ref.sig(ref.U[l],-2))
            return ref.get(ref.trace(u),l**10,n)
    raise ValueError("表未中")


def run(n,mode,z=None,cert=None):
    g = Gate(n)
    try:
        a,k,m = params(n)
        if mode=="C" and a!=2:
            raise ValueError("纯七幂基准只计二进赋值一")
        if cert is None:
            x = g.read(choose(n)) if mode=="C" else g.sample(z)
            if m>1:
                x = g.power(x,m)
            for _ in range(1 if mode=="A" else k-int(mode=="C")):
                x = g.pi(x,True)
            if mode=="D":
                j,w = g.pack(x)
            else:
                j,w = 0,x
            stage = g.stats()
            for i in w:
                g.op("out",i)
        else:
            j,u = cert
            w = g.read(u)
            stage = ()
        if mode=="D":
            y = g.unpack(j,w)
        else:
            if j!=0 or len(w)!=3:
                raise ValueError("非法迹")
            y = w
        ok = end(g,y,mode)
        return ((j,g.raw(w)) if ok else None),stage,g.stats()
    except ValueError:
        return None,(),g.stats()


def oracle(p,z):
    # 独立六坐标计算，分母逆利用 p 次 Frobenius 与三次共轭范数。
    a,k,m = params(p)
    r = ref.add(ref.scale(z,ref.ONE),ref.scale(-1,ref.z(1)))
    sm = lambda x,j:ref.red(ref.sig(x,j),p)
    times = lambda x,y:ref.mul(x,y,p)
    d = times(r,sm(r,-1))
    f = times(sm(d,2),sm(d,4))
    h = times(f,d)
    assert not any(h[1:])
    u = ref.get(times(times(r,r),f),h[0],p)
    t = times(u,sm(u,-2))
    v = times(times(t,t),sm(t,-4))
    w = ref.power(v,(p+1)//14,p)
    square = times(w,w)
    assert square in [ref.red(ref.z(i),p) for i in range(7)]
    sign = ref.power(w,7,p)
    assert times(sign,sign)==ref.ONE
    return t, square!=ref.ONE, sign!=ref.ONE


def check():
    count = Counter()
    for p in range(13,650,14):
        if not ref.prime(p):
            continue
        bad = joint = 0
        for z in range(p):
            t,hit,sig = oracle(p,z)
            g = Gate(p)
            x = g.sample(z)
            assert g.raw(x)==ref.red(ref.trace(t),p)
            bad += not hit
            joint += hit and sig
            for mode in "ABD":
                cert,_,_ = run(p,mode,z)
                assert bool(cert)==(hit and sig),(p,z,mode,hit,sig)
                if cert:
                    assert run(p,mode,cert=cert)[0]==cert
            count["seeds"] += 1
        assert 7*bad<=6*(p+1) and (7*(bad+1)-(p+1))**2<=576*p
        count["primes"] += 1
        count["joint"] += joint
    for n in range(13,8000,14):
        if shape(n)[0]==2 and any(n%l and LOGS[l][n%l]%7 for l in ref.AUX):
            c,_,_ = run(n,"C")
            assert bool(c)==ref.prime(n),n
            count["table"] += 1
    for n in (27,55,125):
        for i in range(3):
            for u in range(n):
                for v in range(n):
                    assert not run(n,"D",cert=(i,(u,v)))[0]
                    count["malicious"] += 1
    print(count,flush=True)


def clock(b):
    N = (b+16385)//16384
    W = (9*16384+3)*N+1
    for t in (288*N,b//2-3):
        print("Clock",b,N,t,b+W+25+4*W*t,b+W+14+(4*W-1)*t)


def bench(k,s):
    n = 2**s*7**k-1
    print("n",n,n.bit_length(),k,s)
    for z in range(1,128):
        if run(n,"B",z)[0]:
            break
    else:
        raise ValueError("前缀没有命中")
    print("seed",z)
    for mode in ("ABCD" if s==1 else "ABD"):
        cert,stage,cost = run(n,mode,z)
        if not cert:
            print(mode,"未中")
            continue
        v,_,fee = run(n,mode,cert=cert)
        assert v==cert
        print(mode,stage,cost,fee,flush=True)


if __name__=="__main__":
    bench(80,1)
    bench(78,11)
    clock(2**21)
    check()
