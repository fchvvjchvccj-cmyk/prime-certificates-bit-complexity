"""第三十一轮。实际算术图和同一目标的五种证书，负侧特化 f=6。"""
from collections import Counter
from math import gcd
from random import Random
from lucas_pi import Gate, ref, params
from lucas_seventh import seventh, jac


def cyclic(a,b):
    return tuple(sum(a[j]*b[(i-j)%3] for j in range(3)) for i in range(3))


def exps(k):
    a,b = (1,0,0),(1,0,0)
    for _ in range(k//2):
        a = cyclic(a,(6,3,-2))
    for _ in range((k-1)//2):
        b = cyclic(b,(6,-2,3))
    if k%2:
        a = cyclic(a,(2,0,-1))
    else:
        b = cyclic(b,(2,-1,0))
    assert sum(a)==7**(k//2) and sum(b)==7**((k-1)//2)
    assert cyclic(a,b)==(2*7**(k-1),0,-7**(k-1))
    return a,b


class Full(Gate):
    def fail(self,s):
        raise ValueError(s)

    def check(self,x,y,s):
        if not all([self.equal(a,b) for a,b in zip(x,y,strict=True)]):
            self.fail(s)

    def const(self,d):
        return tuple(self.i if x==1 else self.o if not x else self.sub(self.o,self.i) for x in ref.z(d))

    def rot(self,x,e):
        self.cnt["rot"] += 1
        y = [self.o]*7
        for i,a in enumerate(x):
            y[i*e%7] = a
        return tuple(self.sub(a,y[-1]) for a in y[:-1])

    def prod(self,x,y):
        c = [self.o]*7
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                if x is y and j<i:
                    continue
                u = self.mul(a,b)
                if x is y and j!=i:
                    u = self.plus(u,u)
                h = (i+j)%7
                c[h] = self.plus(c[h],u)
        return tuple(self.sub(a,c[-1]) for a in c[:-1])

    def fieldnorm(self,x):
        return self.prod(x,self.prod(self.rot(x,2),self.rot(x,4)))

    def mixed(self,u,a):
        out = None
        v = [self.rot(u,(2**i)*(1 if h>=0 else -1)) for i,h in enumerate(a)]
        for j in reversed(range(max(abs(h).bit_length() for h in a))):
            if out is not None:
                out = self.prod(out,out)
            for h,x in zip(a,v):
                if (abs(h)>>j)&1:
                    out = x if out is None else self.prod(out,x)
        return out

    def start(self,v):
        a, = self.read((v,))
        x = (a,self.sub(self.o,self.i))+4*(self.o,)
        d = self.prod(x,self.rot(x,-1))
        u = self.prod(self.rot(d,2),self.rot(d,4))
        den = self.prod(d,u)[0]
        return self.scale(self.prod(self.prod(x,x),u),self.inv(den))

    def balanced(self,y,a,k,mandatory):
        self.check(self.prod(y,self.rot(y,-1)),self.const(0),"单位")
        w = self.mixed(y,tuple(i*(a//2) for i in exps(k)[1]))
        w2 = self.prod(w,w)
        x = self.prod(w2,self.rot(w2,-2))
        if not any(all([self.equal(u,v) for u,v in zip(x,self.const(i))]) for i in range(1,7)):
            self.fail("七部")
        e = self.prod(self.prod(self.prod(w2,w2),w2),w)
        self.check(self.prod(e,e),self.const(0),"十四")
        self.check(self.fieldnorm(e),self.minus((self.o,)*6,self.const(0)),"负号")
        b = self.fieldnorm(w)
        t = self.add(b,self.rot(b,-1))[0]
        r = self.plus(t,self.two)
        if mandatory:
            # 强入口要求每个局部分量都有七部。
            self.inv(r)
        else:
            h = self.add(self.add(e,self.rot(e,2)),self.rot(e,4))[0]
            h = self.plus(h,self.plus(self.two,self.i))
            self.op("gcd",r,h)
            if gcd(self.n,self.v[r],self.v[h])!=1:
                self.fail("联合")
        z = self.fieldnorm(y)
        return self.plus(self.two,self.add(z,self.rot(z,-1))[0])

    def extract(self,x,a,k,need):
        if not self.mark(x):
            self.fail("曲面")
        w = x
        for _ in range(k-1):
            w = self.pi(w)
        for _ in range(a.bit_length()-2):
            w = self.dbl(w)
        t = self.o,self.i,self.o
        r = self.dbl(w)
        for _ in range(3):
            if all([self.equal(i,j) for i,j in zip(r,self.dbl(t))]):
                break
            t = self.sig(t)
        else:
            self.fail("七部")
        e = self.times(w,self.minus(self.add(self.sq(t),t),self.scalar(self.two)))
        if not self.equal(self.trace(e),self.sub(self.o,self.i)):
            self.fail("符号")
        if not need:
            return None
        # π* 在符号上旋转两格，取正号之后的负号原始迹。
        for _ in range(2*(k-1)%3):
            e = self.sig(e)
        h = self.trace(self.times(self.add(e,self.scalar(self.i)),self.sig(x)))
        return self.plus(self.two,self.op("halfmod",h,val=(self.v[h]+self.n*(self.v[h]%2))//2))

    def generate(self,v,a,k,m,full):
        if full:
            return self.mixed(self.start(v),tuple(i*m for i in exps(k)[0]))
        x = self.power(self.sample(v),m)
        for _ in range(k):
            x = self.pi(x,True)
        return x

    def independent(self,w,h):
        # 独立二次环正侧投影，D²=−7。
        i, = self.read((w,))
        y = self.mul(i,i)
        t = self.plus(self.two,self.two)
        u = self.sub(self.plus(t,t),self.i)
        j = self.mul(self.sub(y,u),self.inv(self.plus(y,u)))
        return self.power(self.scalar(self.plus(j,j)),(self.n+1)//h)[0]

    def testpos(self,u,h):
        x = self.scalar(u)
        if not self.equal(self.power(x,h//2)[0],self.sub(self.o,self.two)):
            self.fail("正二")
        self.inv(self.sub(self.power(x,h//7)[0],self.two))
        return self.plus(self.two,u)

    def minus_six(self,r,z):
        # n≡7 模12，负侧 f=6，抽非零标量投影。
        j, = self.read((z,))
        b = self.mul(r,self.mul(j,j))
        t = b
        for bit in bin(((self.n-1)//6-1)//2)[3:]:
            t = self.mul(t,t)
            if bit=="1":
                t = self.mul(t,b)
        return self.mul(j,t)

    def negative(self,r,t):
        a = self.mul(r,self.mul(t,t))
        if not self.equal(self.plus(self.mul(a,a),self.i),a):
            self.fail("负侧")

    def bill(self):
        depth,S,M,_,_,half,peak,num = self.stats()
        b = self.n.bit_length()
        # 半模操作给两趟，联合最大公因数的批处理另列。
        trips = 2*num+2*b*(S+M)+6*half
        return (S,M,depth,peak,trips,4*97*(b+2)*trips)

def execute(n,mode,v=0,w=0,z=1,certificate=None):
    g = Full(n)
    a,k,m = params(n)
    L = a*7**k
    h = L//7**(k//2)
    assert a>=4 and n%12==7
    full = mode in "BCD"
    separate = mode in "ABC"
    words = (6 if full else 3)+1+int(separate)
    stats = Counter()
    prefix = ()
    try:
        if certificate is None:
            if not 0<=v<n or (separate and not 0<=w<n):
                g.fail("越界")
            if mode in "CDE":
                if full and jac(sum(v**i for i in range(7)),n)!=-1:
                    g.fail("二筛")
                if not seventh(v,n,stats):
                    g.fail("七筛")
            y = g.generate(v,a,k,m,full)
            prefix = g.bill()
        else:
            if len(certificate)!=words:
                g.fail("长度")
            y = g.read(certificate[:6 if full else 3])
        r = g.balanced(y,a,k,mode=="D") if full else g.extract(y,a,k,mode=="E")
        data = y
        if separate:
            u = g.independent(w,h) if certificate is None else g.read(certificate[-2:-1])[0]
            r = g.testpos(u,h)
            data += (u,)
        if certificate is None and not 0<z<n:
            g.fail("负越界")
        t = g.minus_six(r,z) if certificate is None else g.read(certificate[-1:])[0]
        g.negative(r,t)
        data += (t,)
        if certificate is None:
            for i in data:
                g.op("out",i)
        # 已有 q≡1 或 n 模 6L，定向后 x≥6L+1，y≥L−1。
        if n>=(6*L+1)*(L-1):
            g.fail("窗口")
        return g.raw(data),"过",g.bill(),prefix,stats
    except ValueError as e:
        return None,str(e),g.bill(),prefix,stats


def experiments(n,runs):
    # 同一条定长随机带。独立正侧另取一个无偏字。
    b = n.bit_length()
    rng = Random(731)
    samples = [(rng.getrandbits(b),rng.getrandbits(b),rng.getrandbits(b)) for _ in range(runs)]
    print("n",n,params(n),flush=True)
    for mode in "ABCDE":
        cost = Counter()
        counts = Counter()
        peak = total = 0
        for v,w,z in samples:
            c,why,bill,prefix,extra = execute(n,mode,v,w,z)
            counts[why] += 1
            cost[why] += bill[-1]
            total += bill[-1]
            peak = max(peak,bill[3])
            if c and counts["过"]==1:
                out = execute(n,mode,certificate=c)
                assert out[0]==c
                print(mode,"seed",v,w,z,"payload",len(c)*b,"prefix",prefix,"gen",bill,"ver",out[2],flush=True)
        print(mode,"peak",peak,"counts",dict(counts),"cost",dict(cost),"normalized",total//max(1,counts["过"]),flush=True)


def short():
    for n in (13,41,97,293,1373):
        if not ref.prime(n) or n%14!=13:
            continue
        a,k,m = params(n)
        for v in range(min(n,120)):
            g = Full(n)
            y = g.generate(v,a,k,m,True)
            w = g.mixed(y,tuple(i*(a//2) for i in exps(k)[1]))
            u = g.raw(g.start(v))
            expect = ref.power(ref.mul(ref.power(u,2,n),ref.sig(u,-4),n),(n+1)//14,n)
            assert g.raw(w)==expect
    print("short ok",flush=True)


if __name__=="__main__":
    short()
    experiments(17310213343266618525358315567,192)
