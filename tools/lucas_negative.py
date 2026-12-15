"""第三十二轮。计数对象为基环算术图和上一轮的指定串行往返模拟。"""
from collections import Counter
from random import Random
from lucas_balance import execute
from lucas_pi import Gate

N = 17310213343266618525358315567
S, K, M = 4, 15, 227882952477461


class Minus(Gate):
    def bill(self):
        depth, sq, mul, _, inv, steps, peak, size = self.stats()
        b = self.n.bit_length()
        trips = 2*size + 2*b*(sq+mul) + 6*steps
        return sq, mul, depth, peak, trips, 4*97*(b+2)*trips, inv, steps

    def triple(self, x):
        return self.plus(self.plus(x,x),x)

    def trace0(self, x2):
        return self.sub(self.sub(self.o,self.two),self.plus(x2,x2))

    def small(self, x, d):
        # 先消掉小模数余数，再短除。只用于 2、6 或固定起点的 2、6。
        v = self.v[x]
        h = next(i for i in range(d) if (v+i*self.n)%d == 0)
        return self.op("div"+str(d),x,val=(v+h*self.n)//d)

    def project(self, word, m, mode, slim):
        a, = self.read((word,))
        p, s, t = self.plus, self.sub, self.mul
        j = m//2
        if mode == "fixed":
            if word:
                raise ValueError("固定入口")
            u = v = iu = iv = self.i
        else:
            h = self.triple(t(a,a))
            d = s(self.i,h)
            c0, aa = p(self.i,h), p(a,a)
            c, e = p(c0,self.triple(aa)), p(c0,aa)
            if mode == "D" and j:
                ce = t(c,e)
                h = self.inv(t(d,ce))
                u = t(c,t(ce,h))
                f = t(t(d,d),h)
                iu = t(e,f)
                if not slim:
                    iv = t(c,f)
            else:
                h = self.inv(d)
                u = t(c,h)
                if not slim:
                    v = t(e,h)
        if not j:
            return (u,) if slim else (u,v)
        T = self.trace0(t(u,u))
        if mode == "S":
            x,y = self.i,T
            for bit in bin(j)[3:]:
                cross = t(p(y,x),s(y,x))
                if bit=="1":
                    x,y = cross,t(y,s(t(T,y),p(x,x)))
                else:
                    x,y = t(x,s(p(y,y),t(T,x))),cross
            U = t(u,s(y,x))
            return (U,) if slim else (U,t(v,p(y,x)))
        x,y = T,s(t(T,T),self.two)
        for bit in bin(j)[3:]:
            cross = s(t(x,y),T)
            if bit=="1":
                x,y = cross,s(t(y,y),self.two)
            else:
                x,y = s(t(x,x),self.two),cross
        def recover(a, b, h):
            v = s(self.o,a)
            return self.small(v if mode=="fixed" else t(v,b),h)
        U = recover(p(y,x),iu,2)
        return (U,) if slim else (U,recover(s(y,x),iv,6))

    def chart(self, a):
        p,t=self.plus,self.mul
        h = self.triple(t(a,a))
        return p(p(self.i,h),self.triple(p(a,a))),self.sub(self.i,h)

    def pack(self, data):
        # 整体变号保持迹。合数上的分母非单位直接失败。
        u,v=data
        if self.equal(u,self.sub(self.o,self.i)):
            u,v=self.sub(self.o,u),self.sub(self.o,v)
        a=self.mul(self.sub(v,self.i),self.inv(self.plus(u,self.i)))
        c,d=self.chart(a)
        if not self.equal(self.mul(d,u),c):
            raise ValueError("编码")
        return (a,)

    def unpack(self, a):
        c,d=self.chart(a)
        return (self.mul(c,self.inv(d)),)

    def verify(self, data, sh, k, parallel):
        p, s, t = self.plus,self.sub,self.mul
        u = t(data[0],data[0])
        if len(data)==2:
            v = t(data[1],data[1])
            if not self.equal(p(u,self.two),self.triple(v)):
                raise ValueError("范数")
        x = self.trace0(u)
        for _ in range(sh-1):
            x = s(t(x,x),self.two)
        seven = p(self.triple(self.two),self.i)
        dbl = p(seven,seven)
        for _ in range(k-1):
            y = t(x,x)
            if parallel:
                # 三层四乘积。七倍小常数用固定加法链。
                xx = p(x,x)
                four = p(xx,xx)
                x = s(t(t(x,y),p(t(s(y,seven),y),dbl)),s(p(four,four),x))
            else:
                x = t(x,s(t(p(t(s(y,seven),y),dbl),y),seven))
        if not self.equal(p(t(x,s(s(t(x,x),x),self.two)),self.i),self.o):
            raise ValueError("七部")


def run(n,sh,k,m,word=0,mode="D",slim=False,cert=None,terminal=True,parallel=False,packed=False):
    if slim and packed:
        raise ValueError("接口冲突")
    g = Minus(n)
    pre = ()
    l = (1<<sh)*7**k
    try:
        if not (n>1 and sh>=3 and k>=1 and m>0 and m%2 and n+1==l*m and n%3==1):
            raise ValueError("形状")
        if cert is None:
            if not 0<=word<n:
                raise ValueError("越界")
            data = g.project(word,m,mode,slim)
            pre = g.bill()
        else:
            if len(cert)!=2-int(slim or packed):
                raise ValueError("长度")
            data = g.read(cert)
        if packed and cert is not None:
            g.verify(g.unpack(data[0]),sh,k,parallel)
        else:
            g.verify(data,sh,k,parallel)
            if packed:
                data=g.pack(data)
        if terminal:
            if slim:
                r = (m-1)//(l-1)
                if r>3 or any(m==a*b*l+b-a for a in range(1,r+1) for b in range(1,r//a+1)):
                    raise ValueError("短商")
            elif n>=(6*l+1)*(l-1):
                raise ValueError("窗口")
        if cert is None:
            for i in data:
                g.op("out",i)
        return g.raw(data),"过",g.bill(),pre
    except ValueError as e:
        return None,str(e),g.bill(),pre


def bench():
    rng = Random(731)
    b = N.bit_length()
    tape = [tuple(rng.getrandbits(b) for _ in range(3)) for _ in range(192)]
    print("固定",run(N,S,K,M,mode="fixed"))
    c,_,bill,pre = run(N,S,K,M,6546308090772107715648873008,parallel=True)
    print("三层七倍",c,bill,run(N,S,K,M,cert=c,parallel=True)[2])
    for mode,slim in [("E",False),("S",False),("D",False),("D",True),("单字",False)]:
        packed=mode=="单字"
        counts,cost,fees = Counter(),Counter(),Counter()
        peak = 0
        for j,(a,w,z) in enumerate(tape):
            if mode=="E":
                cert,key,bill,pre,_ = execute(N,"E",a,w,z)
            else:
                cert,key,bill,pre = run(N,S,K,M,a,'D' if packed else mode,slim,packed=packed)
            counts[key]+=1
            cost[key]+=bill[5]
            fees[key]+=sum(bill[:2])
            peak = max(peak,bill[3])
            if cert:
                if mode=="E":
                    out = execute(N,"E",certificate=cert)
                else:
                    out = run(N,S,K,M,slim=slim,cert=cert,packed=packed)
                assert out[0]==cert
                if counts[key]==1 or a==6546308090772107715648873008:
                    print(mode,slim,j,a,cert,"前",pre,"生成",bill,"验",out[2])
        print(mode,slim,"峰",peak,dict(counts),dict(cost),dict(fees),"均摊",sum(cost.values())//counts["过"],
              sum(fees.values())/counts["过"])


if __name__=="__main__":
    bench()
