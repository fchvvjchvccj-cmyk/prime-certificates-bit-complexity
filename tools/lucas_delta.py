"""第三十三轮。出现分母退化时也执行完整差商，费用沿用固定往返模拟。"""
from random import Random
from collections import Counter
from lucas_negative import N,S,K,M,Minus,run

G = 88202695
H = 1291814
L = (1<<S)*7**K
assert M==2*G*H+1==3*L+197


class Graph(Minus):
    def double(self,x):
        return self.sub(self.mul(x,x),self.two)

    def thrice(self,x):
        return self.mul(x,self.sub(self.double(x),self.i))

    def seven(self,x):
        u=self.double(x)
        v=self.mul(x,self.sub(u,self.i))
        w=self.double(u)
        return self.sub(self.mul(v,w),x),v,w

    def delta(self,x,y):
        m,p,s=self.mul,self.plus,self.sub
        a=p(x,y)
        t,v=m(a,a),m(x,y)
        h=s(t,v)
        seven=p(self.triple(self.two),self.i)
        q=m(h,s(h,seven))
        tv=m(t,v)
        r=m(h,p(q,p(seven,seven)))
        return p(s(r,seven),m(tv,p(s(seven,p(h,h)),v)))

    def pair(self,data):
        x,y=data
        u=self.mul(x,x)
        if not self.equal(self.plus(u,self.two),self.triple(self.mul(y,y))):
            raise ValueError("范数")
        return u

    def direct(self,data,packed):
        if packed:
            u,=self.unpack(data[0])
            u2=self.mul(u,u)
        else:
            u2=self.pair(data)
        r=self.trace0(u2)
        for _ in range(S-1):
            r=self.double(r)
        for _ in range(K-1):
            r=self.seven(r)[0]
        d7,d3,d4=self.seven(r)
        d11=self.sub(self.mul(d7,d4),d3)
        d49=self.seven(d7)[0]
        d99=self.thrice(self.thrice(d11))
        d98=self.double(d49)
        b=self.sub(self.mul(d98,d99),r)
        a=d49
        for _ in range(K-2):
            a=self.seven(a)[0]
        a=self.thrice(a)
        for _ in range(S):
            a=self.double(a)
        check=self.delta(a,self.sub(self.o,b))
        if not self.equal(check,self.o):
            raise ValueError("差商")

    def partial(self,data):
        # 两个点无须证明来源。以第一个范数为负二的元素乘第二个比值的 H 次幂。
        p,s,m=self.plus,self.sub,self.mul
        u,v,x,y=data
        self.pair((u,v))
        x2=self.pair((x,y))
        T=self.trace0(x2)
        a,b=self.i,T
        for bit in bin(H)[3:]:
            cross=m(p(b,a),s(b,a))
            if bit=="1":
                a,b=cross,m(b,s(m(T,b),p(a,a)))
            else:
                a,b=m(a,s(p(b,b),m(T,a))),cross
        coeff=s(m(u,p(x2,self.i)),self.triple(m(v,m(x,y))))
        U=p(m(u,b),m(coeff,a))
        self.verify((U,),S,K,False)

    def partial_delta(self,data):
        # 两个投影点无需绑定。指数一偶一奇，两个分支均能恢复负二范数。
        def base(pair):
            r=self.trace0(self.pair(pair))
            for _ in range(S-1):
                r=self.double(r)
            for _ in range(K-1):
                r=self.seven(r)[0]
            return r
        b=base(data[:2])
        u=base(data[2:])
        x,y=u,self.double(u)
        for bit in bin(H)[3:]:
            cross=self.sub(self.mul(x,y),u)
            if bit=="1":
                x,y=cross,self.double(y)
            else:
                x,y=self.double(x),cross
        if not self.equal(self.delta(self.double(x),self.sub(self.o,b)),self.o):
            raise ValueError("差商")

    def lower(self):
        # 固定曲线点取 (71,41)，等于原始固定点七次投影的整体负号。
        # 常数的二进制制作也计入节点。
        def nat(i):
            a=self.i
            for digit in bin(i)[3:]:
                a=self.plus(a,a)
                if digit=="1":
                    a=self.plus(a,self.i)
            return a
        u,v=nat(71),nat(41)
        T=self.trace0(self.mul(u,u))
        x,y=T,self.double(T)
        for bit in bin(M//2)[3:]:
            cross=self.sub(self.mul(x,y),T)
            if bit=="1":
                x,y=cross,self.double(y)
            else:
                x,y=self.double(x),cross
        return self.small(self.sub(self.o,self.plus(y,x)),142),self.small(self.sub(x,y),246)


def execute(mode,a=0,cert=None):
    if mode=="A":
        return run(N,S,K,M,a,cert=cert)
    g=Graph(N)
    nwords={"B":2,"C":1,"D":4,"D2":4,"E":0,"F":2,"F0":2}[mode]
    pre=()
    try:
        if cert is not None:
            if len(cert)!=nwords:
                raise ValueError("长度")
            data=g.read(cert)
        else:
            if mode in ("B","C","D","D2") and not 0<=a<N:
                raise ValueError("越界")
            if mode=="B":
                data=g.project(a,1,"D",False)
            elif mode=="C":
                data=g.read((a,))
            elif mode=="E":
                data=()
            elif mode=="F":
                data=g.lower()
            elif mode=="F0":
                data=g.project(0,M,"fixed",False)
            else:
                data=g.project(a,1,"D",False)+g.project(a,G,"D",False)
            pre=g.bill()
        if mode=="D":
            g.partial(data)
        elif mode=="D2":
            g.partial_delta(data)
        elif mode in ("F","F0"):
            drop=int(mode=="F")
            g.verify(data,S,K-drop,False)
            h=7**drop
            l=L//h
            H0,c=3*h*h,197*h
            if not (N+1==l*(H0*l+c) and H0*l+c+6<(6*l+1)*c
                    and H0*l+c+c*(l-1)<l*(l-1)):
                raise ValueError("短商")
        else:
            g.direct((g.i,g.i) if mode=="E" else data,mode=="C")
        if N>=(6*L+1)*(L-1):
            raise ValueError("窗口")
        if cert is None:
            for i in data:
                g.op("out",i)
        return g.raw(data),"过",g.bill(),pre
    except ValueError as err:
        return None,str(err),g.bill(),pre


def bench():
    rng=Random(731)
    tape=[tuple(rng.getrandbits(94) for _ in range(3)) for _ in range(192)]
    for mode in ("A","B","C","D","D2","E","F0","F"):
        counts,fees,products=Counter(),Counter(),Counter()
        samples=tape if mode in ("A","B","C","D","D2") else [(0,0,0)]
        for idx,(a,_,_) in enumerate(samples):
            cert,key,bill,pre=execute(mode,a)
            counts[key]+=1
            fees[key]+=bill[5]
            products[key]+=sum(bill[:2])
            if cert is not None:
                v=execute(mode,cert=cert)
                assert v[0]==cert
                if idx in (0,44) and (idx==44 or len(samples)==1):
                    print(mode,"证",cert,"前",pre,"生",bill,"验",v[2],"合计",
                          sum(bill[:2]+v[2][:2]),bill[5]+v[2][5])
                    for title,bv in [("生成",bill),("外验",v[2])]:
                        # 附加往返涵盖帧、外带、末端固定形状和清理，逆按最坏半差计。
                        J=bv[4]+6*(189*bv[6]-bv[7])
                        print(title,"上界",J,(4*97*96+4)*(J+32)+16*96+16)
        print(mode,dict(counts),dict(fees),dict(products),sum(fees.values())//counts["过"],flush=True)


if __name__=="__main__":
    bench()
