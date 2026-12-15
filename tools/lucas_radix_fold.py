"""同图双块重放，含符号边界、逐数码乘法、七点插值、物理排程计量。"""
from math import prod
from random import Random
from lucas_radix import WINDOWS,execute,params


def div(t,d):
    q,r=divmod(t,d)
    assert not r
    return q


class Split:
    def __init__(self,k,unit,kind,slow=False):
        self.n,_,a,c=params(k,unit)
        self.k,self.H,self.kind,self.slow=k,k+20,kind,slow
        self.d,self.f,self.z=16*a,16*c,16*a*7**k
        self.R=7**(k//2)
        self.Q=self.z//self.R**2
        self.b=self.n.bit_length()
        self.num=self.trips=self.cycles=0
        self.count=0

    def val(self,p):
        return (p[0]+self.z*p[1])%self.n

    def fold(self,x,y):
        z=self.z
        assert max(abs(x),abs(y))<=14000*z*z
        for _ in range(2):
            a,b=divmod(x,z)
            c,d=divmod(y,z)
            x,y=b+self.d*c,a+d-self.f*c
        assert max(abs(x),abs(y))<=2*z
        return x,y

    def half(self,a,b):
        self.num+=1
        h=(self.k//2+20) if self.kind=="T" else self.H
        assert max(abs(a),abs(b))<7**h
        self.trips+=h+4
        if not self.slow:
            return a*b
        # 原位乘数每次吐出一位，移位与加法共用正扫。数码累加逐趟核对。
        q,x,v=abs(b),abs(a),0
        for _ in range(h):
            q,d=divmod(q,7)
            v+=d*x
            x*=7
            self.cycles+=1
        assert q==0 and v==abs(a*b)
        return -v if (a<0)!=(b<0) else v

    def toom(self,p,q):
        # 正负三以内的七点。先取前差，再以牛顿形式还原整数。
        def at(pair,i):
            (b,a),(d,c)=[divmod(s,self.R) for s in pair]
            return a+i*(b+i*self.Q*(c+i*d))
        ds=[self.half(at(p,i),at(q,i)) for i in range(-3,4)]
        c,f=0,1
        for i in range(7):
            c+=div(ds[0],f)*prod(self.R+3-j for j in range(i))
            f*=i+1
            ds=[y-x for x,y in zip(ds,ds[1:])]
        h,l=divmod(c,self.z**2)
        return l+self.d*h,-self.f*h

    def mult(self,p,q,square):
        x,y=p
        a,b=q
        d,f,m=self.d,self.f,self.half
        if self.kind=="T":
            self.trips+=104+24*self.H
            return self.fold(*self.toom(p,q))
        if square and self.kind in ("F","X"):
            if self.kind=="X":
                u=m(y,2*x-f*y)
                v=div(m(x,f*x+2*d*y)-d*u,f)
                self.trips+=2
                return self.fold(v,u)
            c=x-f//2*y
            h=d+(f//2)**2
            u,v=m(c,y),m(c+y,c+h*y)
            return self.fold(v+(f-1-h)*u,2*u)
        u,v=m(x,a),m(y,b)
        return self.fold(u+d*v,m(x+y,a+b)-u-(1+f)*v)

    def replay(self,g):
        rows=[]
        for i,(op,ids) in enumerate(g.ops):
            self.trips+=16
            vs=[rows[j] for j in ids]
            if op in ("S","M"):
                p=self.mult(*vs,op=="S")
            elif op in ("linear","+","-"):
                coeff=g.coeff[i] if op=="linear" else (1,1 if op=="+" else -1)
                p=self.fold(*(sum(a*t for a,t in zip(coeff,column)) for column in zip(*vs)))
            elif op=="div2":
                x,y=vs[0]
                if x%2:
                    x+=self.f*7**self.k-1
                    y+=7**self.k
                if y%2:
                    x+=self.z
                    y-=1
                p=self.fold(div(x,2),div(y,2))
            elif op in ("zero","one","in","inv"):
                y,x=divmod(g.v[i],self.z)
                p=x,y
                if op=="inv":
                    self.trips+=12*(2*self.b+1)+8*self.b+64
            elif op=="copy":
                p=vs[0]
            else:
                assert op in ("test","out","live")
                p=0,0
            assert self.val(p)==g.v[i],(op,i)
            rows.append(p)
        assert g.stats()[6]<=24
        if self.slow:
            assert self.cycles==self.num*((self.k//2+20) if self.kind=="T" else self.H)
        # 统一附加装卸、进制转换和输入形状重建。此处不含证书之外的随机搜索。
        b=self.b
        m=self.trips+64*b+128
        width=385*2*self.H
        return self.num,self.trips,m,4*width*m,(4*width+4)*m+24*(b+2)+64


def parallel(g,s,k):
    # 同深度门先一起准备，再一起折叠。低深度线性节点仍保持拓扑序。
    seq=sorted(range(len(g.ops)),key=lambda i:(g.depth[i],g.ops[i][0] not in ("S","M")))
    load={}
    last={}
    for j,i in enumerate(seq):
        name,ids=g.ops[i]
        if name in ("S","M"):
            load[g.depth[i]]=load.get(g.depth[i],0)+(2 if name=="S" else 3)
        for t in ids:
            last[t]=j
    live=set()
    peak=0
    for j,i in enumerate(seq):
        _,ids=g.ops[i]
        assert set(ids)<=live
        live.add(i)
        peak=max(peak,len(live))
        live.difference_update(t for t in (*ids,i) if last.get(t,j)==j)
    assert peak<=24
    batch=sum((v+5)//6 for v in load.values())
    m=s[2]-(s[0]-batch)*(k+20)
    return peak,max(load.values()),batch,m,(4*385*2*(k+20)+4)*m+24*(g.n.bit_length()+2)+64


def report(k,u):
    print("窗口",k,u,params(k,u)[0].bit_length(),flush=True)
    for row,mode,kind in (("E","A","E"),("F","A","F"),("X","A","X"),("B","B","F"),
                          ("C","C","F"),("D","D","F"),("G","G","F"),("H","H","F"),
                          ("I","I","F"),("K","K","F"),("J","J","F"),("T","I","T")):
        v,g,key=execute(k,u,mode)
        _,w,_=execute(k,u,mode,v or ((0,0) if mode=="B" else (0,)))
        a,b=[Split(k,u,kind,k==15).replay(s) for s in (g,w)]
        print(row,key,a,b,max(a[-1],b[-1]),a[-1]+b[-1],flush=True)
        # 固定三条半宽乘法通道，每个全宽门独立占用一次并行扫描。
        if kind=="F":
            par=[]
            for z,s in ((g,a),(w,b)):
                h=k+20
                m=s[2]-(s[0]-sum(z.bill()[:2]))*h
                par.append((m,(4*385*2*h+4)*m+24*(z.n.bit_length()+2)+64))
            print("并",row,*par,par[0][1]+par[1][1],flush=True)
            if mode in "ADGHIJK":
                v1,v2=parallel(g,a,k),parallel(w,b,k)
                print("六",row,v1,v2,v1[-1]+v2[-1],flush=True)


def boundary():
    rng=Random(361214)
    for k,u in WINDOWS:
        for kind in "EFXT":
            r=Split(k,u,kind,True)
            z=r.z
            data=[-2*z,-z-1,-z,-1,0,1,z-1,z,2*z]
            for x in data:
                for y in data:
                    p=x,y
                    q=rng.randint(-2*z,2*z),rng.randint(-2*z,2*z)
                    for a in (p,q):
                        w=r.mult(p,a,p==a)
                        assert r.val(w)==r.val(p)*r.val(a)%r.n
            print("边界",k,u,kind,r.num,r.cycles)


if __name__=="__main__":
    boundary()
    for row in WINDOWS+[(532,False)]:
        report(*row)
