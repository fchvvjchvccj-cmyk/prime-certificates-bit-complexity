"""七进制双块折叠与逐点核对。循环内部不把双块化成标准模剩余。"""
from random import Random
from lucas_braid import params,Braid,price
from lucas_braid_chain import balanced
from lucas_delta_check import D


class Fold:
    def __init__(self,k,unit):
        self.n,_,a,c=params(k,unit)
        self.d,self.f=16*a,16*c
        self.Z=self.d*7**k
        assert self.Z**2+self.f*self.Z==self.d*(self.n+1)
        self.count=0

    def read(self,x):
        y,x=divmod(x,self.Z)
        return x,y

    def write(self,t):
        return (t[0]+self.Z*t[1])%self.n

    def mulsub(self,x,y,z):
        # 三个半宽乘积与一次带常数系数的折叠。
        u=x[0]*y[0]
        v=x[1]*y[1]
        w=(x[0]+x[1])*(y[0]+y[1])-u-v
        a,b=u+self.d*v-z[0],w-self.f*v-z[1]
        ah,al=divmod(a,self.Z)
        bh,bl=divmod(b,self.Z)
        ch,cl=divmod(al+self.d*bh,self.Z)
        dh,dl=divmod(ah+bl-self.f*bh,self.Z)
        out=cl+self.d*dh,dl+ch-self.f*dh
        assert max(map(abs,out))<=2*self.Z
        self.count+=3
        return out

    def next(self,x):
        f=self.mulsub
        u=f(x,x,(2,0))
        v=f(x,u,x)
        w=f(u,u,(2,0))
        return f(v,w,x)


def compare(h):
    for strategy in ("七倍","对半"):
        g=Braid(params(15,False)[0])
        t,=g.read((17,))
        if strategy=="对半":
            s={1:t}
            for n in sorted(balanced(7**h)):
                a,b=n//2,(n+1)//2
                s[n]=g.double(s[a]) if a==b else g.sub(g.mul(s[a],s[b]),t)
            y=s[7**h]
        else:
            y=t
            for _ in range(h):
                y=g.seven4(y)
        assert g.v[y]==D(17,7**h,g.n)
        g.emit((y,))
        print(h,strategy,price(g))


if __name__=="__main__":
    rng=Random(121435)
    for h in range(2,7):
        compare(h)
    for k,unit in [(15,False),(26,True),(76,False),(76,True)]:
        f=Fold(k,unit)
        for _ in range(32):
            a=rng.randrange(f.n)
            pair=f.read(a)
            for _ in range(2*k-1):
                pair=f.next(pair)
            assert f.write(pair)==D(a,7**(2*k-1),f.n)
        print("折叠",k,unit,f.count,flush=True)
