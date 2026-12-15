"""三十六轮，记录实际执行的算术图。每项小系数透传给双块重放器。"""
from math import gcd
from lucas_braid import Braid,params,price
from lucas_delta_check import D
from lucas_negative_check import power

WINDOWS=[(15,False),(26,True),(35,False),(48,False),(76,True),(76,False)]


def digits(m,p):
    out=[]
    while m:
        m,d=divmod(m+p//2,p)
        out.append(d-p//2)
    return out[::-1]


class Radix(Braid):
    def __init__(self,n):
        super().__init__(n)
        self.coeff={}
        self.digits=[]

    def lin(self,*terms):
        i=super().lin(*terms)
        self.coeff[i]=tuple(a for a,_ in terms)
        return i

    def fifth(self,x,y):
        r=self.mul(x,x)
        s=self.mul(r,r)
        return (self.mul(x,self.lin((16,s),(-20,r),(5,self.i))),
                self.mul(y,self.lin((16,s),(-12,r),(1,self.i))))

    def shift(self,x,y,d):
        if not d:
            return x,y
        a,b={1:(-2,-1),2:(7,4),3:(-26,-15),4:(97,56)}[abs(d)]
        b=b if d>0 else -b
        return self.lin((a,x),(3*b,y)),self.lin((b,x),(a,y))

    def binary(self,m):
        # 保存 v=3y，从而每一位都只有两个平方，且无除三。
        x,v=self.i,self.o
        bits=bin(m)[2:]
        i=min(5,len(bits))
        self.digits=list(map(int,bits[i:]))
        def turn(x,v):
            return self.lin((-2,x),(-1,v)),self.lin((-3,x),(-2,v))
        for _ in range(int(bits[:i],2)):
            x,v=turn(x,v)
        for bit in self.digits:
            r=self.mul(x,x)
            t=self.plus(x,v)
            q=self.mul(t,t)
            x,v=self.lin((2,r),(-1,self.i)),self.lin((1,q),(-4,r),(3,self.i))
            if bit:
                x,v=turn(x,v)
        return self.plus(x,x)

    def project5(self,m,fast=False):
        ds=digits(m,5)
        top=ds.pop(0)
        while fast and ds and 5*top+ds[0]<=48:
            top=5*top+ds.pop(0)
        self.digits=ds
        x,y=self.i,self.o
        while top:
            x,y=self.shift(x,y,min(3,top))
            top-=min(3,top)
        for d in ds:
            x,y=self.shift(*self.fifth(x,y),d)
        return self.plus(x,x)

    def fair(self,k,a,c):
        x,y=self.i,self.o
        for _ in range(a//3):
            x,y=self.shift(x,y,3)
        x,y=self.shift(x,y,a%3)
        for i in range(k):
            x,y=self.boost(x,y)
            if i==k-3:
                x,y=self.shift(*self.shift(x,y,3),1)
            if i==k-2 and c==211:
                x,y=self.shift(x,y,2)
        return self.lin((-4,x),(-6,y))

    def s7(self,x):
        r=self.mul(x,x)
        s=self.mul(r,r)
        z=self.mul(r,s)
        a=self.lin((1,z),(-7,s),(14,r),(-7,self.i))
        b=self.lin((1,z),(-5,s),(6,r),(-1,self.i))
        return self.mul(x,a),b

    def paired(self,x,d):
        # 从同一组小指数取得迹和第二类多项式。
        if d==1:
            return x,self.i
        t,s=self.paired(x,d//2)
        if d%2==0:
            return self.double(t), t if d==2 else self.mul(s,t)
        if d==3:
            y=self.mul(x,x)
            return self.mul(x,self.lin((1,y),(-3,self.i))),self.sub(y,self.i)
        # 奇数步从双倍迹和双倍正弦恢复。固定短链，也显式计入除二。
        u,v=self.double(t),self.mul(s,t)
        y=self.mul(self.lin((1,self.mul(x,x)),(-4,self.i)),v)
        return self.small(self.plus(self.mul(x,u),y),2),self.small(self.plus(u,self.mul(x,v)),2)

    def reverse(self,k,j,a,c):
        # 取两段互不重合的导数乘积，交叉移出常指数。
        x=self.lin((-4,self.i))
        left={}
        t=None
        for i in range(2*k):
            if i in (j,k+j,k-1,2*k-1):
                left[i]=self.op("copy",x,val=self.v[x])
            if i==2*k-1:
                break
            if j<=i<k-1 or k+j<=i<2*k-1:
                x,d=self.s7(x)
                t=d if t is None else self.mul(t,d)
            else:
                x=self.seven4(x)
        A,b=self.paired(left[j],c)
        B,d=self.paired(left[k+j],a)
        U,h=self.paired(left[k-1],8*c)
        V,l=self.paired(left[2*k-1],8*a)
        status=self.end(U,V,"sum")
        if status!="过":
            raise ValueError(status)
        s=self.mul(U,V)
        r=self.lin((1,self.mul(U,U)),(1,self.mul(V,V)),(-4,self.i))
        K=self.lin((1,self.mul(s,s)),(-1,s),(-1,r),(-2,self.i))
        C=self.lin((1,self.i),(1,r),(-1,self.mul(s,r)))
        J=self.lin((1,self.mul(K,s)),(2,C))
        den=self.mul(self.mul(K,t),self.mul(h,l))
        num=self.mul(J,self.mul(b,d))
        val=self.sub(self.mul(A,B),self.mul(num,self.inv(den)))
        return self.emit((self.double(self.small(val,2)),))

    def half7(self,x):
        r=self.mul(x,x)
        a,b=self.plus(r,x),self.sub(r,x)
        s,u=self.mul(a,a),self.mul(b,b)
        m=self.mul(self.sub(s,u),self.lin((8,s),(8,u),(-44,r),(14,self.i)))
        return self.lin((1,m),(-7,x))

    def half2(self,x):
        return self.lin((2,self.mul(x,x)),(-1,self.i))

    def chain(self,x,l,half):
        for _ in range(l):
            x=self.half7(x) if half else self.seven4(x)
        return x

    def single(self,x,e,half):
        if half:
            # 将完整迹直接倍增为半迹。
            u=self.small(self.double(x),2)
            v=self.chain(self.half2(u),e-1,True)
            y=self.plus(v,v)
        else:
            y=self.chain(self.double(self.double(x)),e-1,False)
        if not self.test3(y)[0]:
            raise ValueError("伪证")

    def fixedone(self,tm,k,j,half):
        # 仅试零赋值，与固定双迹及反向算法同一试次。末式从所发字段重放。
        x=self.double(tm)
        if half:
            y=self.chain(self.small(x,2),j,True)
            x=self.plus(y,y)
        else:
            x=self.chain(x,j,False)
        self.single(x,k-j,half)
        return self.emit((x,))


def execute(k,unit,mode,data=None):
    n,j,a,c=params(k,unit)
    g=Radix(n)
    try:
        if mode=="B":
            if data is None:
                data,key,_=g.attempt(k,j,a,c,"E",None)
                return data,g,key
            key=g.verify_pair(k,j,a,c,"E",data)
            return data if key=="过" else None,g,key
        half=mode in "GHIJK"
        if data is None:
            if mode=="C":
                out=g.reverse(k,j,a,c)
            else:
                tm=g.fair(k,a,c) if mode=="K" else g.binary(a*7**k+c) if mode=="I" else g.project5(a*7**k+c,mode=="J") if mode in "DHJ" else g.fixed("affine",k,unit)
                assert g.v[tm]==2*power((-2,-1),a*7**k+c,n)[0]%n
                out=g.fixedone(tm,k,j,half)
            return out,g,"过"
        if len(data)!=1:
            raise ValueError("长度")
        x,=g.read(data)
        g.single(x,k-j,half)
        return data,g,"过"
    except ValueError as ex:
        return None,g,str(ex)


def counts(g):
    s,m,d,p,o,cp,lin,inv,h,j,t,cost=price(g)
    return (s,m,s+m,2*s+3*m,d,p,o,lin,inv,h,j,t,cost,len(g.digits),sum(bool(i) for i in g.digits))


def compare(k,unit):
    n,j,a,c=params(k,unit)
    print("窗口",k,unit,n.bit_length(),j,flush=True)
    ref=None
    for mode in "ABCDGHIJK":
        data,g,key=execute(k,unit,mode)
        x=counts(g)
        # 固定点漏过时也实际走满独立外验拒绝路径。
        bad=tuple([0]*(2 if mode=="B" else 1))
        out,v,_=execute(k,unit,mode,data or bad)
        assert out==data
        y=counts(v)
        if data and mode!="B":
            assert ref is None or ref==data
            ref=data
            t=D(data[0],4*7**(k-j-1),n)
            assert (t**3-t*t-2*t+1)%n==0
        print(mode,key,x,y,"合",x[2]+y[2],x[3]+y[3],max(x[12],y[12]),x[12]+y[12])


if __name__=="__main__":
    for row in WINDOWS:
        compare(*row)
