"""双迹与单字重放。所有收费节点沿用稀疏迹图。"""
from collections import Counter
from math import isqrt
from lucas_sparse import Sparse, bound, N


def params(k,unit):
    if unit:
        j=(k-(3 if k%2 else 4))//2
    else:
        j=next(z for z in range((k-1)//2,-1,-1)
               if any(bound(z,k-2*z,h) for h in range(1,isqrt(k)+5)))
    a,c=(16,211) if unit else (48,197)
    m=a*7**k+c
    return 16*7**k*m-1,j,a,c


class Braid(Sparse):
    def seven4(self,x):
        u=self.lin((1,self.mul(x,x)),(-2,self.i))
        v=self.mul(x,self.lin((1,u),(-1,self.i)))
        w=self.double(u)
        return self.lin((1,self.mul(v,w)),(-1,x))

    def power(self,x,d):
        if d%2==0:
            return self.double(self.power(x,d//2))
        if d==1:
            return x
        if d==3:
            return self.thrice(x)
        # 两条固定差分链。每条均把差的节点计入依赖。
        assert d in (197,211)
        seq=[2,3,5,8,13,21,29]+([42,71,113,155,197] if d==197 else [37,58,95,153,211])
        book={1:x}
        for z in seq:
            i,j=next((i,z-i) for i in book if z-i in book and i<=z-i and
                     (2*i==z or z-2*i in book))
            book[z]=self.double(book[i]) if i==j else self.sub(self.mul(book[i],book[j]),book[j-i])
        return book[d]

    def end(self,U,V,protect):
        # 六乘积差商，取第二个自变量的相反数。
        x=self.sub(U,V)
        t=self.mul(x,x)
        v=self.mul(U,V)
        h=self.plus(t,v)
        q=self.mul(h,self.lin((1,h),(-7,self.i)))
        tv=self.mul(t,v)
        r=self.mul(h,self.lin((1,q),(14,self.i)))
        z=self.mul(tv,self.lin((2,h),(1,v),(-7,self.i)))
        ok=self.equal(self.lin((1,r),(1,z),(-7,self.i)),self.o)
        if not ok:
            return "差商"
        if protect=="sum":
            # 两个末式的和。复用 t、v、tv。
            z=self.mul(self.mul(v,v),self.lin((1,v),(-7,self.i)))
            if self.equal(self.lin((1,z),(-3,tv),(14,v),(2,t),(-6,self.i)),self.o):
                return "保护"
        elif protect:
            d=self.seven4(U)
            if self.equal(self.mul(d,d),self.lin((4,self.i))):
                return "保护"
        return "过"

    def lane(self,x,last,need):
        got={}
        for i in range(last+1):
            if i in need:
                got[i]=self.op("copy",x,val=self.v[x])
            if i<last:
                x=self.seven4(x)
        return got

    def seed(self,word):
        if word is None:
            return self.lin((-4,self.i))
        z,=self.read((word,))
        u,=self.unpack(z)
        return self.trace0(self.mul(u,u))

    def emit(self,items):
        for i in items:
            self.op("out",i)
        return self.raw(items)

    def attempt(self,k,j,a,c,mode,word):
        T=self.seed(word)
        # 保留所有可能后继需要的检查点直到选中或拒绝。
        if mode=="G":
            # 先算赋值一的末端，再各推一次。只对被选中的一对算差商。
            last=2*k-2
            s=self.lane(T,last,{j-1,j,k+j-1,k+j,k-2,last})
            pre=self.bill()
            u,v=self.power(s[k-2],8*c),self.power(s[last],8*a)
            x,y=self.seven4(u),self.seven4(v)
            h=int(self.equal(self.plus(x,y),self.o))
            key=self.end(u if h else x,v if h else y,"sum")
            self.op("live",*s.values())
            if key=="过":
                return self.emit((s[j-h],s[k+j-h])),h,pre
            return None,key,pre
        shifts=[0,1] if mode=="D" else [0]
        need=set()
        for h in shifts:
            need.update((j-h,k-1-h,2*k-1-h))
            if mode!="C":
                need.add(k+j-h)
        last=2*k-1
        s=self.lane(T,last,need)
        pre=self.bill()
        for h in shifts:
            U=self.power(s[k-1-h],8*c)
            V=self.power(s[last-h],8*a)
            status=self.end(U,V,"sum" if mode in ("E","F","G") else mode!="C")
            if status=="过":
                self.op("live",*s.values())
                data=(s[j-h],) if mode=="C" else (s[j-h],s[k+j-h])
                if mode=="F":
                    data=self.power(data[0],c),self.power(data[1],a)
                return self.emit(data),h,pre
        self.op("live",*s.values())
        return None,status,pre

    def verify_pair(self,k,j,a,c,mode,data):
        if len(data)!=(1 if mode=="C" else 2):
            return "长度"
        t=k-j-1
        xs=self.read(data)
        if mode=="C":
            s=self.lane(xs[0],k+t,{t,k+t})
            x,y=s[t],s[k+t]
        else:
            x,y=xs
            for _ in range(t):
                x,y=self.seven4(x),self.seven4(y)
        if mode=="F":
            a=c=1
        return self.end(self.power(x,8*c),self.power(y,8*a),"sum" if mode in ("E","F","G") else mode!="C")


def call(k,unit,mode,word=None,cert=None):
    n,j,a,c=params(k,unit)
    g=Braid(n)
    pre=None
    try:
        if mode=="A":
            if cert is None:
                tm=g.fixed("affine",k,unit)
                pre=g.bill()
                data,_=g.scan(tm,k,j,"A")
                return (data,),0,g,pre
            if len(cert)!=1:
                raise ValueError("长度")
            g.verify(cert[0],k-j,k-j,k-j)
            return cert,0,g,pre
        if cert is None:
            v,r,pre=g.attempt(k,j,a,c,mode,word)
            return v,r,g,pre
        status=g.verify_pair(k,j,a,c,mode,cert)
        return (cert if status=="过" else None),status,g,pre
    except ValueError as exc:
        return None,str(exc),g,pre


def price(g):
    b=g.n.bit_length()
    s,m,d,p,J,traffic,inv,h=g.bill()
    up=J+6*((2*b+1)*inv-h)
    return (s,m,d,p,len(g.ops)-s-m,g.cnt["copy"],g.cnt["linear"],inv,h,J,traffic,
            (4*97*(b+2)+4)*(up+48)+20*(b+2)+16)


def report(k,unit):
    n,j,_,_=params(k,unit)
    print("窗口",k,unit,n.bit_length(),j,flush=True)
    for mode in "ABCDEFG":
        v,key,g,pre=call(k,unit,mode,0 if mode in ("D","G") else None)
        if not v:
            print(mode,"固定未过",key,price(g))
            continue
        check,_,w,_=call(k,unit,mode,cert=v)
        assert check==v
        G,V=price(g),price(w)
        print(mode,"前",sum(pre[:2]),"生",G,"验",V,"最大与合计",max(G[-1],V[-1]),G[-1]+V[-1])
        if k==15:
            print("字段",v)


def short(mode):
    count,tot,top=Counter(),0,0
    examples={}
    for i in range(256):
        v,h,g,_=call(15,False,mode,i)
        cost=price(g)[-1]
        count[h]+=1
        examples.setdefault(h,(i,price(g)))
        tot+=cost
        top=max(top,cost)
        if v:
            assert call(15,False,mode,cert=v)[0]==v
    print("分支",examples)
    print("八位短字",count,tot,top,tot/(count[0]+count[1]))


if __name__=="__main__":
    for k,unit in [(15,False),(12,True),(26,True),(35,False),(48,False),(76,True),(76,False)]:
        report(k,unit)
    short("D")
    short("G")
