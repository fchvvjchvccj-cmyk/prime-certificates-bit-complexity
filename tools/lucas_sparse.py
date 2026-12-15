"""第三十四轮。单迹检查点和稀疏投影，沿用逐位往返模型。"""
from collections import Counter
from random import Random
from lucas_delta import Graph, N, K, L, M


def bound(j,l,h):
    p,d=7**l,2*7**j
    x,y=0,1
    for _ in range(h):
        if y*y%p==0:
            return False
        x,y=y,3*x+197*y
    return p>=198 and all(2*6**i<=p for i in range(h-1)) and (d<<(h*(h-1)//2))<p**h


def shape(k,j,h):
    l=k-2*j
    assert 0<=j<k-j and l>=1 and bound(j,l,h)
    d,p,B=2*7**j,7**l,8*7**(k-j)
    H,c=3*d*d,197*d
    n=B*(H*B+c)-1
    assert B==4*p*d and n+1==16*7**k*(48*7**k+197)
    return n,d,B,p,H,c,(H-1)//(B-c-1)


class Sparse(Graph):
    def lin(self,*terms):
        # 每项依次给出小系数与节点号，常量项也从已构造的一出发。
        assert sum(abs(a) for a,_ in terms)<=256
        return self.op("linear",*(i for _,i in terms),val=sum(a*self.v[i] for a,i in terms))

    def step(self,x,y):
        return self.lin((-2,x),(-3,y)),self.lin((-1,x),(-2,y))

    def twice(self,x,y):
        return self.lin((2,self.mul(x,x)),(-1,self.i)),self.lin((2,self.mul(x,y)))

    def boost(self,x,y):
        r=self.mul(x,x)
        s=self.mul(r,r)
        t=self.mul(r,s)
        a=self.lin((64,t),(-112,s),(56,r),(-7,self.i))
        b=self.lin((64,t),(-80,s),(24,r),(-1,self.i))
        return self.mul(x,a),self.mul(y,b)

    def fixed(self,mode,k,unit=False):
        assert k>=3 and mode in ("base","insert","affine")
        if unit and mode!="affine":
            raise ValueError("首一族只走仿射入口")
        v=self.sub(self.o,self.two),self.sub(self.o,self.i)
        for _ in range(15 if unit else 47 if mode=="affine" else 2):
            v=self.step(*v)
        if mode!="affine":
            for _ in range(4):
                v=self.twice(*v)
        if mode=="base":
            r,s=self.twice(*self.twice(*v))
            for _ in range(5):
                r,s=self.step(r,s)
        for i in range(k):
            v=self.boost(*v)
            if mode!="base" and i==k-3:
                for _ in range(4):
                    v=self.step(*v)
            if unit and i==k-2:
                for _ in range(2):
                    v=self.step(*v)
        x,y=v
        if mode=="base":
            return self.lin((2,self.mul(x,r)),(6,self.mul(y,s)))
        return self.lin((-4,x),(-6,y))

    def ladder(self,T,m):
        assert m>=3 and m%2
        x,y=T,self.double(T)
        for bit in bin(m//2)[3:]:
            cross=self.sub(self.mul(x,y),T)
            x,y=(cross,self.double(y)) if bit=="1" else (self.double(x),cross)
        return self.sub(self.mul(x,y),T)

    def test3(self,x):
        u=self.double(x)
        v=self.mul(x,self.sub(u,self.i))
        return self.equal(self.lin((1,v),(-1,u),(1,x),(-1,self.i)),self.o),u,v

    def scan(self,tm,k,j,policy):
        e=k-j
        assert j<e
        r=0
        while 7**r<k:
            r+=1
        slots={"A":range(j+1),"B":(0,j),"C":(0,j,max(0,j-r))}[policy]
        kept={}
        y=self.double(tm)
        for a in range(j+1):
            if a in slots:
                kept[a]=self.op("copy",y,val=self.v[y])
            if a<j:
                y=self.seven(y)[0]
        x=self.double(self.double(y))
        for i in range(e):
            ok,u,v=self.test3(x)
            if ok:
                limit=i+j+1-e
                if limit<0:
                    raise ValueError("过早")
                a=max(s for s in kept if s<=limit)
                ep=i+j+1-a
                assert e<=ep<=k and (ep==e or policy!="A")
                out=self.op("select",*kept.values(),val=self.v[kept[a]])
                self.op("out",out)
                if policy!="A":
                    self.op("index",val=ep-e)
                return self.v[out],ep
            if i+1<e:
                x=self.sub(self.mul(v,self.double(u)),x)
        self.op("drop",*kept.values())
        raise ValueError("未中")

    def verify(self,X,ep,e,k):
        if type(ep) is not int or not e<=ep<=k:
            raise ValueError("阶")
        x,=self.read((X,))
        x=self.double(self.double(x))
        for _ in range(ep-1):
            x=self.seven(x)[0]
        if not self.test3(x)[0]:
            raise ValueError("伪证")


def run(mode,policy="A",word=0,cert=None,k=K,j=6,h=3):
    n=shape(k,j,h)[0]
    g=Sparse(n)
    pre=None
    try:
        if cert is not None:
            g.verify(*cert,k-j,k-j if policy=="A" else k)
        else:
            if mode=="random":
                a,=g.read((word,))
                u,=g.unpack(a)
                tm=g.ladder(g.trace0(g.mul(u,u)),48*7**k+197)
            else:
                tm=g.fixed(mode,k)
            pre=g.bill()
            cert=g.scan(tm,k,j,policy)
        return cert,"过",g.bill(),pre
    except ValueError as err:
        return None,str(err),g.bill(),pre


def packet(data,policy):
    X,ep=data
    return format(X,"094b")+("" if policy=="A" else format(ep-9,"03b"))


def external(bits,policy):
    # 先核对长度和字母表。调用方对至多一个多余尾位收费。
    if len(bits)!=(94 if policy=="A" else 97) or set(bits)-{"0","1"}:
        return False
    tag=int(bits[94:] or "0",2)
    cert=(int(bits[:94],2),9+tag)
    return run("random",policy,cert=cert)[0]==cert


def worst(bill):
    J=bill[4]+6*(189*bill[6]-bill[7])
    return J,(4*97*96+4)*(J+40)+16*96+16


if __name__=="__main__":
    print("参数",shape(K,6,3),L,M,197**2%343)
    for mode in ("base","insert","affine","random"):
        for policy in ("A","B","C"):
            c,status,b,pre=run(mode,policy)
            assert status=="过"
            v,key,vb,_=run(mode,policy,cert=c)
            assert key=="过" and v==c
            print(mode,policy,c,"前",pre,"生",b,worst(b),"验",vb,worst(vb),"合计",sum(b[:2]+vb[:2]))
    rng=Random(731)
    tape=[tuple(rng.getrandbits(94) for _ in range(3)) for _ in range(192)]
    for policy in ("A","B","C"):
        hist=Counter()
        fees=Counter()
        for a,_,_ in tape:
            c,status,b,_=run("random",policy,a)
            hist[status,sum(b[:2]),c and c[1]]+=1
            fees["生"]+=b[5]
            if c:
                v,key,vb,_=run("random",policy,cert=c)
                assert key=="过" and v==c
                fees["验"]+=vb[5]
        print(policy,hist,fees)
