"""短素数和分段检查点。这里使用小范围精确试除作回归。"""
from math import isqrt
from lucas_braid import Braid,params,price
from lucas_braid_check import short_pair,prime,independent


def produce(k,unit,q,vmax,step):
    n,j,a,c=params(k,unit)
    assert 0<=vmax<=j and step>0
    g=Braid(n)
    A,B=short_pair(q)
    num,den=g.read(((A*A+6*A*B+3*B*B)%n,(A*A-3*B*B)%n))
    u=g.mul(num,g.inv(den))
    T=g.trace0(g.mul(u,u))
    base=k-1-vmax
    ends=list(range(0,vmax,step))+[vmax]
    slots={j-vmax+i for i in ends}
    left=g.lane(T,base+k,{base+i for i in ends}|{base+k}|slots|{k+s for s in slots})
    right=left[base+k]
    prev=0
    for i in ends:
        start=g.op("copy",right,val=g.v[right])
        for _ in range(i-prev):
            right=g.seven4(right)
        x=g.seven4(g.power(left[base+i],8*c))
        y=g.seven4(g.power(right,8*a))
        if g.equal(g.plus(x,y),g.o):
            l,r=left[base+prev],start
            for h in range(prev,i+1):
                if h>prev:
                    l,r=g.seven4(l),g.seven4(r)
                if h==prev and i>0:
                    continue
                if g.end(g.power(l,8*c),g.power(r,8*a),True)=="过":
                    a0=(h//step)*step
                    s=j-vmax+a0
                    g.op("tag",val=h-a0)
                    g.op("live",*left.values())
                    return g.emit((left[s],left[k+s])),(h-a0,vmax-h),g
            break
        prev=i
    return None,None,g


if __name__=="__main__":
    for k,unit in ((15,False),(35,False),(76,True),(76,False)):
        n,j,a,c=params(k,unit)
        v=min(j,2+k//32)
        step=isqrt(v)+1
        cases={}
        for q in range(11,900,12):
            if not prime(q):
                continue
            data,h,g=produce(k,unit,q,v,step)
            if data:
                h,nu=h
                w=Braid(n)
                assert w.verify_pair(k,j-h,a,c,"B",data)=="过"
                assert independent(n,k-j+h,*data,a,c)[2]==0
                cases.setdefault(nu,(q,price(g),price(w)))
        print("分块",k,unit,v,step,cases,flush=True)
