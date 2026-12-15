"""从装好的种子或两字段至终检。控制顺序按公开形状展开，数值只通过行变换传递。"""
from lucas_quart_stack import Frame
from lucas_quart import verify,produce,seed,tri,n_of,select

def circuit(h,a,lanes,data=None,bad=False):
    p=n_of(h,a)
    z=(a<<h)**2
    origin=4 if a==1 else tri(seed(h),p)
    inp=[origin] if data is None else list(data)
    pts=[(x%z,x//z) for x in inp]
    f=Frame(h,a,pts[:1] if lanes==3 else pts,lanes)
    saved=f.width-10
    if data is not None and lanes==3:
        x,y=pts[1]
        f.saved[1]=[x//f.W,y//f.W]
        for i in range(f.m):
            for j,v in enumerate((x,y)):
                f.A[-2-i*(f.width+1)-saved-2-j]=(v>>i)&1
    one=lambda i:[(1,i)]
    def read(slot):
        x,y=f.saved[slot-1]
        b=saved+2*(slot-1)
        c,d=[sum(f.A[-2-i*(f.width+1)-b-j]<<i for i in range(f.m)) for j in (0,1)]
        return (c+x*f.W+z*(d+y*f.W))%p
    if data is None:
        for i in range(1,4*h):
            f.step()
            if i==h:
                f.route({1:one(0)})
            if i==2*h-1:
                f.route({2:one(0)})
            if i==3*h:
                if a==3:
                    for _ in range(2):
                        f.route({4:one(0)})
                        f.step(-3)
                        f.step(0,True)
                f.route({3:one(0)})
        expected=produce(h,a,4 if a==1 else seed(h))
        pair=read(3),read(1)
        assert (pair if verify(h,a,pair) else None)==expected
    else:
        expected=verify(h,a,data)
        for _ in range(h-1):
            f.step()
        if lanes==3:
            f.route({2:one(0),0:one(2)})
            for _ in range(h-1):
                f.step()
        else:
            f.route({2:one(5)})
    if a==1:
        ok=f.zero([(1,0),(1,saved+2)],0)
    else:
        guard=not f.zero([(1,0),(1,saved+2)],3)
        ops={0:[(2,0),(-1,2)]}
        if lanes==6:
            ops[5]=one(2)
        f.route(ops)
        f.step(-3)
        if lanes==3:
            f.route({4:one(0),0:one(2)})
            f.step(-3)
            eq=f.zero([(1,saved+6),(3,0)],0)
        else:
            eq=f.zero([(1,0),(3,10)],0)
        ok=guard and eq
    assert ok==bool(expected)
    assert f.calls//2==bill(h,a,lanes,data is None)[0]
    assert f.push+f.pop==bill(h,a,lanes,data is None)[1]
    return ok,f.calls//2,f.push+f.pop

def bill(h,a,l,g):
    q=2*h+5+(h==2)
    d=2 if l==3 else 1
    trips=(4*h-1)*q+3 if g else (h-1)*d*q+1
    if a==3:
        trips+=4*q+2 if g else 0
        trips+=d*q+d+2
    else:
        trips+=1
    return trips,4*trips*((5*l+11)*2*h+1)

if __name__=="__main__":
    for a,h in [(1,2),(1,5),(1,6),(1,12),(3,4),(3,12)]:
        n=n_of(h,a)
        p=produce(h,a,4 if a==1 else seed(h))
        for l in [3,6]:
            print("运行",a,h,l,circuit(h,a,l),circuit(h,a,l,p or (2,2)),flush=True)
            for v in [(0,0),(n-2,n-1),(n-1,2)]:
                assert not circuit(h,a,l,v)[0]
    for a,h in [(1,72),(1,242),(3,194)]:
        for l in [3,6]:
            print("计数",a,h,n_of(h,a).bit_length(),l,bill(h,a,l,True),bill(h,a,l,False))
