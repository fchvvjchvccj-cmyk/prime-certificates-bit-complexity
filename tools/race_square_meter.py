"""在模环逐门跑算术图。计数包括失败整图，单独记录固定底数线性乘法。"""
from race_square_bench import *

class Graph:
    def __init__(self,n):
        self.n=n
        self.full=self.short=self.depth=self.squares=0
    def mul(self,x,y,small=False,square=False):
        self.full+=int(not small)
        self.short+=int(small)
        self.squares+=int(square)
        return x*y%self.n
    def op(self,x,e,s,small=False):
        assert 0<x[1]+e and e>=1
        y,d=x
        if e==1:return x
        z=y
        if s==-1:r=(self.mul(y,y,square=True)-2)%self.n
        for c in bin(e)[3:]:
            if s==1:
                z=self.mul(z,z,square=True)
                if c=='1':z=self.mul(z,y,small)
            else:
                mid=(self.mul(z,r)-y)%self.n
                if c=='0':z,r=(self.mul(z,z,square=True)-2)%self.n,mid
                else:z,r=mid,(self.mul(r,r,square=True)-2)%self.n
        d+=width(e)
        self.depth=max(self.depth,d+int(s==-1))
        return z,d
    def verify(self,z,s,ds):
        P=prod(ds)
        es=sorted(set(P//d for d in ds))
        mid=gcd(*es[:2]) if len(es)>=2 else 1
        tags={}
        if len(es)>=2 and cost(mid,s)+sum(cost(e//mid,s) for e in es[:2])<sum(cost(e,s) for e in es[:2]):
            a=self.op(z,mid,s)
            for e in es[:2]:tags[e]=self.op(a,e//mid,s)
        for e in es:
            if e not in tags:tags[e]=self.op(z,e,s)
        d=min(set(ds),key=lambda j:cost(j,s))
        top=self.op(tags[P//d],d,s)
        target=1 if s==1 else 2
        t=[tags[e][0]-target for e in es]
        v=t[0]
        for b in t[1:]:v=self.mul(v,b)
        return top[0]==target and v%self.n!=0

def run():
    for i,n,s,h,kind,a,ix in cases():
        S=n-s
        g=Graph(S//(S&-S))
        tr=kind=='tr'
        w,_=g.op((a,0),rr(h)*(1<<h)//(4 if tr else 2),-1 if tr else 1,True)
        rows=[]
        for j in range(max(ix)+1):
            if j:w=(g.mul(w,w,square=True)-2*tr)%g.n
            rows.append(gcd(g.n,w+(not tr)))
        ds=[rows[j] for j in ix]
        assert ds==plan(n,s,h,kind,a,ix)[0]
        aux,pr,t,*_=rates(n,s,h,kind,ix,ds)
        assert g.full==aux
        r=Graph(n)
        for v in range(2,128):
            z=r.op((v,0),S//prod(ds),s,True)
            ok=r.verify(z,s,ds)
            assert ok==check(n,s,ds,z[0])
            if ok:break
        assert ok and r.full==(v-1)*(pr+t)
        e=Graph(n)
        assert e.verify((z[0],0),s,ds) and e.full==t
        print(i,'aux/full/short/sq',g.full,g.short,g.squares,'gen+tries',r.full,r.short,r.squares,
              'ext',e.full,e.squares,'depth',g.depth+max(ix),r.depth,e.depth,'both',g.full*2+r.full+e.full)
if __name__=='__main__':run()
