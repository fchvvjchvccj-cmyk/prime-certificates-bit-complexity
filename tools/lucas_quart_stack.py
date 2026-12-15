"""逐位双栈模拟。外部整数只负责装帧、卸帧和独立核对。"""
from itertools import product
from lucas_quart import n_of,produce,seed

def adc(a,c):
    v=a+c
    return v&1,v//2

class Frame:
    def __init__(self,h,a,points,lanes):
        self.r=a*a
        self.m=2*h
        self.W=1<<self.m
        self.Z=self.r*self.W
        self.n=n_of(h,a)
        self.width=5*lanes+10
        self.saved=[[0,0] for _ in range(4)]
        self.lanes=lanes
        self.calls=0
        self.push=self.pop=0
        self.g=[]
        self.A=[0]
        self.B=[]
        self.jobs=len(points)
        assert self.jobs*2<=lanes
        for x,y in points:
            self.g.append([x//self.W,y//self.W])
        for i in reversed(range(self.m)):
            row=[0]*self.width
            for j,(x,y) in enumerate(points):
                row[10*j]=x>>i&1
                row[10*j+1]=y>>i&1
            self.A.extend(reversed(row))
            self.A.append(1)

    def read(self,s):
        self.pop+=1
        return s.pop()

    def put(self,s,x):
        assert x in (0,1)
        self.push+=1
        s.append(x)

    def move(self,back,act):
        # 到达空副栈前先写结束位。每个记录以一开始，零为结束。
        src,dst=(self.B,self.A) if back else (self.A,self.B)
        assert not dst
        self.put(dst,0)
        first=True
        while self.read(src):
            row=[self.read(src) for _ in range(self.width)]
            act(row,first)
            for b in reversed(row):
                self.put(dst,b)
            self.put(dst,1)
            first=False
        assert not src
        self.calls+=1

    def load(self):
        # 只读观察器，不向递推反馈任何数值。
        return [(x*self.W+sum(self.A[-2-i*(1+self.width)-j*10] << i for i in range(self.m)),
                 y*self.W+sum(self.A[-3-i*(1+self.width)-j*10] << i for i in range(self.m)))
                for j,(x,y) in enumerate(self.g)]

    def route(self,ops):
        # 槽编号 0 表示当前点，1 到 4 是保留点，5 为六通道第二个点。
        def idx(i):
            return 0 if i==0 else 10 if i==5 else self.width-10+2*(i-1)
        carry={j:[0,0] for j in ops}
        def mux(row,first):
            before=row.copy()
            for j,terms in ops.items():
                for l in (0,1):
                    v=sum(c*before[idx(i)+l] for c,i in terms)
                    row[idx(j)+l],carry[j][l]=adc(v,carry[j][l])
        self.move(False,mux)
        self.move(True,lambda row,first:None)
        old=[self.g[0]]+self.saved+[self.g[-1]]
        for j,terms in ops.items():
            a=[sum(c*old[i][l] for c,i in terms)+carry[j][l] for l in (0,1)]
            if j==0:
                self.g[0]=a
            elif j==5:
                assert self.lanes==6
                self.g=self.g[:1]+[a]
            else:
                self.saved[j-1]=a
        self.jobs=len(self.g)

    def zero(self,terms,const):
        # 先在低列上排除两条等式的不可能参数，再用符号顶字收尾。
        pending={(t,s):[const+t,s-t] for t in range(-32,33) for s in range(-40,41)}
        def check(row,first):
            a=[sum(c*row[i+l] for c,i in terms) for l in range(2)]
            for key,carry in list(pending.items()):
                x,y=a[0]+carry[0],a[1]+carry[1]
                if (x|y)&1:
                    del pending[key]
                else:
                    pending[key]=[x//2,y//2]
        self.move(False,check)
        self.move(True,lambda row,first:None)
        gs={0:self.g[0],10:self.g[-1]}
        gs.update({self.width-10+2*i:x for i,x in enumerate(self.saved)})
        x,y=[sum(c*gs[i][l] for c,i in terms) for l in range(2)]
        return any(x+j==self.r*s and y+k==self.r*t for (t,s),(j,k) in pending.items())

    def setup(self,mul):
        if mul:
            assert self.jobs==1
            carry=[0,0]
            def initM(row,first):
                row[-1]=int(first)
                x,y=row[:2]
                u,v=row[-4:-2]
                a,carry[0]=adc(x+y,carry[0])
                b,carry[1]=adc(u+v,carry[1])
                row[:15]=[x,0,u,0,0,y,0,v,0,0,a,0,b,0,0]
            self.move(False,initM)
            x,y=self.g[0]
            u,v=self.saved[3]
            self.st=[[0,u,0,x,0],[0,v,0,y,0],[0,u+v+carry[1],0,x+y+carry[0],0]]
            self.move(True,lambda row,first:None)
            return
        add=[[0,0] for _ in self.g]
        def init(row,first):
            row[-1]=int(first)
            for j in range(self.jobs):
                b=j*10
                x,y=row[b:b+2]
                p,add[j][0]=adc(2*x-y,add[j][0])
                q,add[j][1]=adc(x+2*y,add[j][1])
                row[b:b+10]=[y,0,p,0,0,x,0,q,0,0]
        self.move(False,init)
        # 每路依次为被乘数扩展符号、乘数顶字、累加器顶字、推迟的移位和进位。
        self.st=[]
        for (x,y),(p,q) in zip(self.g,add):
            self.st.extend([[0,2*x-y+p,0,y,0],[0,x+2*y+q,0,x,0]])
        self.move(True,lambda row,first:None)

    def step(self,offset=-2,mul=False):
        def combine(p,q,t):
            return (p+q,t-p-2*q) if mul else (q-p,p)
        self.setup(mul)
        last=False
        while True:
            dig=[0]*len(self.st)
            mark=[0]
            low=[[offset,0] for _ in self.g]
            def forward(row,first):
                mark[0],row[-1]=row[-1],mark[0]
                for j,s in enumerate(self.st):
                    b=5*j
                    if first:
                        dig[j]=s[1] if last else row[b+2]
                    x,y=row[b:b+2]
                    if first:
                        assert y==0
                        y=s[3]
                    row[b+3],lc[j]=adc(row[b+3]+dig[j]*x,lc[j])
                    row[b+4],s[4]=adc(row[b+4]+dig[j]*y,s[4])
                    row[b],ml[j]=ml[j],x
                    row[b+1],mh[j]=adc(2*y,mh[j])
                if last:
                    for j,c in enumerate(low):
                        b=10*j
                        p,q=row[b+3],row[b+8]
                        u,v=combine(p,q,row[13])
                        row[b],c[0]=adc(u,c[0])
                        row[b+1],c[1]=adc(v,c[1])
            ml=[0]*len(dig)
            mh=ml.copy()
            lc=ml.copy()
            self.move(False,forward)
            for j,s in enumerate(self.st):
                s[2]+=s[4]+dig[j]*s[0]
                s[0]=2*s[0]+mh[j]
                s[3],s[4]=ml[j],lc[j]
                assert not last or not s[4]
            prev=[0]*len(dig)
            def shift(row,first):
                for j in range(len(prev)):
                    prev[j],row[5*j+2]=row[5*j+2],prev[j]
            self.move(True,shift)
            if last:
                break
            last=bool(mark[0])
        def high(row,first):
            for j,c in enumerate(low):
                b=10*j
                p,q=row[b+4],row[b+9]
                u,v=combine(p,q,row[14])
                row[b+2],c[0]=adc(u,c[0])
                row[b+3],c[1]=adc(v,c[1])
        self.move(False,high)
        rem=[]
        for j,c in enumerate(low):
            p,q=self.st[2*j][2],self.st[2*j+1][2]
            u,t=combine(p,q,self.st[-1][2])
            a,v=divmod(u+c[0],self.r)
            b,w=divmod(t+c[1],self.r)
            rem.append([v,w])
            self.g[j]=[a,b]
        def div(row,first):
            for j,c in enumerate(rem):
                for i in range(2):
                    b=j*10+2+i
                    row[b],c[i]=divmod(c[i]*2+row[b],self.r)
        self.move(True,div)
        def fold(row,first):
            for j,c in enumerate(carry):
                b=j*10
                u,v=row[b+2:b+4] if stage==0 else (0,0)
                row[b],c[0]=adc(row[b]+v,c[0])
                row[b+1],c[1]=adc(row[b+1]+u-v,c[1])
        carry=[[0,0] for _ in self.g]
        stage=0
        self.move(False,fold)
        self.move(True,lambda row,first:None)
        for j,((a,b),(x,y),(v,w)) in enumerate(zip(self.g,carry,rem)):
            u,v=divmod(v+x+b,self.r)
            t,w=divmod(w+y+a-b,self.r)
            self.g[j]=[v,w]
            carry[j]=[t,u-t]
        stage=1
        self.move(False,fold)
        self.move(True,lambda row,first:None)
        for g,c in zip(self.g,carry):
            g[0]+=c[0]
            g[1]+=c[1]
        if self.m==4 and self.r==1:
            for j,(x,y) in enumerate(self.g):
                carry[j]=[y,x-y]
                self.g[j]=[0,0]
            self.move(False,fold)
            self.move(True,lambda row,first:None)
            self.g=carry
        assert self.push==self.pop==self.calls*((self.width+1)*self.m+1)

def fold(x,y,z):
    for _ in range(3 if z==16 else 2):
        a,b=divmod(x,z)
        c,d=divmod(y,z)
        x,y=b+c,a+d-c
    return x,y

def test(h,a,points,lanes,depth):
    f=Frame(h,a,points,lanes)
    for _ in range(depth):
        f.step()
        ans=[fold(x*x+y*y-2,y*(2*x-y),f.Z) for x,y in points]
        assert ans==f.load(),(h,a,points,ans,f.load())
        assert all(abs(t)<=2*f.Z for p in ans for t in p)
        points=ans
    assert f.calls==2*depth*(f.m+5+(h==2))
    return f.push+f.pop

if __name__=="__main__":
    large=[]
    for x,y in product(range(-32,33),repeat=2):
        u,v=x*x+y*y-2,y*(2*x-y)
        for _ in range(2):
            u,v=u%16+v//16,u//16+v%16-v//16
        assert max(map(abs,fold(x*x+y*y-2,y*(2*x-y),16)))<=32
        if max(abs(u),abs(v))>32:
            large.append((x,y,u,v))
    print("十六",len(large),large[:4],flush=True)
    for a,h in [(1,2),(1,3),(1,5),(1,12),(3,4),(3,12)]:
        z=(a<<h)**2
        for x,y in product([-2*z,-1,0,1,2*z],repeat=2):
            test(h,a,[(x,y),(y,x)],6,2)
        p=produce(h,a,4 if a==1 else seed(h))
        if p:
            points=[(v%z,v//z) for v in p]
            print("实栈",h,a,sum(test(h,a,[x],3,h-1) for x in points),
                  test(h,a,points,6,h-1),flush=True)
