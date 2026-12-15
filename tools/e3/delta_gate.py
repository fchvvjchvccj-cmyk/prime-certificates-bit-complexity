"""公开参数的有限充分门。没有从真值对照取因子或阶的入口。"""
from collections import Counter
from itertools import accumulate
from math import gcd,isqrt
from sync_gate import primes,split

def cube(n):
    l,h=0,1<<((n.bit_length()+2)//3)
    while l+1<h:
        x=(l+h)//2
        if x**3<=n:l=x
        else:h=x
    return l

def counts(ps,b,d,signed):
    # 对数导数递推。不同符号有净指数，零仅计一次。
    top=d*b
    deriv=Counter()
    for w,m in Counter((p**d-1).bit_length() for p in ps).items():
        for t in range(w,top+1,(1+signed)*w):deriv[t]+=(1+signed)*w*m
    steps=sorted(deriv.items())
    tab=[1]
    for i in range(1,top+1):
        v=0
        for w,c in steps:
            if w>i:break
            v+=c*tab[i-w]
        assert v%i==0
        tab.append(v//i)
    sums=list(accumulate(tab))
    def get(Q):
        if Q<=1:return 1
        i=min(top,((Q-1)**d).bit_length()-1)
        # 普通侧正整数严格小于模数。高斯侧加正负单位，比值叉积仍严格小于模数。
        return (1+signed)*sums[i]
    return get

def margin(n,P,S,U,V,limit):
    # limit 是已经试除至的界。逐二倍窗覆盖每个可能的真素因子。
    assert 2<=S<=P and P%S==0
    lo=max(3,P-1,limit+1)
    L=lo
    a=c=n*n
    while L<=n//lo:
        H=min(2*L-1,n//lo)
        a=min(a,U(L)*V(L)-2*(H-1))
        if L*L<=n:
            R=min(H,isqrt(n))
            c=min(c,max(U(L*L)-R+1,V(L*L)-R-1))
        L*=2
    # (q+1)/q 的损失在最小可能因子处取上界。
    five=S**4*V(n)*lo**5-n*(lo+1)**5
    Z=S*S*V(n)
    X=min(cube(n),isqrt((8*n*n-1)//(Z*U(n))))
    X-=(X+1)%P
    gap=lo-X if X<lo else Z*U((n+X-1)//X)-4*n*X*(X+1)
    return dict(split=a,square=c,five=five,X=X,three=gap)

def clears(m):
    return min(m[k] for k in ('split','square','five'))>0 and m['three']>=0

class Hom:
    def __init__(self,n):
        self.n=n
        self.stats=Counter()
    def sq(self,x):
        self.stats['gs']+=1
        a,b=x
        return ((a-b)*(a+b)%self.n,2*a*b%self.n)
    def mul(self,x,y):
        self.stats['gm']+=1
        a,b=x
        c,d=y
        u,v=a*c,b*d
        return ((u-v)%self.n,((a+b)*(c+d)-u-v)%self.n)
    def lift(self,x,j):
        for _ in range(j):x=self.sq(x)
        return x
    def power(self,x,k):
        v=x
        for t in bin(k)[3:]:
            v=self.sq(v)
            if t=='1':v=self.mul(v,x)
        return v
    def table(self,c,j):
        self.stats['gcd']+=1
        if gcd(c*c+1,self.n)!=1:return False
        # 表存共轭方向，最后一项的实部为零恰为半阶负一。
        self.w=[(c,self.n-1)]
        for _ in range(j-1):self.w.append(self.sq(self.w[-1]))
        return self.w[-1][0]==0
    def remove(self,x,l,o):
        while l:
            if l&1:x=self.mul(x,self.w[o])
            l>>=1
            o+=1
        return x
    def log(self,x,j,o):
        if j==1:
            if x[1]==0:return 0
            if x[0]==0:return 1
            raise ValueError('不同步')
        a=j//2
        l=self.log(self.lift(x,j-a),a,o+j-a)
        h=self.log(self.remove(x,l,o),j-a,o+a)
        return l+(h<<a)
    def member(self,t,j,s):
        x=self.lift(t,j-s)
        try:l=self.log(x,s,j-s)
        except ValueError:return False
        return self.remove(x,l,j-s)[1]==0

def verify(n,word,y1,y2,s,d=2,share=True,symmetric=False):
    b=n.bit_length()
    P=(n+1)&-(n+1)
    M=(n+1)//P
    j=P.bit_length()-1
    H=Hom(n)
    r=H.stats
    if (n<7 or j<2 or not 1<=s<=j or not 2<=y1<n or not 5<=y2<n or d<1
        or len(word)!=b or set(word)-set('01')):return '拒字段',r
    c=int(word,2)
    if c>=n or not H.table(c,j):return '拒字段',r
    plain=list(primes(y1))
    gauss=dict(split(y2))
    for p in plain:
        if share and p in gauss:continue
        r['gcd']+=1
        if gcd(p,n)>1:return '真因子',r
        r['os']+=(n-1).bit_length()-1
        r['om']+=(n-1).bit_count()-1
        x=p
        for bit in bin(n-1)[3:]:
            x=x*x%n
            if bit=='1':x=x*p%n
        if x!=1:return '合数',r
    for p,x in gauss.items():
        r['gcd']+=1
        if gcd(p,n)>1:return '真因子',r
        t=H.power(x,M)
        if not H.member(t,j,s):return '合数',r
        if share and p<=y1:
            r['both']+=1
            # 最后 j-s 次投影已见于成员测试，可再共享。这里故意单独计。
            if H.lift(t,j)!=(p,0):return '合数',r
    u=counts(plain,b,d,False)
    U=(lambda q:max(u(q),2*u((q+1)//2))) if symmetric else u
    m=margin(n,P,1<<s,U,counts(gauss,b,d,True),y1)
    r.update(m)
    r.update(N1=len(plain),N2=len(gauss),depth=s)
    return ('素数' if clears(m) else '未决'),r
