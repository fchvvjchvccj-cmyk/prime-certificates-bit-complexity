"""二次整环上的实际小根搜索。约化是提示，证书另验移位整除和高度。"""
from math import isqrt,comb
from flint import fmpz_mat,fmpz_poly
from ec_gate import setup,pair
from pathlib import Path
from collections import Counter

def add(x,y):return x[0]+y[0],x[1]+y[1]
def mul(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c-b*d
def scale(x,k):return k*x[0],k*x[1]
def bar(x):return x[0]-x[1],-x[1]
def norm(x):return mul(x,bar(x))[0]
def power(x,k):
    y=(1,0)
    for _ in range(k):y=mul(x,y)
    return y
def exact(x,y):
    n=norm(y)
    a,b=mul(x,bar(y))
    if a%n or b%n:return None
    return a//n,b//n

def sqroots(x):
    n=isqrt(norm(x))
    if n*n!=norm(x):return
    # 若 x=u²，Tr(u)²=Tr(x)+2n
    t2=2*x[0]-x[1]+2*n
    t=isqrt(t2)
    w=isqrt((4*n-t2)//3)
    if t*t!=t2 or 3*w*w!=4*n-t2:return
    for a in {t,-t}:
        for b in {w,-w}:
            if (a+b)%2==0:
                r=((a+b)//2,b)
                if mul(r,r)==x:yield r

def window(t):
    h,n,_=setup(t)
    v,_,_=pair(t)
    k=h*h//v**4
    if (k-1)**4>n:return '直达',0
    r=v**4%k
    w=k+v**4
    if min(r,k-r)*(k-1)>w:return '空',0
    count=0
    # 枚举 ωs
    bound=2*w//(k*(k-1))+2
    for i in range(-bound,bound+1):
        for j in range(-bound,bound+1):
            s=mul((-1,-1),(r+i*k,j*k))
            if norm(s)*(k-1)**2>w*w:continue
            count+=1
            d=exact(add((-v**4,-v**4),scale(s,-1)),(k,0))
            for z in sqroots(add(mul(s,s),scale(d,-4))):
                x=exact(add(s,z),(2,0))
                if x is None:continue
                y=add(s,scale(x,-1))
                if norm(x)*norm(y) and mul(x,y)==d:
                    f=norm(add((1,0),scale(x,k)))
                    assert 1<f<n and n%f==0
                    return '因子',f
    return '和窗',count

def value(c,x):
    y=(0,0)
    for a in reversed(c):y=add(mul(y,x),a)
    return y

def roots(c):
    a,b=[fmpz_poly([x[j] for x in c]) for j in range(2)]
    for f,_ in (a*a-a*b+b*b).factor()[1]:
        if f.degree()==1:
            if int(f[0])%int(f[1])==0:yield (-int(f[0])//int(f[1]),0)
        if f.degree()==2 and f[2]==1:
            for v in sqroots((int(f[1]**2-4*f[0]),0)):
                w=exact(add((-int(f[1]),0),v),(2,0))
                if w is not None:yield w

def find(pi,z,D,h,X):
    rows=[]
    for i in range(D):
        p=power(pi,max(h-i,0))
        row=[scale(mul(p,power(scale(z,-1),i-j)),comb(i,j)*X**j) if j<=i else (0,0) for j in range(D)]
        for e in [(1,0),(0,1)]:
            rows.append([y for x in row for y in mul(x,e)])
    A=fmpz_mat(rows)
    assert abs(A.det())==norm(pi)**(h*(h+1)//2)*X**(D*(D-1))
    R=A.lll()
    return [(int(R[0,2*i])//X**i,int(R[0,2*i+1])//X**i) for i in range(D)]

def verify(pi,z,h,X,L,c):
    if not any(norm(x) for x in c):return False
    # 向上取整的复绝对值
    if sum(isqrt(norm(x)-1)+1 if norm(x) else 0 for x in [scale(a,X**i) for i,a in enumerate(c)])>=L**h:return False
    for j in range(h):
        d=value([scale(c[i],comb(i,j)) for i in range(j,len(c))],z)
        assert exact(d,power(pi,h-j)) is not None
    return True

def grid(t,output):
    H,n,_=setup(t)
    v,_,_=pair(t)
    K=H*H//v**4
    pi=(1-H*H,-H*H)
    z=(-v**4,-v**4)
    stats=Counter()
    def test(x):
        r=add((1,0),scale(x,K))
        if 1<norm(r)<n and exact(pi,r) is not None:
            raise ValueError(('因子',norm(r)))
    def box(L,base,w,coarse):
        # 以中心处模长及三角不等式安全剪枝
        u=norm(add((1,0),scale(base,K)))
        if u>=(2*L+2*K*w)**2 or (L>2*K*w and u<(L-2*K*w)**2):return
        if w<=1:
            for i in (-1,0):
                for j in (-1,0):
                    stats['枚举']+=1
                    test(add(base,(i,j)))
            return
        X=(2*L+1+K-1)//K if coarse else 2*w
        zz=add(z,scale(base,-1))
        for D in [3,5,8,12]:
            h=max(1,round(2*D*(L.bit_length()-1)/n.bit_length()))
            c=find(pi,zz,D,h,X)
            stats['次数']+=1
            if not verify(pi,zz,h,X,L,c):continue
            print(L,base,w,coarse,h,X,c,file=output)
            stats[2*D]+=1
            for a in roots(c):
                if value(c,a)==(0,0):
                    stats['根']+=1
                    test(add(base,a))
            return
        s=w//2
        for i in [-s,s]:
            for j in [-s,s]:box(L,add(base,(i,j)),s,False)
    L=1<<((K-1).bit_length()-1)
    while L**4<=n:
        # 顶层盒含两坐标绝对值小于 w 的整个窗口，子盒用整数半开区间
        w=1<<((4*L+2)//K).bit_length()
        box(L,(0,0),w,True)
        L*=2
    return stats

if __name__=='__main__':
    for t in [1,2,3,4,10,44,94,240,244,423,1120,1736,5680]:
        print(t, window(t))
    for t in [244,1736,94]:
        with Path(f'checkpoints/exact-{t}').open('w') as out:print('格',t,grid(t,out))
