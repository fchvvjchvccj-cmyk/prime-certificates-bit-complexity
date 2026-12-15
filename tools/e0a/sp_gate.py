"""先筛后投影。所有有限窗口和末端均独立复算，不用素数筛代替证明。"""
from sp_split import setup,LS,pair,digit
from math import isqrt,gcd,prod
from flint import fmpz
from pathlib import Path
from collections import Counter

def choose(t):
    h,n,T=setup(t)
    c=3 if t%2 else 6
    if t%5:return 5,5,1
    for i,l in enumerate(LS):
        if n%l==0:
            if n==l:continue
            return l,0,0
        for a,b in pair(l):
            j=digit(t,l,a,b,c)
            if gcd(j,c)==1:return (a-b*h*h)%n,l,j
    return 0,0,0

def cost(e):
    return e.bit_length()-1,e.bit_count()-1

def test(t,u,l,s,verbose=False,window=None):
    H,n,T=setup(t)
    g,P,j=choose(t)
    c=3 if t%2 else 6
    k=9*u**4*l**s
    v=t//u
    assert t==u*v and k%c==0 and (n-1)%k==0 and u>0
    assert prod(int(p)**e for p,e in fmpz(u).factor() if p<=3)==u
    if l>1:assert l%c==1 and fmpz(l).is_prime() and (H**2-1)%l**s==0
    if not j:return '筛退'
    if not fmpz(n).is_probable_prime():return '合数筛'
    w=pow(H,12//c,n)
    assert pow(g,(n-1)//c,n)==pow(w,j,n)
    g=pow(g,j,n)
    E=(n-1)//k
    R=k//(c*l)
    def accept(x):
        if not 0<=x<n:return False
        y=pow(x,R,n)
        return pow(y,l,n)==w and (l==1 or y!=w)
    for z in range(1,65):
        x=pow(g*pow(z,c,n)%n,E,n)
        if accept(x):break
    else:return '未中'
    assert all(not accept(a) for a in (0,1,n-1,x+n,-1))
    assert all(pow(x,k//p,n)!=1 for p in (2,3,l) if p!=1 and k%p==0)
    assert pow(x,k,n)==1
    if window:limit=window(n,k)
    elif k%H==0:limit=0
    else:
        limit=(isqrt(n)-1)//k
        if limit>2000000:return '窗口过大'
        assert all(n%(1+k*i) for i in range(1,limit+1))
    assert fmpz(n).is_prime()
    C=tuple(sum(a) for a in zip(cost(l),cost(R)))
    G=tuple(sum(a) for a in zip(cost(j),cost(E),C))
    row=(t,n.bit_length(),u,v,l,s,P,j,k,E,R,z,cost(j),cost(E),C,G,limit)
    if verbose:print('通过',row)
    return row

def search():
    keys=set()
    cnt=Counter()
    with Path('checkpoints/search').open('w') as log:
        for t in range(1,8001):
            H,n,T=setup(t)
            u=1
            while t%(2*u)==0:u*=2
            while t%(3*u)==0:u*=3
            v=t//u
            for l in (7,13,19):
                if (H*H-1)%l:continue
                s=1
                while (H*H-1)%l**(s+1)==0:s+=1
                if v*v>24*u*u*l**s:continue
                r=test(t,u,l,s)
                print(t,l,s,r,file=log)
                if isinstance(r,str):
                    cnt[r]+=1
                    continue
                cnt['通过']+=1
                new=set()
                if v*v>24*u*u:
                    new.add(('扩大',l,t%2))
                    if t%5==0 and l==7:new.add('五失效')
                    if l==7 and s>1:new.add('扩大七高')
                if l==7 and s>=3:new.add('七高')
                if (H-1)%l==0:new.add('负一侧')
                if t%35==0:new.add('三十五')
                if l==7 and r[11]>1:new.add(('七退化',t%2))
                if new-keys:print(sorted(map(str,new-keys)),r)
                keys.update(new)
    print('统计',cnt)
    for t in (44,240,1736,35,70,105,140):
        print('保留',t,choose(t))
    for j in range(7):
        t=3**((3**j-1)//2)
        H,n,T=setup(t)
        x=pow(5,H*(H**2-1),n)
        print('纯三',j,n.bit_length(),pow(x,t*t,n)==pow(H,4,n),cost(H*(H**2-1)),cost(t*t))
    for t in range(1,3000):
        h,n,T=setup(t)
        if n%73**2==0:
            assert pow(T,12,n)==n-1
            print('重数',t,n)
            break
    t=prod(LS)*10
    assert choose(t)==(0,0,0)
    print('共同失败',t)
    for n in (7,13,19,29,43,73,127,211):
        for c in (3,6):
            if (n-1)%(c*7):continue
            for w in range(1,n):
                if pow(w,c,n)!=1 or any(pow(w,c//p,n)==1 for p in (2,3) if c%p==0):continue
                for g in range(1,n):
                    if pow(g,(n-1)//c,n)!=w:continue
                    a=[pow(g*pow(z,c,n),(n-1)//(7*c),n)!=w and z%n!=0 for z in range(n)]
                    assert sum(a)*7==6*(n-1)
                    R=n.bit_length()
                    tail=[sum(not any(a[(z+i)%n] for i in range(j)) for z in range(2**R)) for j in range(R+1)]
                    print('单字',n,c,g,tail)
                    break
                break
if __name__=='__main__':search()
