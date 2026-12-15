"""仅从公开参数生成和复核。搜索使用概率筛，入表由阶和真实余类排除决定。"""
from math import prod,isqrt,gcd
from flint import fmpz
from shift_check import setup,factors
from collections import Counter
from pathlib import Path

def tree(n,k,x,ls,w,mode):
    acc=[]
    def power(x,e):
        acc.append((e.bit_length()-1,e.bit_count()-1))
        return pow(x,e,n)
    def visit(x,l):
        if len(l)==1:
            return [(x-pow(w,l[0]%24,n))%n],power(x,l[0]),1
        i=len(l)//2
        if mode=='位长':
            i=min(range(1,len(l)),key=lambda j:abs(prod(l[:j])-prod(l[j:])))
        a,b=l[:i],l[i:]
        s,u,h=visit(power(x,prod(b)),a)
        z,v,j=visit(power(x,prod(a)),b)
        assert u==v
        return s+z,u,max(h+1,j)
    old=power(x,k//24)
    if not ls or mode=='逐项':
        vals=[(power(x,k//p)-1)%n for p in ls]
        out,root,h=vals,old,1
    else:
        acc.clear()
        out,root,h=visit(power(x,k//(24*prod(ls))),ls)
        assert [v==0 for v in out]==[pow(x,k//p,n)==1 for p in ls]
    assert root==old==w
    return prod(out)%n!=0,(sum(t[0] for t in acc),sum(t[1] for t in acc)+max(len(ls)-1,0),h)

def repair(t,k,z,seed=1):
    H,n,T=setup(t)
    P=Counter(factors(k))
    miss={p for p in P if pow(seed,k//p,n)==1}
    x=seed
    hist=[]
    for i in range(max(1,n.bit_length()//32)):
        if not miss:break
        g=(z+i)%n
        if not g:continue
        R=prod(p**P[p] for p in miss)
        a=(n-1)//R
        x=x*pow(g,a,n)%n
        nxt={p for p in P if pow(x,k//p,n)==1}
        assert nxt=={p for p in miss if pow(g,(n-1)//p,n)==1}
        hist.append((R,sorted(nxt),a.bit_length()-1,a.bit_count()))
        miss=nxt
    if miss:return None
    s=next(j for j in range(1,24) if pow(T,j,n)==pow(x,k//24,n))
    # 调整指数必须避开已经取得的其他奇素数。
    while gcd(s,k)!=1:s+=24
    x=pow(x,s,n)
    assert pow(x,k//24,n)==T and all(pow(x,k//p,n)!=1 for p in P)
    return hist,s,x

def check(t,u):
    H,n,T=setup(t)
    v=t//u
    A=9*u**4
    W=pow(T,[0,7,13,1,19][t%5],n)
    for k in (H,2*H,A):
        if k%24:continue
        ls=sorted({p for p in factors(k) if p>3})
        a=(n-1)//k
        x=pow(5,a,n)
        r=[tree(n,k,x,ls,W,m) for m in ('逐项','平衡','位长')]
        if not r[0][0]:
            hist,s,x=next(y for i in range(2,100) if (y:=repair(t,k,i,x)))
            print('修复',hist,s)
            r=[tree(n,k,x,ls,T,m) for m in ('逐项','平衡','位长')]
        assert all(b for b,c in r)
        print('标签',t,n.bit_length(),k,ls,(a.bit_length()-1,a.bit_count()-1),r)
    # 小样例实际选择候选更少的枚举。另复核进位式。
    top=(isqrt(n)-1)//A
    bound=(v**8+v**4)//A
    assert all(n%(1+A*i) for i in range(1,top+1))
    for j in range(1,bound+1):
        d=(j*A-v**4)**2-4*(v**8-j)
        assert j*A<=v**4 or d<0 or isqrt(d)**2!=d
    print('终检',top,bound)

def extra():
    found=set()
    for t in range(4,500000,4):
        H,n,T=setup(t)
        if not fmpz(n).is_probable_prime():continue
        ps=Counter(factors(t))
        keys=[]
        if t%5==0:keys+=['五']
        if t%5==0 and H**2%7==4:keys+=['七']
        if any(ps[p]>=3 for p in ps if p>=5):keys+=['高重数']
        if len([p for p in ps if p>=5])>=3:keys+=['多标签']
        for key in set(keys)-found:
            if key=='七':
                assert pow(7,(n-1)//24,n)==pow(T,7 if t%7==2 else 19,n)
            for z in range(1,2000):
                u=repair(t,H,z)
                if u and len(u[0])>=min(3,n.bit_length()//32):break
            else:continue
            hist,s,x=u
            ls=sorted(p for p in ps if p>=5)
            out=[tree(n,H,x,ls,T,m) for m in ('逐项','平衡','位长')]
            assert all(b for b,c in out)
            print(key,t,ps,n.bit_length(),z,hist,s,out)
            found.add(key)
        if len(found)==4:break
    assert len(found)==4

def ret():
    for f in sorted(Path('../shift/checkpoints').glob('X-*')):
        _,m,r=f.name.split('-')
        t=2**int(m)*3**int(r)
        H,n,T=setup(t)
        v=pow(T,[0,7,13,1,19][t%5],n)
        x=int(f.read_text())
        assert pow(x,2,n)==pow(5,2*H*(H**2-1),n)
        assert pow(pow(5,(n-1)//(2*H),n),H//12,n)==v
        if H%24:continue
        assert pow(x,H//24,n)==v
        print('返回',m,r,[D for D,c in [(1,-1),(H-1,1),(H+1,-1)] if pow(5,H*D*c*(H//24),n)==v])
if __name__=='__main__':
    check(44,4)
    check(1736,56)
    extra()
    ret()
