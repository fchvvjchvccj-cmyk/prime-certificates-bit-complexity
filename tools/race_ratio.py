"""从输入恢复公开因子。确定性检查不调用大数分解或素性预言机。"""
from math import gcd, isqrt

def shape(n, five=True):
    if n<11 or n%504!=11:
        return
    c=(n-1)//2
    R=isqrt(3*c+1)
    q=R-1
    if q<=2 or R*R!=3*c+1 or c%q:
        return
    p=c//q
    x=p-1
    if x<=0 or x%8 or (x+2)%63 or q!=3*x+1 or (five and x%5!=2):
        return
    return p,q,x&-x

def recover(c,M,den=8):
    if c<=1 or c%2==0 or den<1:
        return set()
    a=((c-1)&(1-c)).bit_length()-1
    pairs=set()
    def put(u,v,d,h):
        if not (d>0 and d%2==0):return
        p,q=1+d*u,1+(v*d<<h)
        if p*q==c:
            pairs.add(tuple(sorted((p,q))))
    for u in range(1,M+1,2):
        for v in range(1,M//u+1,2):
            if gcd(u,v)!=1:continue
            N=4*u*v*c+(u-v)**2
            S=isqrt(N)
            d,t=divmod(S-u-v,2*u*v)
            if S*S==N and t==0:put(u,v,d,0)
            if a*den<c.bit_length()-1:continue
            for j in (0,1):
                R=isqrt(c//(u*v<<j))
                run=0
                for i in range(R.bit_length()):
                    if (R>>i)&1:
                        if run>=a:
                            k=i-a
                            if 2*k+j>0:put(u,v,R>>k,2*k+j)
                        run=0
                    else:
                        run+=1
    return pairs

def affine(c,M):
    """每个奇数比例两次开方，逐位复核。只保留较大因子最小的那一对。"""
    if c<=1 or c%2==0:return None
    best=None
    for u in range(1,M+1,2):
        for v in range(1,M//u+1,2):
            if gcd(u,v)!=1:continue
            for J in (1,2):
                d=isqrt(c//(u*v*J))
                if J==1 and u==v:
                    if d>1 and d%2 and d*d==c:
                        best=(d,d)
                W,L,S=1,d,d*d
                while d:
                    if not d%2 and 1+u*d+v*J*L+u*v*J*S==c:
                        p,q=sorted((1+u*d,1+v*J*L))
                        if best is None or q<best[1]:best=(p,q)
                    if d%2:
                        S=S+W-2*L
                        L-=W
                    W,L,d=4*W,2*L,d//2
    if best:assert best[0]*best[1]==c
    return best

def short(K,H):
    # 真分解给两个正根。负判别式或非平方直接排除。
    if not 0<K<H*(H-1):return False
    t,s=divmod(K,H)
    z=s*s-4*t
    if z<0:return True
    r=isqrt(z)
    return r*r!=z or r>=s or (s-r)%2!=0

def qgate(q,H,z,stats):
    if not (q>2 and q%2 and 2<=H<q and H&(H-1)==0 and (q-1)%H==0 and 0<z<q):
        return False
    if pow(z,H//2,q)!=q-1:return False
    K=(q-1)//H
    if K<H*(H-1):
        stats.append(("short",K))
        return short(K,H)
    from race_ratio_grid import windows
    return windows(q,H,stats)

def encode(n,z,w):
    p,q,H=shape(n)
    return format(z,'0%db'%q.bit_length())+format(w,'0%db'%n.bit_length())

def verify(n,code,stats):
    # 至多读取两个字段和一次结束位，尾部无需遍历。
    st=shape(n)
    if not st:return False
    p,q,H=st
    h=q.bit_length()
    b=n.bit_length()
    if len(code)!=h+b or any(x not in "01" for x in code):return False
    z,w=int(code[:h],2),int(code[h:],2)
    if not (1<w<n and qgate(q,H,z,stats)):return False
    return pow(w,q,n)==1

def generator(n,base):
    st=shape(n)
    if not st or not 0<base<n:return
    p,q,H=st
    z=pow(5,(q-1)//H,q)
    w=pow(base,2*p,n)
    code=encode(n,z,w)
    return code if verify(n,code,[]) else None

def signed(n,F,p,q,X):
    # q 的独立认证在调用方完成。
    if not (F>=2 and F&(F-1)==0 and 0<p<=q and q>2 and q%2 and
            n==F*p*q+1 and 0<X<n):return False
    V=pow(X,F//2,n)
    return V!=n-1 and pow(V,q,n)==n-1
