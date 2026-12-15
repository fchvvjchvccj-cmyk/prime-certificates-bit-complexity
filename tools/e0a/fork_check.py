"""三个素数分开复核。这里不调用概率素性函数。"""
from math import gcd,isqrt
from pathlib import Path
from os import chdir
from fork_find import root,instance
from gauss_pay import D,ordinary,count,source,run,plan


def cut(t):
    d = next(j for j in range(2,t.bit_length()) if t<4**j*(2**j-1))
    assert t%4**d==0
    return d


def verify(n,t,d,Z,Y,X):
    B,p,r = 1<<d,t-1,t+1
    assert p>=100000 and t%5==3 and n==32*r*(4*r-3)-1 and n%319
    assert 4<=B and t%(B*B)==0 and t<B*B*(B-1)
    return (0<=Z<r and 0<=Y<p and 0<=X<n and pow(Z,B//2,r)==r-1
            and D(Y,B//4,p)==0 and X!=2 and D(X,t,n)==X)


def real(g):
    K,h,t,n = instance(g,int((root/f'index-{g}').read_text()))
    p,r = t-1,t+1
    d = cut(t)
    Z = pow(7,t>>d,r)
    Y = D(6*pow(5,-1,p)%p,t>>d,p)
    X = D(6*pow(5,-1,n)%n,32*(4*r-3),n)
    assert verify(n,t,d,Z,Y,X)
    for fake in [(0,Y,X),(Z,2,X),(Z,Y,2),(Z,Y,n+X),(r+Z,Y,X),(Z,p+Y,X)]:
        assert not verify(n,t,d,*fake)
    assert gcd(X-2,n)==1
    (root/f'proof-{g}').write_text(f'{t} {d} {Z} {Y} {X}\n')
    print('proved',g,h,K,d,p.bit_length(),r.bit_length(),n%319)


def prime(a):
    return a>1 and all(a%k for k in range(2,isqrt(a)+1))


def small():
    assert D(2693,18,13869)==2693 and gcd(2691,13869)==207 and 13869==67*9*23
    assert 67%17==16 and 13869%17 not in (1,16)
    assert D(2,18,13869)==2
    # 去掉非平方条件，十五的两个素因子方向均合格。
    assert D(0,1,15)==0 and 16<4*4*3 and not prime(15)
    good = bad = times = 0
    for r in range(5,55,2):
        if not prime(r):
            continue
        for p in range(3,r,2):
            if not prime(p) or (r-2)%p:
                continue
            u = r-2
            while u%p==0:
                u //= p
                for F in range(2,r+2,2):
                    if 5*F==4*r+4 or 10*F*(10*F-2)%p==0:
                        continue
                    n = F*r*(4*r-3)-1
                    yes = prime(n)
                    for X in range(min(n,96)):
                        times += 1
                        if D(X,r-1,n)!=X:
                            continue
                        if gcd(D(X,u,n)-2,n)==1:
                            assert yes
                            good += 1
                        elif not yes:
                            bad += 1
    # 对重因子和特征退化单独检查，所有模数沿用同一对整数递推。
    for n in [9,25,27,49,81,125,121,135,207,289,343,625]:
        for j in [3,5,7,9,11,17]:
            for X in range(n):
                if X!=2 and D(X,j+1,n)==X and gcd(n,j*(j+2))==1:
                    assert any(n%q==0 and prime(q) and (X-2)%q for q in range(3,n+1,2))
    # 不互素时不能宣称整个块都保留。局部阶九不整除三，但整除三乘二十七。
    assert D(7,9,19)==2 and D(7,3,19)!=2
    print('small',times,good,bad)
    assert good and bad


def past():
    # 从上一轮公开输入重算，检查一个短标签能否替代整个差二因子的分解。
    home = Path.cwd()
    chdir('../gauss')
    for j in [962,320,448,640,1024]:
        n,F,r = source(j)
        assert (r-2)%9 in (3,6) or j==962
        labels = [p for p in range(5,50001,2) if (r-2)%p==0 and prime(p)
                  and 10*F*(10*F-2)%p]
        out = []
        for p in labels:
            u = r-2
            while u%p==0:
                u //= p
            T = next(w for w in range(3,50) if D(w,(n+1)//r,n)!=2 and D(w,n+1,n)==2)
            X = D(T,(n+1)//r,n)
            assert D(X,r-1,n)==X and gcd(D(X,u,n)-2,n)==1
            assert F<=r+1 and 5*F!=4*r+4
            out.append((p,len(count(ordinary(u)))))
        t = r-1
        h = (t&-t).bit_length()-1
        print('old',j,n.bit_length(),(r-2)%9,'tags',out,'main',h+len(count(plan(t>>h,4))),
              'old-test',min(len(count(ordinary(r))),len(count(plan(2*r-1,4)))))
    chdir(home)


if __name__=='__main__':
    for g in [256,512,1024,2048]:
        real(g)
    small()
    past()
