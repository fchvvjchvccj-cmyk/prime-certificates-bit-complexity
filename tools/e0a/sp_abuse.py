"""逆向检查重数、退化、不同局部标签及实际费用。"""
from sp_gate import *
from sp_split import primes
from sp_finish import replay

def run():
    for t in (44,240,1736,82,4,10,5680,1120,94):
        H,n,T=setup(t)
        g,l,j=choose(t)
        assert pow(T,2,n)==H and pow(T,12,n)==n-1
        if not j or not fmpz(n).is_prime():
            print('合数',t,n,primes(n))
            continue
        if H%24==0 and t%35:
            i=[0,7,13,1,19][t%5] if t%5 else [0,11,5,19,7,17,23][t%7]
            assert pow(g,(n-1)//24,n)==pow(T,i,n)
            print('二十四',t,i,cost((n-1)//H),cost(H//24))
        if (H+1)%7:continue
        s=1
        while (H+1)%7**(s+1)==0:s+=1
        u=1
        while t%(u*2)==0:u*=2
        while t%(u*3)==0:u*=3
        K=9*u**4*7**s
        g=pow(g,j,n)
        M=(n-1)//K
        W=H**2%n
        good=bad=0
        for z in range(64):
            X=pow(g*pow(z,6,n),M,n)
            Y=pow(X,K//42,n)
            acc=pow(Y,7,n)==W and Y!=W
            assert acc==(z!=0 and pow(X,K//7,n)!=1)
            if acc:
                assert pow(Y,7,n)!=pow(W,5,n)
                good+=1
            else:bad+=1
        print('标签',t,K,s,good,bad)
        if K%168==0 and t%35:
            i=[0,7,13,1,19][t%5] if t%5 else [0,11,5,19,7,17,23][t%7]
            w=pow(T,i,n)
            for z in range(1,65):
                x=pow(choose(t)[0]*pow(z,24,n),M,n)
                y=pow(x,K//168,n)
                assert pow(y,7,n)==w
                if y!=pow(w,7,n):break
            else:raise AssertionError(t)
            print('二十四七',t,i,z,M,cost(M),cost(K//168))
    for c in (3,6):
        for n in (43**2,43*127,43**2*127):
            u=next(x for x in range(2,43*127) if gcd(x,n)==1 and all(pow(x,(p-1)//l,p)!=1 for p in (43,127) for l in (2,3,7)))
            y=pow(u,(42*43*3)//(7*c),n)
            W=pow(y,7,n)
            assert pow(W,6,n)==1
            for z in (y,W):
                for d in (0,43,43*127):
                    v=(z+d)%n
                    if pow(v,7,n)==W and v!=W:
                        assert any(v%p!=W%p for p in (43,127) if n%p==0)
            if n==43**2:assert (W+43)%n!=W and pow(W+43,7,n)!=W
    # 实际阶给出四次幂而非整个未知块。
    assert 3**4*5**4%(3**4)==0 and (3*5)**3%81 and 81%625
    for t in (10,5680):
        h,n,T=setup(t)
        k={10:1008,5680:28901376}[t]
        print('独验',t,replay(n,k,Path('checkpoints/window-'+str(t))))
    m=417
    H,n,T=setup(2**m)
    X=int(Path('../shift/checkpoints/X-417-0').read_text())
    assert pow(X,H//24,n)==pow(T,13,n)
    print('旧字段',m,n.bit_length(),X.bit_length())
    print('重数、错误终点、短标签、旧字段通过')

if __name__=='__main__':run()
