"""独立乘回、局部重数、重复计分、方向攻击与进位回归。仅作事后真值核对。"""
from race_square_bench import *
from race_square_shift import setup, right
from itertools import combinations
from collections import Counter

def stress():
    good=Counter()
    rng=Random(13030)
    for k in (2,3,4,5,8,20):
        for s in (1,-1):
            for j in range(150):
                m=1<<(2*k+16)
                slopes=[rng.randrange(1,7) for _ in range(k)]
                residues=[rng.randint(-a,a) for a in slopes]
                L=prod(slopes)
                f=prod(a*m+z for a,z in zip(slopes,residues))
                t=2*rng.randint(1,15)
                u=t if j%2==0 else 2*rng.randint(1,15)
                x=1+t*f
                y=s+u*f
                n=x*y
                assert 2*L+1<f and 2*L*t<x and 2*L*u<y
                # 对含很多块的真分解提升基数，避免指数枚举。
                if k>2:
                    m=1<<(9*k+24)
                    f=prod(a*m+z for a,z in zip(slopes,residues))
                    x=1+t*f;y=s+u*f;n=x*y
                a,c=search(n,m,k,True)
                assert a and n%a==0 and a<n
                good[k]+=1
                good['square']+=int(x==y)
    for k in (2,3):
        for j in range(60):
            m=512
            f=(m+1)**k
            n=(1+14*f)*(1+42*f)
            a,c=search(n,m,k,False)
            assert a and n%a==0 and n>m**(2*k+1)
            good['carry']+=1
            break
    print("integer",good)

def small():
    # 直接对素因子核对两类辅助链，检查重数与同一局部阶。
    a=b=c=d=0
    for n in range(5,2200,2):
        for s in (1,-1):
            for mode,base in [('pow',3),('tr',5)]:
                ds=extract(n,s,3,mode,base,4)
                assert (n-s)%prod(ds)==0
                for i,g in enumerate(ds):
                    for p,_ in fmpz(g).factor():
                        assert int(p)%(8<<i) in ((1,-1+(8<<i)) if mode=='tr' else (1,))
                        a+=1
                    assert all(gcd(g,j)==1 for j in ds[i+1:])
        for P in range(4,34):
            for s in (1,-1):
                if (n-s)%P:continue
                for u in range(2,isqrt(P)+1):
                    if P%u:continue
                    v=P//u
                    for z in range(2,18):
                        if not check(n,s,[u,v],z):continue
                        b+=1
                        if not fmpz(n).is_prime():c+=1
                        witnesses=[int(p) for p,_ in fmpz(n).factor()
                                   if check(int(p),s,[u,v],z%int(p))]
                        assert witnesses
                        if any(e>1 for _,e in fmpz(n).factor()):d+=1
    print("local",a,b,c,d)
    assert 27**2==9**3 and pow(160,669,1339)==1338 and pow(160,446,1339)!=1
    assert 1339==13*103 and pow(160,6,1339)==1
    assert (4-1)*(11-1)%15==0 and pow(29,14,911)==864
    assert gcd(1-1,3)==3 and 15%3==0 and 15%9!=0
    assert 15%8==7 and 15%7==1 and 15%56 not in (1,55)
    # 同一枚元素在不同素因子上分别命中，单独非零会误判。
    for n in range(9,3000,2):
        if (n-1)%15 or fmpz(n).is_prime():continue
        for z in range(2,n):
            if pow(z,15,n)==1 and pow(z,3,n)!=1 and pow(z,5,n)!=1 and not check(n,1,[3,5],z):
                print('separate',n,z);return
    raise AssertionError

def truth():
    for i,n,s,h,kind,a,ix in cases():
        ds,c=plan(n,s,h,kind,a,ix)
        assert n%8 in (3,5) and blind(n,s,h,kind,a,ix,next(j for j in range(2,128) if blind(n,s,h,kind,a,ix,j,False)),False)
        print('blocks',i,[int(fmpz(x).is_probable_prime()) for x in ds])
        if i==1:
            # 故意使投影丢掉一个真因子。只在盲验后测试。
            p=int(fmpz(ds[0]).factor()[0][0])
            P=prod(ds)
            assert 1<p<ds[0] and ds[0]%p==0
            z=pow(2,p*(n-1)//P,n)
            assert pow(z,P//p,n)==1 and check(n,1,ds,z)
            print('proper',p.bit_length())
    for h in (32,64):
        n,a=literal_eval(Path(f"../checkpoints/shift{h}").read_text())
        p=extract(n,1,h,'pow',3,1)[0]
        q=right((n-1)//2,h,a)
        t=(n-1)//(6*p*q)
        assert 6*p*q*t+1==n and n%8==3 and len({p,q,t})==3
        assert all(fmpz(x).is_prime() for x in (p,q,t,(n+1)//4,n))
        common=max(gcd(x+a0,y+b0) for x,y in combinations((p,q,t),2) for a0,b0 in product((1,-1),repeat=2))
        m,qs,R=setup(h)
        aux=width(rr(h)*m//2)+width(2*R)+sum(cost(e,1) for e in [m-1]+[(m-1)//r for r in qs])
        main=cost(6*t,1,True)
        verify=cost(p,1)+cost(q,1)+min(cost(p,1),cost(q,1))+1
        print('shifted',h,common,aux,main,verify,'gcd',3+len(qs))

if __name__=='__main__':
    stress()
    small()
    truth()
