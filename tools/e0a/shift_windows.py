"""自适应维数和其他奇素因子上的标签。只输出取根上限，不运行大格。"""
from math import gcd
from shift_check import setup,factors
from ray_grid import parts


def dim(b,j):
    t=max(0,b-1-2*j)
    v=4
    while v*(b+t*t)<8*b*b:
        v*=2
    return v


def sizes(A,s):
    J,_,_,n=parts(A,s)
    assert gcd(J,n)==1 and (8*J)**4>=n
    b=n.bit_length()
    num=roots=enum=0
    for j in range((b-1)//2+1):
        D=dim(b,j)
        L=1<<j
        U=L//(4096*J)
        if U<2:
            enum+=2*((L+J-1)//J)
            continue
        # 用整数幂比较取最近整数。整数包络与原体积不等式分开算。
        a=(D*j)//b
        while n**(2*a+1)<1<<(2*D*j):
            a+=1
        assert n**max(0,2*a-1)<=1<<(2*D*j)<=n**(2*a+1)
        t=max(0,b-1-2*j)
        assert 4*D*(2*(D+1)+(D*(D+1)).bit_length()-9*(D-1))*b+(D+3)*b*b-D*(D-1)*t*t<0
        if D<=64:
            assert (D*(D+1))**D*n**(a*(a+1))*U**((D-1)*D) << (2*D*(D+1)) < 1<<(2*a*j*D)
        for sign in (1,-1):
            cnt=(2*L-1-sign)//J-(L-1-sign)//J
            rows=(cnt+U-1)//U
            num+=rows
            roots+=rows*(D-1)
    print('维数表',A,b,num,roots,enum)


def exception(H):
    for j in range(2,H.bit_length()+1):
        lo,hi=2,H
        while lo<=hi:
            d=(lo+hi)//2
            x,y=0,d
            for _ in range(j-1):
                x,y=y,(d*d-1)*y-x
                if y>H:
                    break
            if y==H:
                assert (1+x*H)*(1+((d*d-1)*H-x)*H)==H**4-H**2+1
                return True
            if y>H:
                hi=d-1
            else:
                lo=d+1
    return False


def labels():
    assert all(exception(x) for x in [6,16,24,288])
    seen=set()
    for t in range(4,3201,4):
        if t%5==0:
            continue
        H,N,T=setup(t)
        other={q for q in factors(t) if q>3}
        if not other or len(other) in seen or exception(H):
            continue
        j=[0,7,13,1,19][t%5]
        for g in (1,2,3,4):
            x=pow(5*pow(g,24,N),H*(H*H-1),N)
            if pow(x,H//24,N)!=pow(T,j,N):
                continue
            v=1
            for q in other:
                v=v*(pow(x,H//q,N)-1)%N
            if v:
                assert all(pow(x,H//q,N)!=1 for q in factors(H))
                seen.add(len(other))
                print('附加标签',t,H,N,sorted(other),g)
                break
    assert 1 in seen and 2 in seen


if __name__=='__main__':
    labels()
    for i in (9,17,49):
        for a in (6,20):
            sizes(a,1785*(1<<i)+3576)
