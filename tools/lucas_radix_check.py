"""独立有限域和短字检查。检查伴随分支与重数，不假设输入已是域。"""
from math import gcd
from collections import Counter
from lucas_radix import WINDOWS,Radix,params,execute,digits
from lucas_negative_check import power,z,point,prime
from lucas_delta_check import D


def P(t):
    return t**3-t*t-2*t+1


def S(x,d,n):
    a,b=0,1
    for _ in range(d):
        a,b=b,(x*b-a)%n
    return a


def info(a,b,n):
    u,v=D(a,8,n),D(b,8,n)
    s,r=u*v,(u*u+v*v-4)
    h,c=s*s-s-r-2,1+r-s*r
    g=S(a,8,n)*S(b,8,n)
    return tuple(t%n for t in (h*h*r+h*c*s+c*c,h*s+2*c,h,g))


def local():
    cases={}
    for q in (17,43,97,113):
        for a in range(q):
            for b in range(q):
                Q,J,K,H=info(a,b,q)
                if Q:
                    continue
                if not J:
                    cases.setdefault((K==0,H==0),(q,a,b,Q,J,K,H))
                else:
                    assert gcd(K*H,q)==1
                    t=(a*b-J*pow(K*H,-1,q))*pow(2,-1,q)%q
                    assert (t*t-a*b*t+a*a+b*b-4)%q==0
                    assert P(D(t,8,q))%q==0
    assert info(25,4,97)==(0,0,80,0)
    print("退化",cases)
    n=113**3
    q,j,k,h=info(571256,12771,n)
    assert q==0 and j and j**3%n==0 and j*j%n and gcd(h*k,n)==1
    a,b=571256,12771
    t=(a*b-j*pow(k*h,-1,n))*pow(2,-1,n)%n
    assert P(D(t,8,n))%n==0
    print("幂零",q,j,k,h,gcd(k*h,n))
    # 只换第二个特征的 y 方向。两处原始迹相同，恢复的乘积迹选不同分支。
    samples=[]
    for p,index in [(113,0),(337,1)]:
        root=next(t for t in range(2,p) if pow(t,112,p)==1 and pow(t,56,p)!=1 and pow(t,16,p)!=1)
        def tr(x):
            return (x+pow(x,-1,p))%p
        x=next(t for t in range(2,p) if info(tr(t),tr(root*pow(t,-1,p)%p),p)[1])
        y=pow(root*pow(x,-1,p)%p,1-2*index,p)
        samples.append((tr(x),tr(y),tr(x*y),tr(x*pow(y,-1,p)),tr(root)))
    n=113*337
    a,b,c,d,e=[(x+113*((y-x)*pow(113,-1,337)%337))%n for x,y in zip(*samples)]
    q,j,k,h=info(a,b,n)
    assert q==0 and gcd(j,n)==1 and P(D(c,8,n))%n and P(D(d,8,n))%n
    assert (a*b-j*pow(k*h,-1,n)-2*e)%n==0
    print("异向",n,a,b,c,d,e)
    # 非单位分母的真因子，局部可逆与全局非零不可互换。
    r=25+97*((samples[0][0]-25)*pow(97,-1,113)%113)
    s=4+97*((samples[0][1]-4)*pow(97,-1,113)%113)
    Q,J,K,H=info(r,s,97*113)
    assert not Q and J and gcd(K*H,97*113)==97
    print("非单位",r,s,J)
    for k,u in WINDOWS:
        n,j,a,c=params(k,u)
        for mode in "ABCDGHIJK":
            for bad in [(),(n,),(1,2,3),(-1,),(0,),(n,n)]:
                assert execute(k,u,mode,bad)[0] is None
        # 第一个标准余数绕回附近，比较相差七的两个输入。
        l,r=0,n
        while l+1<r:
            m=(l+r)//2
            if m**7-7*m**5+14*m**3-7*m<n:
                l=m
            else:
                r=m
        assert (D(r,7,n)-D(r-7,7,n))%7==1
        print("绕回",k,u,r)


def shortdiv(x,d,n):
    if gcd(d,n)!=1:
        raise ValueError("非单位")
    h=-x*pow(n,-1,d)%d
    y,r=divmod(x+h*n,d)
    assert r==0 and (y*d-x)%n==0
    return y%n


def trial(k,u,t):
    n,j,a,c=params(k,u)
    # 8 位射影参数，清分母后 w=(A+Bδ)/C。每位乘一个短分式。
    p,q=1+6*t+3*t*t,1+2*t+3*t*t
    A,B,C=-(p*p+3*q*q),-2*p*q,2*(1-3*t*t)**2
    assert A*A-3*B*B==C*C
    ds=digits(a*7**k+c,5)
    x,y=1,0
    cnt=0
    for i,d in enumerate(ds):
        if i:
            r=x*x%n
            s=r*r%n
            x,y=x*(16*s-20*r+5)%n,y*(16*s-12*r+1)%n
        if d:
            z0,z1,den=(A,B,C) if abs(d)==1 else (A*A+3*B*B,2*A*B,C*C)
            if d<0:
                z1=-z1
            x,y=shortdiv(z0*x+3*z1*y,den,n),shortdiv(z1*x+z0*y,den,n)
            cnt+=2
    assert (x,y)==power(z(n,point(n,t)),a*7**k+c,n)
    g=Radix(n)
    i,=g.read((2*x%n,))
    try:
        v,ep=g.scan(i,k,j,"B")
        assert execute(k,u,"H",(v,))[0] or ep>k-j
        check=Radix(n)
        check.verify(v,ep,k-j,k)
        status=ep
    except ValueError:
        status=0
    return status,4*(len(ds)-1)+sum(g.bill()[:2]),cnt


if __name__=="__main__":
    local()
    for k,u in WINDOWS:
        tally=Counter()
        count=0
        for i in range(256):
            e,c,d=trial(k,u,i)
            count+=c
            tally[e]+=1
        print("短字",k,u,tally,count,256-tally[0],d)
    try:
        shortdiv(1,15,21)
        assert False
    except ValueError:
        pass
