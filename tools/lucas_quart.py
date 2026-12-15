"""四次族确定性起点、同链两字段与独立回归。"""
from math import gcd

def n_of(h,a):
    H=a<<h
    return H**4+H**2-1

def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c-b*d

def conj(x):
    a,b=x
    return a-b,-b

def norm(x):
    return mul(x,conj(x))[0]

def jacobi(l):
    # 在整数 Eisenstein 环中逐项定义三次特征。取共轭只会交换方向。
    t=next(i for i in range(2,l) if pow(i,3,l)==1)
    ch={0:(0,0),1:(1,0),t:(0,1),t*t%l:(-1,-1)}
    c=[ch[pow(i,(l-1)//3,l)] for i in range(l)]
    a,b=map(sum,zip(*(mul(c[i],c[(1-i)%l]) for i in range(l))))
    assert norm((a,b))==l
    return a,b

def select(h):
    p=n_of(h%30,3)
    if h%5==1:
        assert p%11==0 and pow(4,5,11)==1
        return 11
    if h%5==3:
        assert p%31==0 and pow(4,5,31)==1
        return 31
    L=[7,13,31,61,151]
    cub=[l for l in L if pow(p,(l-1)//3,l)>1]
    neg=[l for l in L if pow(p,(l-1)//2,l)==(l-1 if l%4==1 else 1)]
    assert cub and neg
    choices=[]
    for l in cub:
        for r in neg:
            g,y=jacobi(l),jacobi(r)
            if l!=r:
                g=mul(mul(conj(g),conj(g)),mul(y,mul(y,y)))
            a,b=mul(g,g)
            num,den=2*a-b,norm(g)
            d=gcd(num,den)
            choices.append((den//d,num//d,l,r))
    return min(choices)

def seed(h):
    d,c,_,_=select(h)
    n=n_of(h,3)
    return c*pow(d,-1,n)%n

def dbl(t,n):
    return (t*t-2)%n

def tri(t,n):
    return t*(t*t-3)%n

def produce(h,a,t):
    n=n_of(h,a)
    if a==3:
        t=tri(t,n)
    for i in range(1,4*h):
        t=dbl(t,n)
        if i==h:
            y=t
        if i==2*h-1:
            v=t
        if i==3*h:
            if a==3:
                t=tri(tri(t,n),n)
            x=t
    passed=(t+v)%n==0 if a==1 else ((t-v)**2+t*v-3)%n==0 and (t+v+3)%n!=0
    return (x,y) if passed else None

def verify(h,a,pair):
    if a not in (1,3) or h<(2 if a==1 else 4):
        return False
    n=n_of(h,a)
    if len(pair)!=2 or any(type(t)!=int or not 0<=t<n for t in pair):
        return False
    x,y=pair
    for _ in range(h-1):
        x,y=dbl(x,n),dbl(y,n)
    return (x+y)%n==0 if a==1 else (x*x+y*y-x*y-3)%n==0 and (x+y+3)%n!=0

def packet(n,h,a,bits):
    if a not in (1,3) or not 2<=h<=n.bit_length() or n_of(h,a)!=n:
        return False
    b=n.bit_length()
    if len(bits)!=2*b or set(bits)-{"0","1"}:
        return False
    return verify(h,a,tuple(int(bits[i:i+b][::-1],2) for i in [0,b]))

def D(x,d,n):
    u,v=2,x
    for c in bin(d)[2:]:
        w=(u*v-x)%n
        u,v=(w,dbl(v,n)) if c=="1" else (dbl(u,n),w)
    return u%n

def check(h,a):
    n=n_of(h,a)
    if a==3 and isinstance(select(h),int):
        assert n%select(h)==0
        return False
    if a==3 and gcd(select(h)[0],n)>1:
        return False
    t=4 if a==1 else seed(h)
    pair=produce(h,a,t)
    if pair:
        assert verify(h,a,pair)
        word="".join(format(v,"0%db"%n.bit_length())[::-1] for v in pair)
        assert packet(n,h,a,word)
        assert not any(packet(n,h,a,w) for w in [word+"1",word[:-1],"1"*len(word)])
        assert pair==(D(t,a**3<<3*h,n),D(t,a<<h,n))
        assert D(t,(n+1)//(2*a),n)==(-2 if a==1 else 1)%n
        s=D(t,(n+1)//((2*a)<<h) *2,n)
        assert D(s,2**(h-2 if a==1 else h-1),n)==(0 if a==1 else 1)
    for bad in [(),(1,),(-1,0),(n,0),(1,1,1),(0,0)]:
        assert not verify(h,a,bad)
    assert D(1,4**h,n)==n-1
    return bool(pair)

def fixture():
    out=["import LucasQuartFold","namespace LucasQuart","set_option maxRecDepth 60000",
         "set_option maxHeartbeats 5000000","set_option exponentiation.threshold 1200"]
    for a,h in [(1,242),(3,194)]:
        p=n_of(h,a)
        x,y=produce(h,a,4 if a==1 else seed(h))
        out.append(f"theorem prime{a} : Nat.Prime {p} := by")
        out.append(f"  apply {'sound' if a==1 else 'mixed'} (i:={h-a//2-1}) _ {x} {y}")
        out.append("  · decide +kernel")
        if a==3:
            out.append("  · decide +kernel")
        out.append(f"  exact ⟨by decide,by decide,⟨{a},{h},by decide,by decide,by decide⟩,by decide⟩")
    out.append("end LucasQuart")
    with open("lean/LucasQuartExamples.lean","w",encoding="utf8") as f:
        print(*out,sep="\n",file=f)

if __name__=="__main__":
    for h in range(30):
        print(h,select(h))
    for l in [7,13,31,61,151]:
        assert all(l%d for d in range(2,l)) and pow(4,30,l)==1
        print(l,jacobi(l))
    for a in [1,3]:
        hits=[h for h in range(2 if a==1 else 4,260) if check(h,a)]
        print("确定性",a,hits)
    for h in (12,57,64,127,167,190,194):
        print("短字",h,sum(bool(produce(h,3,t)) for t in range(256)))
    assert n_of(3,3)==71*4681==332351
    assert not verify(3,3,(2,1))
    for h in (2,3):
        p=n_of(h,1)
        roots=[x for x in range(p) if verify(h,1,(x,2))]
        assert len(roots)==2**(h-2)
    for h in range(30):
        a=select(h)
        if not isinstance(a,int):
            _,_,l,r=a
            assert (l,r)==({2:(61,61),5:(61,61),7:(151,151),14:(61,61),17:(7,31),
                            19:(61,61),20:(7,151),25:(61,7),29:(7,31)}.get(h,(13,13)))
            for t in (l,r):
                assert n_of(h,3)%t==n_of(h+30,3)%t
    print("字段与表通过")
