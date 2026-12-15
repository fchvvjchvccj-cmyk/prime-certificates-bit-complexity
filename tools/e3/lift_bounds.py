"""证明预算只用整数和有理数，复查边界、重复因子与字段。"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from lift_public import build,data
from lift_grid import read,digits,split
from lift_cert import recover,verify
from lift_elim import solve

def shift(j):
    z=594*(87*j//64)-90*((161*j+31)//32)-1056*((20*j+63)//64)
    return z-(33**33*2**528).bit_length()

def small(d,a,u,c,h,j):
    D=d+1
    gap=2*a*D-(c-u+h)*a*(a+1)-u*(d-a)*(d-a+1)
    assert 2*a<d
    extra=D*D.bit_length()+d*D//2+2*D
    print('小格',d,a,gap,extra,j*gap-extra,extra//gap+1)
    assert j*gap>extra

def curve(h):
    M=(h-2)**2
    D=(h+1)**2-M
    J=(h*(h+1)**2-(h-3)*M)//2
    margins=[]
    for i in range(34,60):
        u,v=Q(i+1,100),Q((118 if i==34 else 120)-2*i,100)
        gap=2*M-(J-2*M)*u-(J-3*M)*v
        extra=2*J-5*M+Q(D*(D-1),4)+D*(h+1).bit_length()
        margins.append(192*gap-extra)
    print('曲线',h,M,D,J,min(margins))
    assert min(margins)>0

def fields():
    n=int(Path('checkpoints/new.n').read_text())
    P,C,t=read(n)
    e=recover(n)
    z,A=pow(3,(e-1)//P,e),pow(3,C//e,n)
    d,b=e.bit_length(),n.bit_length()
    def enc(z,A):
        return format(z,'0%db'%d)+format(A,'0%db'%b)
    def check(s):
        if len(s)!=d+b:
            return False
        return verify(n,e,int(s[:d],2),int(s[d:],2))
    text=enc(z,A)
    assert check(text)
    assert all(not check(text[:i]) for i in range(len(text)))
    assert all(not check(text+tail) for tail in ('0','1','01'*100000))
    assert all(not check(enc(x,y)) for x,y in [(1,A),(e,A),(z,0),(z,n),(z,1),(z,2)])
    V=pow(2,P//2,n)
    assert V!=n-1 and pow(V,e,n)!=n-1
    print('字段',len(text),e%3,n%3,(C//e).bit_count(),((e-1)//P).bit_count())

def cases():
    for i,(j,k,r,l) in enumerate(data()):
        n=int(Path('checkpoints',str(i)+'.n').read_text())
        P,C,t=read(n)
        assert (2*n)**32<=P**193
        assert solve(n)==[(k,r,l,1+P*(1+P*k)*r)]
        pair=split(n,P*(1+P*k))
        assert pair and pair[0]==1+P*(1+P*k)*r
        u,v,D,k0=digits(P,t)
        assert (u,v)==(k+l-r*(r-1),k*l+r*l-2*k*r*(r-1))
        print('旧窗口',i,t%P==1+P//2,P//4<=t//P%P<=3*P//4,k**64>=P**23)
    P=1<<192
    k=1<<65
    r=isqrt(P//(4*k))
    for a in (r,r+1,r+2):
        n=build(192,k,a,1)
        p,C,t=read(n)
        u,v,D,k0=digits(p,t)
        assert p==P and (2*n)**32<=P**193
        m=k+a-2*k*a*(a-1)
        print('借位',a,(m-v)//P,D>=0)
        assert u==k+1-a*(a-1) and ((m-v)//P)==(0 if a==r else -1)
    k=1<<69
    r=-pow(P*(1+P*k),-1,49)%49
    n=build(192,k,r,1)
    assert 0<r<49 and n%49==0 and (2*n)**32<=P**193
    assert solve(n)[0][3]%49==0
    print('重因子',r,n.bit_length())
    # 第二位所需进位随 j 增长，首位仍精确。
    for j in (200,400,800):
        P=1<<j
        k=1<<(7*j//20)
        r=1<<(j//2-2)
        n=build(j,k,r,1)
        p,C,t=read(n)
        u,v,D,k0=digits(P,t)
        assert p==P and (2*n)**5<=P**31 and u==k+1-r*(r-1)
        print('曲线进位',j,((v-k-r+2*k*r*(r-1))//P).bit_length())

if __name__=='__main__':
    print('偏移',min(i for i in range(1,200) if shift(i)>=0),max(i for i in range(1,200) if shift(i)<0),shift(192),shift(193))
    for d,a,h in [(512,138,48),(224,60,128),(208,56,256)]:
        small(d,a,Q(23,64),Q(161,32),Q(1,h),192)
    small(320,83,Q(34,100),Q(259,50),Q(1,200),192)
    small(4096,1063,Q(7,20),Q(26,5),Q(1,800),4096)
    curve(48)
    cases()
    fields()
