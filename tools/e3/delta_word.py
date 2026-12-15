"""在素数生成端只重试缺失的标签。原字平均和树内费用分账。"""
from sync_gate import *
from flint import fmpz
from fractions import Fraction as F
from joint import leaves,trace

def repair_tree(n,z,A,tags,limit):
    W=ONE
    h=Ring(n)
    S=list(tags)
    K=n+1
    def visit(y,T):
        if len(T)==1:return T if y==ONE else []
        l=len(T)//2
        a,b=T[:l],T[l:]
        return visit(h.power(y,prod(b)),a)+visit(h.power(y,prod(a)),b)
    for j in range(limit):
        c=(z+j)%n
        if 2 in S and jacobi(c*c+1,n)!=-1:continue
        R=1
        for r in S:
            a=K
            while a%r==0:R*=r;a//=r
        h.cost['投影']+=1
        V=h.power(h.param(c),K//R)
        W=h.mul(W,V)
        S=visit(h.power(V,R//prod(S)),S)
        if not S:
            w=format(h.encode(W),f'0{n.bit_length()}b')
            assert verify_word(n,w,A,tags)
            return w,h.cost
    return None,h.cost

def mean():
    # 定点向下取整每次乘积，尾和按全部整数估计。
    N=50000
    D=10**18
    value=F(2)+F(1,N)+F(9,4*3**20)
    for l in range(2,21):
        a=D
        for p in primes(N):
            if p>2:a=a*(p**l-1)//(p**l)
        value+=1-F(a,D)
    assert value<F(225982,100000)
    print('位置上界',value,float(value))

def compare():
    for j,z0 in zip((40,80,160,240),(52,6,1,0)):
        P=1<<j
        A0=P*3**j*5*7*11*13*17
        n=next(v for d in range(1,20000,2) if fmpz(v:=A0*((1<<(2*j))+d)-1).is_prime())
        b=n.bit_length()
        A,tags=smooth(n,b)
        a,c=repair_tree(n,z0,A,tags,b//32)
        old,d=repair(n,z0,A,tags,b//32)
        assert a==old and a
        t=2*Ring(n).param(int(a,2))[0]%n
        e=Counter()
        vals=leaves(t,A//4,n,{p:p for p in tags[1:]},e,'个数')
        assert not trace(vals[tags[1]],tags[1],n,e)
        assert gcd(prod(2-trace(v,4,n,e) for v in vals.values()),n)==1
        print(b,c,d,e,flush=True)
    for n in [59,419,9239]:
        b=n.bit_length()
        A,T=smooth(n,n)
        c,d=Counter(),Counter()
        for z in range(1<<b):
            w,r=repair_tree(n,z,A,T,12)
            v,s=repair(n,z,A,T,12)
            assert w==v and r['投影']==s['投影']
            c.update(r);d.update(s)
        print('穷尽原字',n,1<<b,c,d,flush=True)
if __name__=='__main__':
    mean()
    compare()
