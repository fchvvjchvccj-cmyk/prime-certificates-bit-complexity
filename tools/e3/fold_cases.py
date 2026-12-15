"""余数缺项与双标量回归。分解层反例不冒充真正伪素数。"""
from math import gcd,isqrt
from flint import fmpz
from fold_grid import P,lo,step,B

def digits():
    # 首个由短范围搜索找到，第二个由 h 窗口的整数平方根构造。
    for j,k,r,l,expected in [(21,30,981,11,(False,True)),(33,2,6697831,9,(True,False))]:
        p=1<<j
        s=1+p*l-r
        e=1+p*k
        n=(1+p*e*r)*(1+p*e*s)
        t=(n-1-p)//(p*p)
        assert 1<=r<=s and n==1+p*(1+p*t) and t%6==5
        assert 64*n<=p**4*e**2 and 4096*n*n<=p**13
        assert (t%p==1+p//2,t//p%p==p//2)==expected
        print('压缩反例',j,k,r,l,t%p,t//p%p)

def signs():
    found={}
    for i in range(40000):
        t=lo+i*step
        C=1+P*t
        n=1+P*C
        if '辅过主败' not in found and n%25==0 and fmpz(C).is_probable_prime():
            if pow(3,(C-1)//2,C)==C-1 and pow(3,(n-1)//2,n)!=n-1:
                found['辅过主败']=i
        if '主过辅败' not in found and C%5==0 and fmpz(n).is_probable_prime():
            if pow(3,(n-1)//2,n)==n-1 and pow(3,C,n)!=3 and pow(3,(C-1)//2,C)!=C-1:
                found['主过辅败']=i
        if len(found)==2:
            break
    print('标准位长',found)
    assert len(found)==2

def zero():
    p,t=32,935
    c=1+p*t
    n=1+p*c
    assert t%6==5 and n%121==0 and pow(3,c,n)==3
    assert pow(3,(n-1)//2,n)!=n-1 and pow(3,(c-1)//2,c)==c-1
    print('退化',n,c,t)

def edge():
    for j in (5,7,141):
        p=1<<j
        x=isqrt(p**13//4096)
        assert 4096*x*x<=p**13<4096*(x+1)**2
        a=p**4*B**2//64
        assert 64*a<=p**4*B**2<64*(a+1)
        print('边界',j,x.bit_length(),a.bit_length())
if __name__=='__main__':
    signs()
    zero()
    edge()
    digits()
