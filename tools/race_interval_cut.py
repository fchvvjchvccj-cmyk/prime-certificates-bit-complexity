"""用公开余数截断可能的实际阶商。入口不读任何因子表。"""
from race_interval import *
from math import factorial

def plan(n,limit=None):
    if n<=3 or n%2==0:return
    # 仅试除三个固定小数，包含的全部赋值组成 A。
    C=n-1
    tags=[]
    for p in (3,5,7):
        if C%p==0:tags.append(p)
        while C%p==0:C//=p
    A=(n-1)//C
    if A<4:return
    R=(C-1)%A+1
    K=2*(C-R)//(A*R)
    if K>(n.bit_length() if limit is None else limit):return
    J=gcd(C,factorial(K))
    B=C//J
    if B>1:return A,C,R,K,J,B,tags

def validate(n,route,z):
    A,C,R,K,J,B,tags=route
    if not 0<z<n or pow(z,n-1,n)!=1:return False
    w=pow(z,A*J,n)-1
    for p in tags:w=w*(pow(z,(n-1)//p,n)-1)%n
    return w%n!=0

def verify(n,z):
    v=plan(n)
    return bool(v and validate(n,v,z))

def generate(n):
    if v:=plan(n):
        for z in (2,3,5,7):
            if validate(n,v,z):return z

def experiment():
    from flint import fmpz
    count=hits=sub=anon=evil=0
    example=None
    for n in range(10003,200001,8):
        z=generate(n)
        if z:assert verify(n,z)
        if not fmpz(n).is_prime():
            assert not z
            if n<2000+10003 and plan(n):
                for a in range(n):
                    assert not verify(n,a)
                    evil+=1
            continue
        count+=1
        if not z:continue
        hits+=1
        A,C,R,K,J,B,tags=plan(n)
        if A**3<n and K>=2:
            sub+=1
            if any(B%p==0 for p in range(2,K+1)):
                anon+=1
                if not example:example=n,z,plan(n)
    print('cut',count,hits,sub,anon,example,evil)
    for n in (55,1651,13201,14299,385,539,137**2):
        if not fmpz(n).is_prime():assert not generate(n)
    for A in range(4,35):
        for f in range(1,32):
            for t in range(1,20):
                for u in range(1,20):
                    C=A*f*f*t*u+f*(t+u)
                    R=(C-1)%A+1
                    K=2*(C-R)//(A*R)
                    assert K>=f and C%f==0
    print('coverage OK')

if __name__=='__main__':experiment()
