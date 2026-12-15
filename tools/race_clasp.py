"""二次收缩判据。判定代码不试除大数，不接收真值分解。"""
from math import gcd
from race_thirteen import project, maincheck, I, factors

# 以 u²=3u+1 表示二次代数，A=3u−11，范数为 13。
def mul(x,y,n):
    a,b=x
    c,d=y
    p=a*c
    q=b*d
    return ((p+q)%n,((a+b)*(c+d)-p+2*q)%n)
def quadratic(n):
    a=(-11,3)
    z=(1,0)
    for bit in bin((n-1)//2)[2:]:
        z=mul(z,z,n)
        if bit=="1":
            z=mul(z,a,n)
    return z in [(0,1),(0,n-1)]

def auxiliary(c,h):
    if c<=1 or (c-1)%h: return None
    if h==2: return (0,c-1)
    for a in [13,5,3,2,7,11,17,19,23,29,31,37,41,43,47]:
        z,ok=project(c,h,a)
        if ok: return a,z
    return None

def verify(n,z,w,use_grid=False):
    if n<=1 or n%12!=1 or n%13==0: return False
    P=(n-1)&(1-n)
    c=(n-1)//(3*P)
    d=(n+1)//2
    if c<=1 or c%(2*P)!=1: return False
    if not (0<z<c and 0<w<d and pow(z,P,c)==c-1 and pow(w,P//4,d)==d-1):return False
    if not quadratic(n) or gcd(pow(13,3*P,n)-1,n)!=1:return False
    # 直接型不读任何格证书；增强型须实际运行第一层确定性终检。
    if P**6>=n:return True
    if not use_grid:return False
    from race_thirteen_grid import rough
    b=rough(n,P,c,2*P)
    return b>0 and 3*n<=P**4*b**2 and 9*n<=2*P**5*(P+1)**2

def search(s,count,extra):
    P=1<<s
    k=((P**4 << (2*s//5))//6 if extra else P**4//12)
    k+=((1-3*P-6*P*P*k)*pow(6*P*P,-1,13))%13
    for a in range(k,k+13*count,13):
        c=1+2*P*a
        n=1+3*P*c
        d=(n+1)//2
        if n%5!=3:continue
        if not I(c).is_probable_prime() or not I(d).is_probable_prime():continue
        v=auxiliary(c,2*P)
        w=auxiliary(d,P//2)
        if not v or not w:continue
        if not quadratic(n):continue
        assert maincheck(n)
        print("found",s,n,n.bit_length(),c,d,v,w,"direct",verify(n,v[1],w[1]),"cost",[(x.bit_length(),x.bit_count()) for x in ((n-1)//2,(c-1)//(2*P),(d-1)//(P//2),3*P)],flush=True)
        return n,v[1],w[1]

def audit(limit):
    stat=[0]*5
    seen={}
    for n in range(13,limit+1,12):
        if n%13==0:continue
        P=(n-1)&(1-n)
        c=(n-1)//(3*P)
        d=(n+1)//2
        if c<=1 or c%(2*P)!=1:continue
        stat[0]+=1
        q=quadratic(n)
        prime=bool(I(n).is_prime())
        assert not prime or q==(pow(n,6,13)==12)
        if not q:continue
        stat[1]+=1
        a=auxiliary(c,2*P)
        b=auxiliary(d,P//2)
        if a and b:
            stat[2]+=1
            ok=verify(n,a[1],b[1])
            if ok:
                assert prime and not verify(n,0,b[1])
                stat[3]+=1
                if n%13==2:stat[4]+=1
            for name,m in [('c',c),('d',d)]:
                if not I(m).is_prime():seen.setdefault(name,(n,m,a,b,ok,factors(m)))
    print("clasp",stat,seen)

if __name__=="__main__":
    audit(500000)
    for s in (6,10,16,24,32):
        search(s,400000,False)
