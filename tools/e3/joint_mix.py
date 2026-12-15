"""互素未知块与已知标签。严格检查有限行列式，未达界可以退回枚举。"""
from joint import *

def catch(n,F,blocks,s,U,V,a,c):
    if s<1 or gcd(n,F*prod(z[0] for z in blocks))!=1:raise ValueError
    D=2*s+1
    target=F**(2*s)
    loss=(U*V)**(s*(s+1))*D**D*2**(s*D)
    for C,B,t in blocks:
        if not 0<=t<=2*s:raise ValueError
        target*=B**t
        loss*=C**(t*(t+1))
    if loss*F**(2*s*D)>=target**(2*D):raise ArithmeticError('窗口未达界')
    m=[F**(2*s-i)*prod(C**max(t-i,0) for C,B,t in blocks) for i in range(D)]
    d=[n**max(s-i,0) for i in range(D)]
    w=[V**max(s-i,0)*U**max(i-s,0) for i in range(D)]
    def value(r,i):
        return sum(r[j]*d[j]*comb(j,i)*a**(j-i) for j in range(i,D))
    rows=[]
    for j in range(D):
        r=[0]*D
        r[j]=m[j]
        for i in reversed(range(j)):r[i]=-value(r,i)*pow(d[i],-1,m[i])%m[i]
        rows.append([x*y for x,y in zip(r,w)])
    def check(r):
        if not any(r) or sum(map(abs,r))>=target or any(x%y for x,y in zip(r,w)):return False
        h=[int(x//y) for x,y in zip(r,w)]
        return all(value(h,i)%m[i]==0 for i in range(D))
    mat=fmpz_mat(rows)
    assert mat.det()==prod(m)*prod(w)
    r=short(mat,check)
    c['混合格']+=1
    h=[int(x//y)*z for x,y,z in zip(r,w,d)]
    for z,_ in fmpz_poly(h).roots():
        x=int(z)
        if 1<x<n and n%x==0:return x
    return None

def clear(n,F,blocks,s,c):
    if n<(F*prod(B for _,B,_ in blocks)-1)**2:return True
    for a in [1,-1]:
        for j in range(1,n.bit_length()//2+1):
            l=1<<j
            U=min(2*l-1,isqrt(n))
            if U<l:continue
            try:
                if catch(n,F,blocks,s,U,n//l,a,c):return False
            except ArithmeticError:
                for x in range(l+(a-l)%F,U+1,F):
                    c['枚举']+=1
                    if not n%x:return False
    return True

def mixed(n,limit,blocks,z,s,c):
    P,M,e=shape(n)
    if not 0<=z<1<<n.bit_length():return False
    tags=factors(M,limit,c)
    F=P*prod(tags.values())
    m=F
    for C,B,t in blocks:
        if not 1<B<=C or gcd(m,C)!=1 or any(C%i==0 for i in range(2,B)):return False
        m*=C
        if P*M%m:return False
        tags[C]=C
    if not tags or not clear(n,F,blocks,s,c):return False
    g=1
    for i in range(n.bit_length()//32):
        t=z+5*i
        if fmpz(t+2).jacobi(n)!=-1 or fmpz(t-2).jacobi(n)!=-e:continue
        r=min(tags)
        w=leaves(t,P*M//4,n,tags,c,'个数')
        if trace(w[r],r,n,c):return False
        for r,x in w.items():
            if x:
                g=g*x%n
                del tags[r]
        if not tags:return bool(g)
    return False

if __name__=='__main__':
    # 两标签，同一公开规则从试除后余块取未知块。另测重叠与虚报下界。
    for i in range(80,500):
        F=4*3**i
        C=5*7*11**(i//2)
        n=F*C+1
        if not fmpz(n).is_probable_prime():continue
        c=Counter()
        blocks=[(C,5,0)]
        z=next((z for z in range(100) if mixed(n,3,blocks,z,3,c)),None)
        if z is None:continue
        assert not mixed(n,3,blocks+blocks,z,3,c)
        assert not mixed(n,3,[(C,6,0)],z,3,c)
        print('混合',i,n.bit_length(),z,c)
        break
    else:raise ArithmeticError
    # 真因子同时含已知模数与两个未知块中的真约数。
    F=next(2**j for j in range(100,120) if gcd(1+65*2**j,5005)==1)
    x=1+F*5*13
    y=1+F*((-65*pow(x,-1,5005))%5005)
    assert (x*y-1)%(F*5005)==0
    c=Counter()
    d=catch(x*y,F,[(35,5,1),(143,11,1)],3,x,y,1,c)
    assert d and (x*y)%d==0
    print('混合格命中',d,c)
