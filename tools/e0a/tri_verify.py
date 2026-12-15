"""不用概率判素结论，分开核验四个辅助域、方向和整数终检。"""
from math import gcd,isqrt,prod,lcm
from tri_search import values,forms,root,start
from gauss_pay import D


def data(h,A):
    j = int((root/f'valid-{h}-{A}').read_text())
    assert j>=0
    K = start(h)+3570*j
    s = K<<h
    return K,s,*values(s,A)


def poly(x,s,n):
    y = D(x,s,n)
    z = D(y,s,n)
    a = (x*x+y*y+z*z-x*y*z-4)%n
    assert a==(z-D(x,s+1,n))*(z-D(x,s-1,n))%n
    return a


def aux(h,K):
    s = K<<h
    return [pow((5,7)[m],K*(s+i),s*s+i*s+j) if j==1 else
            D(66,K*(s+i),s*s+i*s+j) for m,(i,j) in enumerate(forms)]


def auxiliary(s,h,K,hs,packet):
    B = 1<<h
    if not (K>0 and K%2 and B>16*K*K and h>=3 and s==B*K
            and len(packet)==4 and values(s)[0]==hs):
        return False
    return all(0<=x<r and (pow(x,B//2,r)==r-1 if i<2 else D(x,B//4,r)==0)
               for i,(r,x) in enumerate(zip(hs,packet)))


def relation(s,i,j):
    return s*s+i*s+j,2*s*s-4*i*s+2-4*j,j*(12*i*s-4),5-4*j


def finite(s):
    hs,n = values(s)
    for i,j in forms:
        H,L,R,c = relation(s,i,j)
        assert n+c==H*(H*L+R) and gcd(c,n)==1
        assert H>=10000 and H>=100*max(abs(L-2*H),abs(R)) and L%4==2
    assert s%2==0 and gcd(n,prod(hs))==1
    return n


def accept(n,s,h,K,packet,x):
    return (0<=x<n and n==finite(s) and auxiliary(s,h,K,values(s)[0],packet)
            and (x-2)**2%n!=0 and poly(x,s,n)==0)


def crt(a,u,b,v):
    assert gcd(u,v)==1
    return a+u*((b-a)*pow(u,-1,v)%v)


def beyond(s,hs,n,Q):
    # 每个素因子均有同一符号的 QH 方向，至多两个素因子。
    assert (min(hs)*Q-1)**3>n and (n+1)%Q==0
    pairs = lifts = roots = 0
    for H in hs:
        J = Q*H
        for G in hs:
            if H!=G:
                assert J*G>isqrt(n)
                for a in (-1,1):
                    for b in (-1,1):
                        q = crt(a%J,J,b*n%G,G)
                        pairs += 1
                        assert not (1<q<=isqrt(n) and n%q==0)
            elif (n+1)%J==0:
                M = (n+1)//J
                cap = M//(J-1)
                assert cap<=2*J
                for delta in range(M%J-2*J,cap+1,J):
                    if delta < -cap:
                        continue
                    lifts += 1
                    disc = delta**2+4*((M-delta)//J)
                    k = isqrt(disc)
                    if k*k==disc and (k-delta)%2==0:
                        roots += 1
                        q = 1+J*((k-delta)//2)
                        assert not (1<q<n and n%q==0)
            else:
                assert n%H not in (1,H-1)
    print('quarter',Q.bit_length()-1,pairs,lifts,roots)


def example(h,A):
    K,s,hs,n = data(h,A)
    packet = aux(h,K)
    assert auxiliary(s,h,K,hs,packet)
    for i,r in enumerate(hs):
        for v in (2,r,-1):
            fake = packet.copy()
            fake[i] = v
            assert not auxiliary(s,h,K,hs,fake)
    if A==0:
        x = D(-3,(n+1)//hs[0],n)
        assert accept(n,s,h,K,packet,x)
        assert all(not accept(n,s,h,K,packet,y) for y in [2,x+n,x-n,0])
        fields = [x]
    elif A==6:
        j = next(i for i in range(2,h*2+4) if (min(hs)*(1<<i)-1)**3>n)
        Q = 1<<j
        assert (n+1)%(Q*hs[0])==0
        v = D(66,(n+1)//(Q*hs[0]),n)
        x = -D(v,Q//2,n)%n
        assert gcd(x-2,n)==1 and poly(x,s,n)==0
        beyond(s,hs,n,Q)
        fields = [v]
    else:
        # A=20 用两个已认证迹逐个覆盖所有素因子，再合并余类。
        fields = [D(-3,(n+1)//r,n) for r in hs[:2]]
        for x,r in zip(fields,hs[:2]):
            assert gcd(x-2,n)==1 and D(x,r,n)==2
        u,v = hs[:2]
        assert u*v*5>isqrt(n)
        for a in (1,u-1):
            for b in (1,v-1):
                z = crt(a,u,b,v)
                for q in range(z,isqrt(n)+1,u*v):
                    assert q==1 or n%q
    (root/f'cert-{A}').write_text(' '.join(map(str,[s,*packet,*fields])))
    print('deterministic',h,A,K,n.bit_length(),[x.bit_length() for x in hs])


def partial():
    s = 12486
    hs,n = values(s)
    us = [1,7,1,1]
    W = lcm(*us)
    for (i,j),H,u in zip(forms,hs,us):
        p = H//u
        assert H==p*u and p>1 and all(p%m for m in range(2,isqrt(p)+1))
        _,L,R,c = relation(s,i,j)
        assert n+c==H*(H*L+R) and p>=8*abs(R)*u and 100*L<=201*H
        # 此处小例用完整的粗进位区间，避免套用渐近阈值。
        assert gcd(n,c)==1 and L%4==2 and p>100
        for k in range(-16*u**3+2,16*u**3,4):
            T = u*u*L-k
            E = u*R+k*p
            d = isqrt(E*E+4*c*T)
            if d*d==E*E+4*c*T:
                for e in (1,-1):
                    if (d-e*E)%(2*c)==0:
                        q = p*((d-e*E)//(2*c))+e
                        assert not (1<q<n and n%q==0)
    x = D(-3,(n+1)//hs[0],n)
    assert gcd(n,prod(hs))==1 and poly(x,s,n)==poly(D(x,W,n),s,n)==0
    assert (D(x,W,n)-2)**2%n
    print('partial',s,n,W)


def attack():
    # 只验全局非零会接受，尽管四个辅助数全为素数。
    for t in range(2,14,2):
        v = values(t)[1]
        assert all(v%(j*j) for j in range(2,isqrt(v)+1))
    v = values(14)[1]
    assert v%169==0 and poly(2+v//13,14,v)==0
    for a in range(13):
        ls = values(a)[0]
        assert not all(pow(y,6,13)==12 for y in ls[2:]) or 0 in [y%13 for y in ls[:2]]
    s = 10422216
    hs,n = values(s)
    assert n%169==0 and finite(s)==n
    for H in hs:
        assert not any(H%j==0 for j in range(3,isqrt(H)+1,2))
    x = 2+n//13
    assert 2<x<n and poly(x,s,n)==0 and (x-2)**2%n==0
    cases = hits = 0
    for s in range(2,34,2):
        for n in (9,15,25,27,35,49,81,121,125,169,225):
            for x in range(n):
                cases += 1
                if not poly(x,s,n):
                    hits += 1
                    assert all(poly(D(x,w,n),s,n)==0 for w in (0,2,3,7))
    # 在四个不同域内各取一个非平凡分支，通过 CRT 合并。
    r,n = 0,1
    for H in values(6)[0]:
        q = next(p for p in range(2*H+1,100000,2*H)
                 if all(p%v for v in range(2,isqrt(p)+1)))
        z = next(pow(v,(q-1)//H,q) for v in range(2,q) if pow(v,(q-1)//H,q)!=1)
        r,n = crt(r,n,(z+pow(z,-1,q))%q,q),n*q
    assert poly(r,6,n)==0 and gcd(r-2,n)==1 and n!=values(6)[1]
    print('attack',cases,hits,r,n)
    # 实际重构出两方向的正进位与负进位，不把五次式只测在无根例上。
    count = 0
    for t in range(4,120,2):
        for i,j in forms:
            H,L,R,c = relation(t,i,j)
            E = L-2*H
            for u in range(1,H,2):
                if H%u:
                    continue
                p = H//u
                for v in (1,-1):
                    for a in range(2,50,2):
                        q = a*p+v
                        N = values(t)[1]
                        if N%q:
                            continue
                        b = (N//q+v*c)//p
                        if b<=0 or (b*p-v*c)*q!=N:
                            continue
                        k = u*u*L-a*b
                        assert k%4==2
                        for x,f,d,e in [(a,1,c,v),(b,c,1,-v)]:
                            m = k*(2*f*u**3-e*x*k)
                            assert m!=0
                            assert (f*u*k**5-f*u**3*E*k**4+(2*f*u**5*R-m*H)*k**3
                                    -m*u*u*R*k*k+d*u*(2*f*u**3*k-m)**2)==0
                            count += 1
    assert count
    print('five',count)


if __name__=='__main__':
    for v in [(88,0),(88,20),(90,6)]:
        example(*v)
    partial()
    attack()
