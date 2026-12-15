"""一次性复核常数界、旧族扰动及结式。所有多项式和余类都走整数运算。"""
from itertools import product
from math import prod,isqrt
from flint import fmpz_poly
from tri_search import values,forms
from star_search import family


def constants():
    s = fmpz_poly([0,1])
    hs,n = family(s)
    assert n.factor()==(1,[(n,1)])
    residues = [-1,-12*s-5,19,348*s+215]
    assert [n%f for f in hs]==residues
    for A in [6,20,-1]:
        N = n if A<0 else values(s,A)[1]
        cap = 0
        for ids in product(range(4),repeat=3):
            p = sum(forms[i][0] for i in ids)
            r = (p*p-3)//2
            t = sum(forms[i][1] for i in ids)
            D = prod(hs[i] for i in ids)
            F = (A*(s*s-p*s+1+r-t)+2 if A>0 else
                 s*s+(4-p)*s+10-4*p+3+r-t)
            q,v = divmod(N,D)
            assert q==F and v.degree()<=5
            cap = max(cap,sum(abs(int(z)) for z in list(v)))
            if A==6 and F(0)%8==0:
                assert prod(forms[i][1] for i in ids)==1
            if A==20:
                assert F(0)%4==2
            if A<0:
                assert F(0)%2==1
        assert cap<=10000
        print('tail',A,cap)
        if A>0:
            assert N.factor()==(1,[(N,1)])
            for sign in [-1,1]:
                w = sign*s
                H = s*s+w+1
                L = A*H**2+(2-4*A*w)*H+(8*A-6)*w-8*A-4
                R = 12*w+8*A-4
                assert N==L*H**2+R*H-1
                for eps in [-1,1]:
                    for x in [2,254,256,258,1024,4096]:
                        f = x*H+eps
                        rem = A-eps*x*(2-4*A*w)+x*x*((8*A-6)*w-8*A-4)-eps*x**3*R-x**4
                        assert not (x**4*N-rem)%f
                        u = eps*x
                        short = A*H+2-4*A*w-u*((8*A-6)*w-8*A-4)+u*u*R+u**3
                        assert not (u**3*N+short)%f
                w0 = 6*sign
                p0 = 5 if A==6 else 3
                for u in range(p0):
                    assert (A*H(6)+2-4*A*w0-u*((8*A-6)*w0-8*A-4)+u*u*R(6)+u**3)%p0
    low = []
    mixed = []
    for i,H in enumerate(hs):
        for e in [-1,1]:
            for a in range(2,256,2):
                low.append(abs(int(n.resultant(a*H+e))))
            for j,J in enumerate(hs):
                if i==j:
                    continue
                m = (forms[i][0]-forms[j][0])//2
                b = (forms[i][1]-forms[j][1])//2
                c,d = forms[j]
                det = b*b-m*b*c+m*m*d
                assert abs(det)==1
                I = det*(b-m*(s+c))
                assert (I*(H-J)-2)%J==0
                for z in [-1,1]:
                    P = (I*(z*n-e))%J
                    assert P.degree()<=1 and all(abs(v)<=348 for v in list(P))
                    for k in range(-10,11):
                        f = (P+k*J)*H+2*e
                        assert f and f.degree()<=4
                        mixed.append(abs(int(n.resultant(f))))
    for name,v in [('low',low),('mixed',mixed)]:
        assert 0<min(v) and max(v)<2**73
        print(name,len(v),max(v).bit_length())
    for p in [2,3,5,7,11,13,17]:
        print('local',p,[int(f(6))%p for f in [*hs,n]])


def small():
    # 不限符号，用整除和平方根独立筛出全部真实同向小解。
    for H in range(3,800,2):
        if H%5!=3 or any(H%d==0 for d in range(2,isqrt(H)+1)):
            continue
        n = H**4+H**2-1
        for a in range(2,H+2,2):
            assert all(n%(H*a+e) for e in (-1,1))
    # 还原不同方向时检查极小进位。保留原族未闭合的同向小例。
    assert 671==11*61 and 671==values(2,6)[1]
    assert family(456)[1]%59==0
    assert family(28)[1]%31**2==0
    print('small ok')


if __name__=='__main__':
    constants()
    small()
