"""低命中率样本。先独立制备，只交 C、H，再用不含未知倍数的格恢复。"""
from math import gcd, isqrt
from fractions import Fraction as Q
from sys import argv
from flint import fmpz_poly
from recover_pair import basis, roots, taylor, exact, disk
from cubic_lattice import reduce


def prepare():
    H = 3**36
    g = 2**55
    found = []
    for U in range(2**15+1,2**16,2):
        p = 1+U*g*H
        if U%3==0 or any(gcd(U,V)>1 for V in found):
            continue
        if pow(2,p-1,p)!=1:
            continue
        if all(any(pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//l,p)-1,p)==1
                   for a in range(2,50)) for l in (2,3)) and (H*g)**2>p:
            found.append(U)
        if len(found)==2:
            break
    u,v = found
    p,q = 1+u*g*H,1+v*g*H
    C = p*q
    assert C**2<=H**9 and gcd(u,v)==1 and (C-1)%H==0
    rate = Q(4,9*u*v)
    assert rate< Q(1,2**30)
    disk.mkdir(exist_ok=True)
    (disk/'rare.txt').write_text(f'{C} {H}')
    print('prepared',C.bit_length(),rate)


def blind(C,H):
    M = 4*((C-1)//H)
    W = 1 << ((C.bit_length()+15)//16)
    top = (isqrt(C)-1)//H
    L,U = 1<<(top.bit_length()-1),top+1
    for d in range(2,97):
        D = d+1
        a = sum(C**i < (H*L)**D for i in range(1,D))
        b = sum(M**i*W**D<L**D for i in range(1,D))
        if (D**D << (d*D//2))*C**(a*(a+1))*M**(b*(b+1))*U**(d*D)*W**(2*b*D)<(H**a*L**(a+b))**(2*D):
            break
    else:
        raise ValueError
    z,mat = basis(C,M,H,a,b,d,U)
    print('rare grid',d,a,b,'missing bound',W,flush=True)
    v,stats = reduce(mat)
    assert 0<sum(map(abs,v))*W**b<H**a*L**(a+b)
    P = [exact(x,U**i) for i,x in enumerate(v)]
    assert all(x%M**max(0,b-i)==0 and taylor(P,z,i)%C**max(0,a-i)==0 for i,x in enumerate(P))
    rr = sorted(roots(P,top.bit_length())[0])
    assert rr == sorted(int(x) for x,_ in fmpz_poly(P).roots() if 0<=x<2**top.bit_length())
    hits = [t for t in rr if L<=t<U and C%(H*t+1)==0 and t<=W*gcd(t,M)]
    assert hits and all(t>gcd(t,M) for t in hits)
    print('rare hits',len(hits),'actual missing',[t//gcd(t,M) for t in hits],stats)


if __name__=='__main__':
    if argv[1]=='prepare':
        prepare()
    else:
        blind(*map(int,(disk/'rare.txt').read_text().split()))
