"""把二部前缀移回制证，逐例复算依赖层数和两种位宽的主体费用。"""
from fractions import Fraction as Q
from math import gcd
from sys import argv
import json
from twin_race import source, Graph, base, kernel
from recover_trace import power, D


def bill(size):
    n,F,r = source(size)
    (a,z),(u,rows) = json.loads((base/f'proof-{size}.json').read_text())
    g,l = n.bit_length(),r.bit_length()
    prime = 3 if size==962 else 2
    b = 1
    while (prime**b)**10<r**3:
        b += 1
    v,i = power(a,(r-1)//prime**b,r)
    assert v==z
    j = (b-1)*(prime-1)+(prime==3)
    _,x,p,w,pd,vd,gd,body,old = rows[-1]
    f = 4
    while f<=F and ((r-1)%(2*(F//f)) or r<4*(F//f)):
        f *= 2
    assert f<=F
    H = F//f
    h = H.bit_length()-1
    val = D(x,H,n)
    assert val==D((-u*u-2)%n,H*(4*r-3),n)
    G = Graph(n)
    t = val,0
    for _ in range(f.bit_length()-3):
        t = G.dbl(t)
    assert (G.exp(t,2*r-1,True)[0]+t[0])%n==0 and gcd(t[0],n)==1
    assert G.cost==w-h and G.peak==vd-h
    q = Q(r-1,2**l)*Q(prime-1,prime)*Q((n+1)*(r-1),2**(g+1)*r)
    work = kernel(j,l)+kernel(G.cost,g)
    assert work==old-kernel(h,g)
    print(size,'log f',f.bit_length()-1,'aux',i,j,'projection',p+h,'verify',G.cost,
          'depths',pd+h,G.peak,gd,'one',i+j+1+p+w,'ver',j+G.cost,'body',body,work,
          'aux unit screens',float(Q(r-1,2**l)/q),'aux Jacobi',prime==2)


if __name__=='__main__':
    for item in argv[1:]:
        bill(int(item))
