"""旧八次族的多项式线性消元。只解整数矩阵的有理核，不用格约化。"""
from math import lcm
from flint import fmpq_poly as P, fmpz_mat
from math import comb


def make(A):
    w = P([0,1])
    J = w*w+w+1
    G = w**4+w*w+1
    N = 2*(w*w-3)*G-1+A*G*(w**4-3*w*w+1)
    a,d = 6,17
    cols = [(i,l) for i in range(d+1) for l in range(3*a-i)]
    system = []
    for j in range(a):
        mod = N**(a-j)
        c = []
        for i,l in cols:
            p = P() if i<j else ((-1)**(i-j)*comb(i,j)*J**(d-i)*w**l)%mod
            c.append([p[t] for t in range(mod.degree())])
        for row in zip(*c):
            scale = lcm(*(int(v.denominator) for v in row))
            system.append([int(v*scale) for v in row])
    mat = fmpz_mat([list(row) for row in system])
    ker,r = mat.nullspace()
    assert r and r>=len(cols)-len(system)
    pieces = [P() for i in range(d+1)]
    for t,(i,l) in enumerate(cols):
        pieces[i] += ker[t,0]*w**l
    assert any(pieces)
    scale = 1
    for j in range(a):
        val = sum((-1)**(i-j)*comb(i,j)*J**(d-i)*pieces[i] for i in range(j,d+1))
        quotient,rem = divmod(val,N**(a-j))
        assert not rem
        scale = lcm(scale,*(int(v.denominator) for v in quotient))
    pieces = [p*scale for p in pieces]
    assert all(not p or p.degree()+i<3*a for i,p in enumerate(pieces))
    print('kernel',A,len(cols),len(system),r,max(abs(int(c)).bit_length() for p in pieces for c in p))
    for v in [2,-6,24,-24,10**6]:
        for u in range(-10,11):
            q = 1+u*int(J(v))
            if int(N(v))%q==0:
                z = sum(int(p(v))*u**i for i,p in enumerate(pieces))
                assert z%q**a==0


def equations():
    count = 0
    for A in [6,20]:
        for w in list(range(-32,0))+list(range(1,33)):
            B,C,R = 2-4*A*w,(8*A-6)*w-8*A-4,12*w+8*A-4
            J = w*w+w+1
            D = A*J+B
            for u in range(-210,211):
                q = 1+u*J
                if not q:
                    continue
                k,r = divmod(D*J+C-u*u-R*u,q)
                if r:
                    continue
                t = D-k*u
                T = k*k+2*A
                m = T*t-A*A*J-2*A*B-A*(R-48)*k
                assert J*t==u*u+R*u+k-C
                assert J*m==(B-t)**2+k*(R*B+48*A*J)-R*k*t+k*k*(k-C)
                x = P([0,1])
                f = x*x+2*A
                V = m+A*A*J+2*A*B+A*(R-48)*x
                g = (D*f-V)**2+R*x*(D*f-V)*f+x*x*(x-C)*f*f-J*x*x*V*f
                assert g.degree()==7 and g[7]==1 and not g(k)
                assert any(v==k for v,_ in g.roots())
                count += 1
    print('roots',count)


if __name__=='__main__':
    equations()
    make(6)
    make(20)
