"""同一窗口比较余数法、理想幂、归一递推及两层回代，所有数值均为精确数。"""
from fractions import Fraction as F
from math import comb, gcd, lcm, floor
from functools import reduce
from flint import fmpz_mat, fmpz_mpoly_ctx, fmpq_poly, fmpz_poly

ctx = fmpz_mpoly_ctx.get(["w", "u"])
w,u = ctx.gens()


def parts(A,x):
    J = x*x+x+1
    R = 12*x+8*A-4
    L = (A*J+2-4*A*x)*J+(8*A-6)*x-8*A-4
    g = x**4+x*x+1
    N = A*g*(x**4-3*x*x+1)+2*(x*x-3)*g-1
    assert N == J*J*L+R*J-1
    return J,R,L,N


def ordinary(A,a,T):
    J,R,L,N = parts(A,w)
    P,Q = u*u+R*u-L,1+J*u
    assert J*J*P == Q*Q+(R*J-2)*Q-N
    assert P == Q*((1-J*u)*P+u*u*(Q+R*J-2))-u*u*N
    for z in range(a,T//4+1):
        for i in range(z+1):
            for e,b in enumerate([1,w,w*w,w**3,w**4,w**5,u,w*u]):
                if 4*z+(e if e<6 else e-4)<=T:
                    yield b*P**i*Q**(z-i),0,4*z+(e if e<6 else e-4)


def normalized(A,a,T):
    J,R,L,_ = parts(A,w)
    P,Q = u*u+R*u-L,1+J*u
    # 正向齐次递推；负向用符号与额外分母恢复。
    D = [0*w,1+0*w]
    for i in range(1,a+1):
        D.append(P*D[-1]+A*Q**2*D[-2])
    D = [v*Q**(a+1-i) for i,v in enumerate(D)]
    def get(i):
        return (D[i],0) if i>=0 else ((-1)**(1-i)*D[-i],-i)
    for e in range(T-4*a+1):
        top = 4*a+e
        if e<2:
            for i in range(a+1):
                yield w**e*D[i+1],(a+i)//2,top
            continue
        for n in range(-a,a+2):
            c,t = get(n)
            b,v = get(n-1)
            assert v>=t
            p = w**(e-2)*(u*c*A**(v-t)+A*w*w*b)
            yield p,v+(a+n)//2,top
        for j in range(1,e//2):
            yield w**(e-2-2*j)*u**j*(u*D[a+1]+A*w*w*D[a]),(2*a+1+j)//2,top


def bits(vec):
    return max((abs(int(x)).bit_length() for x in vec),default=0)


def solve(label,mat):
    M = fmpz_mat(mat)
    ker,r = M.nullspace()
    assert r>0
    print(label,M.nrows(),M.ncols(),r,bits(M.entries()),end=" | ")
    return ker,r


def old(A,a,d,terms):
    x = fmpq_poly([0,1])
    J,_,_,N = parts(A,x)
    mat = []
    for j in range(a):
        mod = N**(a-j)
        block = []
        for l,i in terms:
            p = fmpq_poly() if i<j else ((-1)**(i-j)*comb(i,j)*J**(d-i)*x**l)%mod
            block.append([p[t] for t in range(mod.degree())])
        for row in zip(*block):
            scale = lcm(*(int(v.denominator) for v in row))
            mat.append([int(v*scale) for v in row])
    return fmpz_mat(mat),solve("旧",mat)


def verify(A,a,d,terms,M,vecs):
    assert (M*vecs).is_zero()
    assert vecs.rank()==vecs.ncols()
    x = fmpq_poly([0,1])
    J,_,_,N = parts(A,x)
    h = 0
    if A==6:
        # 用两个独立向量施加一个点值条件，另作非空根恢复回归。
        v = [sum((-2)**l*20**i*int(vecs[z,j]) for z,(l,i) in enumerate(terms)) for j in range(vecs.ncols())]
        b = 1 if v[0] else 0
        a0 = next((i for i,x in enumerate(v) if x),None)
        test = [int(vecs[z,b]) if a0 is None else
                v[a0]*int(vecs[z,b])-v[b]*int(vecs[z,a0]) for z in range(len(terms))]
        poly = [0]*(d+1)
        for val,(l,i) in zip(test,terms):
            poly[i] += val*(-2)**l
        assert any(poly)
        roots = fmpz_poly(poly).roots()
        assert any(y==20 for y,_ in roots)
        for y,_ in roots:
            y = int(y)
            J0,R,L,N0 = parts(6,-2)
            q = 1+J0*y
            assert sum(v*y**i for i,v in enumerate(poly))==0
            if N0%q:
                continue
            k,rem = divmod(L-y*y-R*y,q)
            other = -R-k*J0-y
            assert not rem and q*(1+J0*other)==-N0
            if y==20:
                assert other==-4 and q==61 and N0==671
        print("定点根",len(roots),end=" | ")
    for j in range(vecs.ncols()):
        vec = [int(vecs[i,j]) for i in range(len(terms))]
        g = reduce(gcd,vec)
        v = [t//g for t in vec]
        h = max(h,bits(v))
        c = [fmpq_poly() for _ in range(d+1)]
        for val,(l,i) in zip(v,terms):
            c[i] += val*x**l
        for t in range(a):
            G = sum((-1)**(i-t)*comb(i,t)*c[i]*J**(d-i) for i in range(t,d+1))
            z,r = divmod(G,N**(a-t))
            assert not r and all(b.denominator==1 for b in z)
        if j:
            continue
        nroots,passed = 0,0
        for s in [2,-2,6,-6,24,-24,10**6,-10**6]:
            J0,R,L,N0 = parts(A,s)
            f = fmpz_poly([int(p(s)) for p in c])
            if not f:
                continue
            for root,_ in f.roots():
                y = int(root)
                nroots += 1
                assert f(y)==0
                q = 1+J0*y
                if not q or N0%q:
                    continue
                k,rem = divmod(L-y*y-R*y,q)
                assert not rem and int(f(y))%q**a==0
                other = -R-k*J0-y
                assert q*(1+J0*other)==-N0
                if y*other<0 and y%2==other%2==0:
                    passed += 1
                    assert 1<abs(q)<N0
        print("根/过",nroots,passed,end=" | ")
    print("本原",h)


def run(A,d,a,alpha):
    bound = a*(4-alpha)-1
    T = floor(bound+alpha*d)
    allterms = [(v-2*i,i) for v in range(T,-1,-1) for i in range(v//2+1)]
    terms = [(l,i) for l,i in allterms if i<=d and l+(2-alpha)*i<=bound]
    good = set(terms)
    bad = [x for x in allterms if x not in good]
    print("参数",A,d,a,alpha,T)
    M,(ker,r) = old(A,a,d,terms)
    verify(A,a,d,terms,M,fmpz_mat([[ker[i,j] for j in range(r)] for i in range(len(terms))]))
    def weight(x):
        return x[0]+2*x[1]
    for mode in range(2):
        cols = list((normalized if mode else ordinary)(A,a,T))
        assert len(cols)==len(allterms)-4*a*(a+1)
        D = []
        for p,t,top in cols:
            raw = {tuple(map(int,k)):int(v) for k,v in p.to_dict().items()}
            assert max(map(weight,raw))==top
            if mode:
                raw = {k:F(v)*F(A)**(k[1]//2-t) for k,v in raw.items()}
                if top>=4*a+2:
                    assert [v for k,v in raw.items() if weight(k)==top]==[1]
            D.append(raw)
        def row(x):
            return [p.get(x,0) for p in D]
        def clear(row):
            scale = lcm(*(v.denominator for v in row))
            return [int(v*scale) for v in row]
        def lift(K):
            out = []
            for x in terms:
                line = row(x)
                out.append([sum(v*F(K[i,j] if isinstance(K,dict) else int(K[i,j])) for i,v in enumerate(line)) / F(A**(x[1]//2 if mode else 0))
                            for j in range(r)])
            return fmpz_mat([clear(y) for y in zip(*out)]).transpose()
        mat = [row(x) for x in bad]
        K,t = solve("归一" if mode else "理想",list(map(clear,mat)))
        assert r==t
        verify(A,a,d,terms,M,lift(K))
        if not mode:
            continue
        pivots = []
        for x,line in zip(bad,mat):
            if weight(x)<4*a+2:
                continue
            p, = [i for i,c in enumerate(cols) if c[2]==weight(x) and line[i]]
            assert line[p]==1
            for lower in mat:
                if lower is not line and lower[p]:
                    c = lower[p]
                    for i,v in enumerate(line):
                        if v:
                            lower[i] -= c*v
            pivots.append((p,line))
        free = [i for i in range(len(cols)) if i not in {p for p,_ in pivots}]
        B = [clear([line[i] for i in free]) for line in mat[len(pivots):]]
        K,t = solve("两层",B)
        assert r==t
        V = [[0]*r for _ in cols]
        for i,p in enumerate(free):
            V[p] = [int(K[i,j]) for j in range(r)]
        for p,line in pivots:
            V[p] = [-sum(line[i]*V[i][j] for i in free) for j in range(r)]
        verify(A,a,d,terms,M,lift({(i,j):x for i,v in enumerate(V) for j,x in enumerate(v)}))


def taylor():
    # 直接对整多项式求泰勒系数，与双向生成函数逐 Laurent 项比较。
    x = fmpz_poly([0,1])
    p,q = 0*x,1+0*x
    for n in range(1,41):
        for j in range(n):
            c = [0]*(2*n+1)
            for i in range(j,n):
                for l in range(i-j+1):
                    c[n+i-j-2*l] += (-1)**l*comb(i-j,l)*comb(i,j)*int(q[i])
            expected = [0]*(2*n+1)
            for l in range(n-j):
                expected[n+n-j-1-2*l] = (-1)**l*comb(n-1-l,j)*comb(l+j,j)
            assert expected==c and sum(map(abs,c))==comb(n+j,2*j+1)
        p,q = q,x*q+p
    print("泰勒逐项通过")


if __name__=="__main__":
    taylor()
    for A in (6,20):
        run(A,17,6,F(1))
    run(6,35,14,F(4,5))
