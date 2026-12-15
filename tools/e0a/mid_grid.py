"""逐窗核验饱和体积、换元过滤、二维投影与恢复原单项式。"""
from fractions import Fraction as F
from math import comb, lcm, gcd, isqrt
from itertools import combinations
from functools import lru_cache
import ray_grid as rg
from mid_space import Z,vol,kernel,shorten


def clear(row):
    d = lcm(*(v.denominator for v in row))
    return [int(v*d) for v in row]


def chart(A,a,T,bad,mat):
    # phi² 为 x^8 N/(A c²)。截断按最大坏行深度。
    h = max(T-l-2*i for l,i in bad)
    c = [1,1,1]
    rev = [A,0,2-2*A,0,-A-4,0,-2*A-4,0,A-7]
    poly = rg.parts(A,rg.w)[3].to_dict()
    assert all(rev[i]==poly.get((8-i,0),0) for i in range(9))
    def mul(p,q):
        return [sum(p[j]*q[i-j] for j in range(i+1)) for i in range(h+1)]
    def power(p,t):
        # 首项为一的级数由对数导数递推。
        y = [F(1)]
        for j in range(1,h+1):
            y.append(sum(((t+1)*i-j)*p[i]*y[j-i] for i in range(1,min(j+1,len(p))))/j)
        return y
    @lru_cache(None)
    def factor(i,t):
        # 去掉公共单位，随后下降到有理数。
        return mul(power([F(v,A) for v in rev],F(t-a,2)),power(c,-i))
    index = {v:j for j,v in enumerate(bad)}
    out = []
    for j,(l,t) in enumerate(bad):
        row = mat[j].copy()
        for i in range(t,t+h//4+1):
            for diff in range(max(1,4*(i-t)),h+1):
                key = l+diff-2*(i-t),i
                if key[0]+2*i>T:
                    break
                if key[0]<0:
                    continue
                assert key in index and index[key]<j
                r = index[key]
                k = (-1)**(i-t)*comb(i,t)*F(A)**(t//2-i//2)*factor(i,t)[diff-4*(i-t)]
                if k:
                    for pos,v in enumerate(mat[r]):
                        if v:
                            row[pos] += k*v
        out.append(clear(row))
    return Z(out)


def largest(B):
    V = [[int(x) for x in v] for v in B.tolist()]
    h = B.ncols()
    if h==2:
        return max(abs(a*d-b*c) for (a,b),(c,d) in combinations(V,2))
    assert h==3
    return max(abs(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))
               for (a,b,c),(d,e,f),(g,h,i) in combinations(V,3))


def report(name,M):
    B,piv,free = kernel(M)
    n,h = M.ncols(),B.ncols()
    assert M.nrows()==len(piv)
    P = Z([[int(row[i]) for i in piv] for row in M.tolist()])
    index = abs(int(Z([B.tolist()[i] for i in free]).det()))
    g0,rest = divmod(abs(int(P.det())),index)
    assert not rest and g0>0
    D = vol(B)
    gram = D*g0*g0
    if n<200:
        assert gram==int((M*M.transpose()).det())
    peak = largest(B)
    assert peak**2<=D<=comb(n,h)*peak**2
    print(name,M.nrows(),n,h,rg.bits(M.entries()),(g0*peak).bit_length(),
          g0.bit_length(),isqrt(gram).bit_length(),isqrt(D).bit_length(),index.bit_length(),flush=True)
    return B,piv,free


def run(A,d,a,alpha):
    print("窗口",A,d,a,alpha)
    bound = a*(4-alpha)-1
    T = int(bound+alpha*d)
    terms,bad = [],[]
    for v in range(T,-1,-1):
        for i in range(v//2+1):
            l = v-2*i
            (terms if i<=d and l+(2-alpha)*i<=bound else bad).append((l,i))
    old,_ = rg.old(A,a,d,terms)
    report("余数",old)
    cols = list(rg.normalized(A,a,T))
    rows = {}
    for j,(p,t,top) in enumerate(cols):
        for (l,i),x in p.to_dict().items():
            l,i = int(l),int(i)
            if (l,i) not in rows:
                rows[l,i] = [F(0)]*len(cols)
            rows[l,i][j] = F(int(x))*F(A)**(i//2-t)
    mat = [rows.get(v,[F(0)]*len(cols)) for v in bad]
    M = Z([clear(row) for row in mat])
    B,piv,free = report("归一",M)
    N = chart(A,a,T,bad,mat)
    C,_,_ = report("换元",N)
    assert (N*B).is_zero() and (M*C).is_zero() and vol(C)==vol(B)
    sub = piv+free[:2]
    restricted = Z([[row[j] for j in sub] for row in M.tolist()])
    S,_,_ = report("限核",restricted)
    z,stats = shorten(S)
    long = [0]*M.ncols()
    for j,val in zip(sub,z.entries()):
        long[j] = int(val)
    assert (M*Z([[u] for u in long])).is_zero()
    coeffs = clear([sum(x*y for x,y in zip(rows.get((l,i),[]),long))/F(A**(i//2)) for l,i in terms])
    g = gcd(*coeffs)
    coeffs = [x//g for x in coeffs]
    assert (old*Z([[x] for x in coeffs])).is_zero()
    W = [coeffs]
    for b in kernel(old)[0].transpose().tolist():
        if Z(W+[b]).rank()>len(W):
            W.append(b)
    print("短解/本原/调用",rg.bits(long),rg.bits(coeffs),stats)
    rg.verify(A,a,d,terms,old,Z(W).transpose())
    # 逐行消去坏主元，检查低层全部保留。
    pivot = []
    for (l,i),line in zip(bad,mat):
        if l+2*i<4*a+2:
            continue
        q, = [j for j,(_,_,top) in enumerate(cols) if top==l+2*i and line[j]]
        assert line[q]==1
        for lower in mat:
            if lower is not line and lower[q]:
                c = lower[q]
                for j,v in enumerate(line):
                    if v:
                        lower[j] -= c*v
        pivot.append(q)
    remain = [i for i in range(len(cols)) if i not in set(pivot)]
    K = Z([clear([v[j] for j in remain]) for v in mat[len(pivot):]])
    report("回代",K)
    assert (K*Z([[long[j]] for j in remain])).is_zero()


if __name__=="__main__":
    for A in (6,20):
        run(A,17,6,F(1))
    run(6,35,14,F(4,5))
