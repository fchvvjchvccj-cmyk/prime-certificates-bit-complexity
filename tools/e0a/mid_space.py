"""饱和整数子空间的递归中点。仅二维投影做欧氏约化。"""
from collections import Counter
from math import gcd, comb
from flint import fmpz_mat as Z, fmpq_mat as Q

stats = Counter()


def observe(*values):
    for v in values:
        entries = v.entries() if isinstance(v,Z) else [v]
        stats["max"] = max(stats["max"],max((int(x).bit_length() for x in entries),default=0))


def join(U,V):
    return Z(U.nrows(),U.ncols()+V.ncols(),
             [x for a,b in zip(U.tolist(),V.tolist()) for x in a+b])


def row_basis(B, lift=False):
    # 消列只用带余除法。小试验显式追踪提升，渐近算法使用带变换的多项式标准形。
    m,n = B.nrows(),B.ncols()
    a = [[int(x) for x in row]+([int(i==j) for j in range(m)] if lift else [])
         for i,row in enumerate(B.tolist())]
    for j in range(n):
        for i in range(j+1,m):
            while a[i][j]:
                t = a[j][j]//a[i][j]
                a[j],a[i] = a[i],[x-t*y for x,y in zip(a[j],a[i])]
                stats["max"] = max(stats["max"],max(x.bit_length() for x in a[i]))
        assert a[j][j]
        if a[j][j]<0:
            a[j] = [-x for x in a[j]]
        for i in range(j):
            t = a[i][j]//a[j][j]
            a[i] = [x-t*y for x,y in zip(a[i],a[j])]
    R = Z([v[:n] for v in a[:n]])
    observe(R)
    if lift:
        C = Z([v[n:] for v in a[:n]])
        assert C*B==R
        return C
    return R


def modular_basis(X,t):
    # 原始列清分母后含 tI 行。每步只在仍有 tI 支撑的尾列取模。
    n = X.ncols()
    t = abs(int(t))
    assert t
    a = [[int(v)%t for v in row] for row in X.tolist()]
    out = []
    for i in range(n):
        p = [0]*n
        p[i] = t
        for j,row in enumerate(a):
            if row[i]:
                while row[i]:
                    q = p[i]//row[i]
                    p,row = row,[0]*i+[p[i]%row[i]]+[(u-q*v)%t for u,v in zip(p[i+1:],row[i+1:])]
                a[j] = row
        for row in out:
            q = row[i]//p[i]
            row[i] %= p[i]
            for l in range(i+1,n):
                row[l] = (row[l]-q*p[l])%t
        out.append(p)
    return Z(out)


def sat(X,t=None):
    if not X.ncols():
        return X
    # 行生成格的对偶给出全部允许的有理列系数。
    R = row_basis(X) if t is None else modular_basis(X,t)
    Y = (X*R.inv()).numer_denom()
    assert Y[1]==1
    assert Y[0]*R==X
    observe(X,Y[0])
    return Y[0]


def kernel(M):
    E,t,r = M.rref()
    observe(E,t)
    piv = [next(i for i,v in enumerate(row) if v) for row in E.tolist()[:r]]
    J = [i for i in range(M.ncols()) if i not in piv]
    X = Z(M.ncols(),len(J))
    for j,u in enumerate(J):
        X[u,j] = t
        for i,v in enumerate(piv):
            X[v,j] = -E[i,u]
    B = sat(X,t)
    assert (M*B).is_zero()
    return B,piv,J


def vol(B):
    v = int((B.transpose()*B).det()) if B.ncols() else 1
    assert v>0
    observe(v)
    return v


def quotient(U,V,n):
    # 去主元的版本可能改变标准向量次序。直接使用 U 加标准前缀的秩判别。
    if U.ncols():
        T,t,r = Z(U.transpose().nrows(),U.nrows(),[x for row in U.transpose().tolist() for x in row[::-1]]).rref()
        piv = [next(i for i,v in enumerate(row) if v) for row in T.tolist()]
        rows = V.tolist()[::-1]
        W = t*Z(rows)-T.transpose()*Z([rows[i] for i in piv])
    else:
        W = Z(V.tolist()[::-1])
    R,t,r = W.transpose().rref()
    assert r==n
    ix = [next(i for i,v in enumerate(row) if v) for row in R.tolist()[:r]]
    return Z([W.tolist()[j] for j in ix])


def gauss(U,V,D):
    stats["gauss"] += 1
    B = V*row_basis(D.transpose(),True).transpose()
    G = B.transpose()*B
    if U.ncols():
        T = U.transpose()*B
        G = (Q(G)-T.transpose()*(U.transpose()*U).inv()*T).numer_denom()[0]
    a,b,c = int(G[0,0]),int(G[0,1]),int(G[1,1])
    p,q,r,s = 1,0,0,1
    while True:
        observe(a,b,c,p,q,r,s)
        if a>c:
            a,c,p,r,q,s = c,a,r,p,s,q
        if 2*abs(b)<=a:
            break
        t = (2*b+a)//(2*a)
        b,c,r,s = b-t*a,c-2*t*b+t*t*a,r-t*p,s-t*q
    assert abs(p*s-q*r)==1
    W = join(U,B*Z([[p],[q]]))
    assert 3*vol(W)**2<=4*vol(U)*vol(V)
    return W


def mid(U,V,n,H,t,level,force):
    stats[level] += 1
    a,b = vol(U),vol(V)
    assert max(a,b)<=1<<(2*H)
    D = quotient(U,V,n)
    if n==2:
        return gauss(U,V,D)
    W = V*kernel(Z(D.tolist()[:n//2]))[0]
    assert vol(W)<=a*b
    goal = a*b << (n*n)
    for i in range(1,t+1):
        if vol(W)**2<=goal and not (force and i==1):
            break
        for _ in range(2):
            A = mid(U,W,n//2,8*H,i+6,level+1,False)
            C = mid(W,V,n//2,8*H,i+6,level+1,False)
            Z1 = mid(A,C,n//2,8*H,i+6,level+1,False)
            if vol(Z1)<vol(W):
                W = Z1
            stats["updates"] += 1
        # 使用上取整的精度界，末轮另验精确目标。
        assert vol(W)**2<=goal << (4*((2*H+(1<<i)-1)>>i))
    return W


def shorten(B,force=False):
    stats.clear()
    h = B.ncols()
    assert h and not h&(h-1)
    U = Z(B.nrows(),0)
    V = B
    while V.ncols()>1:
        n = V.ncols()
        H = max(1,(vol(V).bit_length()+1)//2)
        t = (2*H-1).bit_length()
        for i in range(n.bit_length()):
            stats[i] = 0
        W = mid(U,V,n,H,t,0,force)
        assert vol(W)**2<=vol(V)<<(n*n+4)
        for i in range(n.bit_length()):
            assert stats[i]<=6**i*(t*comb(t+7*i,i)//(t+7*i))
            stats["calls"] += stats[i]
        V = W
    assert vol(V)**h<=vol(B)<<(2*h*(h+1))
    assert gcd(*map(int,V.entries()))==1
    return V,tuple(stats[s] for s in ["calls","updates","gauss","max"])


if __name__=="__main__":
    # 全展开路径计数的旧界在第十三层已有反例。
    counts = [1]*99
    for l in range(1,14):
        counts = [sum(counts[7:i+7]) for i in range(len(counts)-6)]
        assert counts[20]==20*comb(20+7*l,l)//(20+7*l)
    assert counts[20]>comb(20+6*13,13)
    print("调用树反例",counts[20],comb(20+6*13,13))
    for h in (1,2,4,8,16,32):
        # 各相邻列都带大倍数，已知差向量短。重复行及零行单独核验。
        c = (1<<157)-1
        row = [c]+[c*((1<<79)+i) for i in range(h)]
        M = Z([row])
        B,_,_ = kernel(M)
        assert vol(B)*c*c==vol(M.transpose())
        assert vol(sat(12*B))==vol(B)
        assert vol(kernel(Z([row,row,[0]*len(row)]))[0])==vol(B)
        z,t = shorten(B,True)
        assert (M*z).is_zero()
        print("核秩、平方范数、调用/更新/二维/观测位",h,vol(z),t)
    assert vol(kernel(Z([[0,0,0]]))[0])==1
