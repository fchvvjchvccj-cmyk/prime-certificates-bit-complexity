"""输入仅为 n 和待处理曲线。用精确整数投影，在缩小的测试矩形核对饱和体积与原像。"""
from joint_probe import ctx,x,y,read,roots,fmpz_mat,Path,json,monotonic,getrusage,RUSAGE_SELF
from orbit_cases import pull
from math import gcd

def row(f,d,h):
    assert f.degrees()[0]<=d and f.degrees()[1]<=h
    return [int(f[i,j]) for i in range(d+1) for j in range(h+1)]

def matrix(n,P,C,d,h,a,b):
    rows=[]
    det=1
    E=1+P*x
    L=1+P*E*y
    for i in range(d+1):
        for j in range(h+1):
            t=min(i,j)
            det*=C**max(0,a-i)*n**max(0,b-t)
            rows.append(row(n**b*C**max(a-i,0)*E**i*y**j,d,h))
            rows.append(row(C**a*n**max(b-t,0)*x**(i-t)*y**(j-t)*L**t,d,h))
            rows.append(row(C**a*n**b*x**i*y**j,d,h))
    size=(d+1)*(h+1)
    M=fmpz_mat(fmpz_mat(rows).hnf().tolist()[:size])
    assert abs(M.det())==det
    return M

def trial(n,U,a,b,X,Y):
    P,C,_=read(n)
    m,l=map(int,U.degrees())
    d,h=m+1,l
    M=matrix(n,P,C,d,h,a,b)
    B=fmpz_mat([row(U*x**i,d,h) for i in range(2)])
    size=M.nrows()
    def scale(T):
        return fmpz_mat([[v*X**(j//(h+1))*Y**(j%(h+1)) for j,v in enumerate(r)]for r in T.tolist()])
    W=scale(B)
    G=W*W.transpose()
    den=int(G.det())
    adj=fmpz_mat([[G[1,1],-G[0,1]],[-G[1,0],G[0,0]]])
    A=scale(M)
    F=A*den-A*W.transpose()*adj*W
    H,T=F.hnf(transform=True)
    assert T*F==H and abs(T.det())==1
    r=size-2
    assert not any(any(v) for v in H.tolist()[r:])
    K=T*A
    V=fmpz_mat(K.tolist()[r:])
    H=fmpz_mat(H.tolist()[:r])
    assert H.rank()==r and H*W.transpose()==fmpz_mat(r,2)
    assert (H*H.transpose()).det()*(V*V.transpose()).det()==A.det()**2*den**(2*r)
    O=fmpz_mat((T*M).tolist()[:r])
    # 先约去矩阵整体内容，所有求值仍按原公分母复核。
    g=gcd(*(int(v) for v in H.entries()))
    H=fmpz_mat([[i//g for i in v] for v in H.tolist()])
    red,R=H.lll(transform=True,delta=0.76,eta=0.501)
    assert R*H==red
    good=0
    for z,orig in zip(red.tolist(),(R*O).tolist()):
        A0=ctx.from_dict({(i//(h+1),i%(h+1)):v for i,v in enumerate(orig) if v})
        if not sum(map(abs,z))*g<den*(P+1)**a*(1+P*(P+1))**b:
            continue
        good+=1
        elim=A0.resultant(U,'y')
        assert elim
        for k in roots(elim):
            if 1<=k<=X and C%(1+P*k)==0:
                for i in roots(U.compose(ctx.constant(k),x)):
                    f=1+P*(1+P*k)*i
                    if 1<=i<=Y and 1<f<n and n%f==0 and (n//f-1)%(P*(1+P*k))==0:
                        return (size,r,good,k,i)
    return (size,r,good,None,None)

if __name__=='__main__':
    start=monotonic()
    for n,pol in json.loads(Path('checkpoints/cases.json').read_text()):
        P,C,t=read(n)
        Q=ctx.from_dict({tuple(k):v for k,v in pol})
        candidates=pull(Q,P,t)[0].factor()[1]
        print('投影',Q.degrees(),[trial(n,U,1,1,2,2)for U,_ in candidates],flush=True)
    print('墙钟与峰值',round(monotonic()-start,5),getrusage(RUSAGE_SELF).ru_maxrss)
