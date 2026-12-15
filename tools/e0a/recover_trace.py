"""独立复核短迹、素因子证书与单方向七维终检。只读取公开输入。"""
from math import gcd, isqrt
from fractions import Fraction as Q
from recover_pair import inputs, first, semi, strip
from hidden_grid import run
from hidden_test import D, W
from cubic_lattice import basis, one


def binary(t,m,n):
    assert m>0 and m%2
    if m==1:
        return t%n,0
    a,b,k = t%n,(t*t-2)%n,1
    for bit in bin(m)[3:-1]:
        c = (a*b-t)%n
        a,b = ((a*a-2)%n,c) if bit=='0' else (c,(b*b-2)%n)
        k += 2
    return (a*b-t)%n,k+1


def chain(t,m,n):
    # 维持 m=d*i+e*j 和相邻差，黄金分割仅用于选择加法链。
    if m<=3:
        return binary(t,m,n)
    w = (isqrt(5*m*m)-m)//2
    d,e = m-w,2*w-m
    a,b,c,k = (t*t-2)%n,t%n,t%n,1
    i,j = 2,1
    while d!=e:
        assert d*i+e*j==m and min(d,e)>0
        if d<e:
            d,e,a,b,i,j = e,d,b,a,j,i
        if d<=4*e:
            d,b,c,j = d-e,(a*b-c)%n,b,i+j
            k += 1
        elif d%2==0:
            d,a,c,i = d//2,(a*a-2)%n,(a*c-b)%n,2*i
            k += 2
        elif e%2:
            d,a,b,i,j = (d-e)//2,(a*a-2)%n,(a*b-c)%n,2*i,i+j
            k += 2
        else:
            e,b,c,j = e//2,(b*b-2)%n,(b*c-a)%n,2*j
            k += 2
    assert d*(i+j)==m
    v,extra = binary((a*b-c)%n,d,n)
    return v,k+1+extra


def scale(x,k,n):
    assert k>=1 and k&(k-1)==0
    for _ in range(k.bit_length()-1):
        x = (x*x-2)%n
    return x,k.bit_length()-1


def aux(r,H,z):
    assert 0<=z<r and strip(H)[1]==1 and H>=3
    k = 0
    for _ in range(strip(H)[0]-1):
        z = z*z*z%r
        k += 2
    return (z*z+z+1)%r==0,k+1


def power(a,e,r):
    y,k = a,0
    for bit in bin(e)[3:]:
        y = y*y%r
        k += 1
        if bit=='1':
            y = y*a%r
            k += 1
    assert y==pow(a,e,r)
    return y,k


def prove(r,h,old=False):
    for a in range(2,128):
        z,k = power(a,(4 if old else 1)*(r-1)//h,r)
        ok,j = aux(r,h,z)
        if ok:
            assert not aux(r,h,1)[0]
            print('aux',r.bit_length(),'seed',a,'projection',k,'self',j)
            return z,k,j
    raise ValueError


def grid(n,M):
    assert M**10>=n**3 and gcd(n,M)==1 and n.bit_length()>=290
    d = basis(n,M,1,3)
    b = n.bit_length()
    w = (b+31)//32
    steps = [0]*4
    roots = used = 0
    for l in range(0,b,w):
        U,V = 1<<(l+w),1<<(b-l)
        # x 至少 M+1，且 n 的补因子有确定余类。
        if U<=M+1 or V< (n%M if n%M!=1 else M+1):
            continue
        rr,_,stats = one(n,M,1,3,U,V,d)
        steps = [x+y for x,y in zip(steps,stats)]
        used += 1
        roots += len(rr)
        if any(1<x<n and (1<<l)<=x<U and n%x==0 and x%M==1 for x in rr):
            return False
    print('screen',b,M.bit_length(),'grids',used,'roots',roots,'stats',steps,flush=True)
    return True


def certify(n,C,F,r,H0,z,f,t,method):
    # 所有可控字段先作范围和整除检查，根的投影来源不受信任。
    if not (n>1 and F*C==n+1 and 1<r<=isqrt(C) and r%2 and r%3 and C%r==0
            and 0<=t<n and 0<=z<r and 3<=H0<r and strip(H0)[1]==1
            and H0**10>=r**3 and (r-1)%H0==0 and (f==1 or f>=4) and f>0
            and f&(f-1)==0 and F%f==0 and (f*r)**10>=n**3 and n%2):
        return False
    if not aux(r,H0,z)[0]:
        return False
    x,_ = scale(t,max(1,f//4),n)
    y,_ = method(x,r,n)
    if y!=(2 if f==1 else 0) or gcd(x-(2 if f==1 else 0),n)!=1:
        return False
    return grid(r,H0) and grid(n,f*r)


def issue(n,C,F,r,f,u,method):
    t = (-u*u-2)%n
    B,k = method(t,C//r,n)
    S,l = scale(B,F//f,n)
    A,j = scale(S,max(1,f//4),n)
    R,i = method(A,r,n)
    assert S==D(t,(n+1)//(f*r),n)
    assert R==D(t,(n+1)//(1 if f==1 else 4),n)
    return S,1+k+l,j+i,R==(2 if f==1 else 0) and gcd(A-(2 if f==1 else 0),n)==1


def costs(name,n,r,s,aux_rate,trace_rate,ac,tc,wire):
    g,b = n.bit_length(),r.bit_length()
    # 越界在长链前拒绝。先验辅助且单位均匀，成功后再读迹字，失败重新开始。
    qz = Q(s,1<<b)*aux_rate
    qt = Q(n,1<<g)*trace_rate
    q = qz*qt
    ga = Q(sum(ac),1)/aux_rate/qt
    gt = Q(sum(tc),1)/trace_rate
    units = ga+gt+ac[1]+tc[1]
    bits = (b+qz*g)/q
    weighted = (ga+ac[1])*b*b+(gt+tc[1])*g*g
    print(name,'raw',float(qz),float(qt),float(q),'trials',float(1/q),'trace',tc,
          'gen_one',sum(ac)+sum(tc),'verify',ac[1]+tc[1],'expected_gen',float(ga),float(gt),
          'total',float(units),'square_proxy',round(weighted),'coins',float(bits),'wire',wire,
          'gcd_expected_gen',float((Q(1,1)/q)*(Q(r-1,1<<b)+qz*Q(n,1<<g))),
          'gcd_ver',1,'common_multiplier',float(1/q))
    return weighted


def main():
    n,C,F,H = inputs()
    g,b = n.bit_length(),C.bit_length()
    # 先盲恢复，再独立认证。对照用旧格检查点，但不读取任何种子或分解文件。
    r,stats = semi(C,H)
    print('blind',stats)
    assert r==first(C,H,True)==first(C,H,False)
    h0,f = 3,4
    while h0**10<r**3:
        h0 *= 3
    while (f*r)**10<n**3:
        f *= 2
    print('params',r.bit_length(),strip(h0)[0],f)
    assert f<=F and h0<=H and r**10>=n**3
    z,k,j = prove(r,h0)
    a0,k0,j0 = prove(C,H,True)
    u = next(x for x in range(1,128) if issue(n,C,F,r,f,x,binary)[3])
    print('u',u)
    t = (-u*u-2)%n
    A,i = scale(t,F//4,n)
    assert W((A*A-2)%n,(C-1)//2,n)==0 and gcd(A,n)==1
    assert not run(n,C,F,H,1,'hidden-25') and not run(n,C,F,H,2,'hidden-25')
    # 仅为对照成本计算另一因子的素性，用额外独立的模数证书。
    other = C//r
    h2 = 3
    while h2**10<other**3:
        h2 *= 3
    assert (other-1)%h2==0 and other!=r and other%3
    prove(other,h2)
    assert grid(other,h2)
    for algo in (binary,chain):
        y,jc = algo(A,C,n)
        assert y==0
        print('mode',algo.__name__)
        qa = Q((r-1)*(other-1),1)
        # 两项均匀投影的比例由像阶复算。
        assert all((p-1)//gcd(p-1,4*(C-1)//H)==H for p in (r,other))
        baseline = costs(
            'A',n,C,qa,Q(4,9),Q(F*(C-1),2*n),(k0,j0),(1,jc+i),g+b)
        for tag,ff in [('B/C',f),('D',1)]:
            x,proj,v,ok = issue(n,C,F,r,ff,u,algo)
            assert ok and certify(n,C,F,r,h0,z,ff,x,algo)
            assert not certify(n,C,F,r,h0,1,ff,x,algo)
            assert not certify(n,C,F,r,h0,z,ff,2 if ff==1 else 0,algo)
            assert not certify(n,C,F,r*r,h0,z,ff,x,algo)
            assert not certify(n,C,F,r,h0,z,ff,n,algo)
            # 固定格式。F0 和 H0 均由验证器从字段重算。
            new = costs(tag,n,r,r-1,Q(2,3),Q((n+1)*(r-1),2*n*r),(k,j),(proj,v),
                        (b+1)//2+r.bit_length()+g)
            assert new<baseline


if __name__=='__main__':
    main()
