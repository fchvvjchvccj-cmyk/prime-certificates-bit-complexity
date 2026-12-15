"""按整帧和独立算术口径分别复算。这里不把解释器的耗时计作冻结步数。"""
from math import gcd
from twin_machine import Tape
from duox_demo import trace, two
from twin_check import jac

def binary(n):
    assert n>0
    return n.bit_length()-1+n.bit_count()-1

def lucas(k):
    # 已有 T，首位 1 初始化相邻对 (T,T²−2)，其余每位两乘。
    assert k>0
    return 2*k.bit_length()-1

def stage(n,X,k):
    t=Tape(n,X,k)
    assert t.accept()
    T,N,B=t.scans,t.N,t.B
    R=B**N
    # 下面从首列按环序解码
    cells=t.cells+[t.dummy]
    i=next(j for j,c in enumerate(cells) if c.first)
    z=sum(cells[(i+h)%(N+1)].val[2]*B**h for h in range(N))
    assert z% n==X*X*pow(R,-1,n)%n
    # 与列变换独立的逐字 Montgomery。每次逻辑更新使首列向前移动一格。
    rot=cnt=0
    def sweep():
        nonlocal i,rot
        rot+=1+(i!=0)
        i=(i+1)%(N+1)
    inv=pow(n,-1,B)
    def multiply(a,b):
        nonlocal cnt
        sweep()
        u=0
        for _ in range(N):
            sweep()
            e=u+(a%B)*b
            u=(e+(-e*inv%B)*n)//B
            a//=B
        assert a==0 and 0<=u<=2*n+4
        cnt+=1
        return u
    base=val=z+4
    u=n
    found=False
    for _ in range(k*N):
        sweep()
        bit,u=divmod(u*2,R)
        if not u:
            assert bit and found
            val=multiply(val,1)
            sweep()
            break
        if found:
            val=multiply(val,val)
            if bit:
                val=multiply(val,base)
        found=found or bit
    assert (val+1 in (n,2*n))==(pow((z+4)*pow(R,-1,n),n//2,n)==n-1)
    assert cnt==binary(n//2)+1
    return T,rot,cnt

def main():
    n=int(next(u.split()[1] for u in open('logs/demo') if u.startswith('n,M,')))
    bits=n.bit_length()
    F,H=3**27,5**20
    f,h=two(n-1)*F,two(n+1)*H
    print('模数位长',bits,(f*h).bit_length(),f.bit_length(),h.bit_length())
    # 原种子先变为实际入口种子。低位先读，每次抽取整个 b 位。
    for k in [8,16,32,16384]:
        N=(bits+1)//k+1
        X=71*pow(2,k*N//2,n)%n
        T,extra,cnt=stage(n,X,k)
        print('字宽、列数、入口趟、后继趟、乘积数',k,N,T,extra,cnt)
        if k==16384:
            print('实际种子',X)
            assert T+extra>288*N
    # 指定字面排程不短路，结果式用来做数学回归，未编入程序。
    a,c=(n-1)//3,(n+1)//5
    pick=2*(binary(a)+lucas(c))
    exps=[(n-1)//two(n-1), (n-1)//F, (n+1)//two(n+1), (n+1)//H]
    u,r,v,s=exps
    project=binary((u-1)//2)+binary(r//2)+1+3*(binary(v)+binary(s)+1)
    # 上式按每次二次乘法三次系数积计，乘判别式另付一乘。
    project+=binary(v)+binary(s)+1
    selftest=sum(binary(f//q)+lucas(h//t) for q,t in [(1,1),(2,2),(3,5)])
    tops=2*(binary((n-1)//2)+lucas((n+1)//2))
    print('四个降阶、双标量投影主体、自检幂、原始双侧半幂',pick,project,selftest,tops)
    print('标量选择四指数位长',list(map(int.bit_length,exps)))
    # 四基联合二进制。只预计算确实被用到的位型。
    vec=[(u+v)//2,(u-v)//2,(r+s)//2,(r-s)//2]
    k=max(abs(e).bit_length() for e in vec)
    masks=[sum(((abs(e)>>i)&1)<<j for j,e in enumerate(vec)) for i in range(k)]
    pre=sum(max(0,h.bit_count()-1) for h in set(masks))
    ext=pre+k-1+sum(bool(h) for h in masks)-1
    print('混合链 层、预计算、扩域总乘、含乘判别式基环乘、负指数数',k,pre,ext,4*ext,sum(e<0 for e in vec))
    print('两次直接 Frobenius 扩域总乘',2*binary(n))
    # 以首项 (2,c,1) 开始，上下相邻幂和第三坐标 A^i 同步。
    def trace_pair(j):
        return 4*j.bit_length()+2*j.bit_count()
    # 每位先算 t*u 和 c*a，再算对应平方与 a²，位一多两乘。
    print('打包校验主乘',binary(f//2)+binary(f//6)+trace_pair(h//2)+trace_pair(h//10)+1)
    up=u+(n-1 if u<v else 0)
    rp=r+(n-1 if r<s else 0)
    es=[(up+v)//2,(up-v)//2,(rp+s)//2,(rp-s)//2]
    K2=max(j.bit_length() for j in es)
    rows=[sum(((j>>i)&1)<<l for l,j in enumerate(es)) for i in range(K2)]
    count=sum(max(0,j.bit_count()-1) for j in set(rows))+K2-2+sum(bool(j) for j in rows)
    print('全非负混合链',K2,count,4*count)
    # 在上一轮实际同一合数放行路径上，最低档截止耗尽前只能处于开头移位段。
    b=2097155
    K=16384
    N=(b+1)//K+1
    tau=4*((9*K+3)*N+1)
    S=b+1+(9*K+3)*N
    assert K*N-b>18*N
    for j in (1,16):
        t=18*j*N
        print('截止',j,'入口后余额',t-906,'生成',S+2*b+25+t*tau,'外验',S+b+14+t*(tau-1))

if __name__=='__main__':
    main()
