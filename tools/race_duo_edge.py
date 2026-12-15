"""构造逼近五分之一且首位不排除的样例，独立验证阶段只读 n。"""
from race_duo_digit import *
from pathlib import Path
from flint import fmpz
from sys import argv

def find(a):
    M=1<<a
    g=5*a-3
    R=1
    for j in range(5,2*isqrt(g)+4,2):
        if j%3:R=lcm(R,j)
    rr=[]
    for h in range(1,2000000,2):
        if R%h or (1+M*h)%12!=5:continue
        if fmpz(M*h+1).is_probable_prime():rr.append(M*h+1)
        if len(rr)==2:break
    if len(rr)<2:raise ValueError(a)
    D=rr[0]*rr[1]
    # 取居中的非极小首位，令 n 与 3 互素且无三部。
    step=M*M//2
    A=M//16+1
    v=(1+A*M//2)*pow(D,-1,step)%step
    v+=(-v*pow(step,-1,3)%3)*step
    low=(1<<(g-1))//(2*D)+1
    v+=((low-v+3*step-1)//(3*step))*(3*step)
    for i in range(100000):
        n=2*D*(v+3*step*i)-1
        if n.bit_length()!=g:raise ValueError(a)
        if not fmpz(n).is_probable_prime():continue
        if front(n)[2]!=D:continue
        path=Path('../checkpoints/edge-'+str(a))
        tmp=path.with_suffix('.partial')
        tmp.write_text(str(n))
        tmp.replace(path)
        print(a,g,[(r-1)//M for r in rr],i)
        return
    raise ValueError(a)

def check(path):
    n=int(path.read_text())
    M,R,D,m=front(n)
    assert 5*n<M**5 and 2*((n-1)//M%M)*M**4<=5*n and n%3==2
    d=next(i for i in range(1,128) if jac(-i,n)==-1)
    a=next(i for i in range(1,128) if i*i!=3*d and jac(i*i+d,n)==-1)
    assert not direct(n,3,3)
    assert direct(n,d,a)
    p=project(n,d,a)
    assert compact(n,*p)
    assert (2*M*(M+1)+1)**3<n*n and (2*M*(M+1)+1)*((M+2)*(M+1)-1)<n
    g=n.bit_length()
    B=lambda k:k.bit_length()-1
    h=B(R*M//2)
    u=2*B(m)+2*B(D)+3*(D.bit_count()-1)+1
    v=2+B(M//2)+2*B(D)+3*(D.bit_count()-1)
    w=2*B(m)+B(((n-1)//M-m)//2)+2
    factor=next(i*M+1 for i in range(1,2000000,2) if D%(i*M+1)==0)
    assert 1<factor<D
    print("checked",g,B(M),D.bit_length(),d,a,h,u,w,v,2*(u+h),w+2*(v+h))
    Path('../checkpoints/cert-'+path.name).write_text(str((p,a,factor)))
if __name__=="__main__":
    for a in argv[1:]:find(int(a))
    for path in sorted(Path('../checkpoints').glob('edge-*')):check(path)
