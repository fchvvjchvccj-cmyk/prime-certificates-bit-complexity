"""对同一 n 比较独立链、共享链、删三部及缩短外验四个排程。"""
from pathlib import Path
from race_duo_digit import *

def sq(e):return max(0,e.bit_length()-1)
def mu(e):return max(0,e.bit_count()-1)

def run(path):
    n=int(path.read_text())
    g=n.bit_length()
    M,e,R,D,m=detect(n)
    assert front(n)==(M,R,D,m)
    assert 2*((n-1)//M%M)*M**4>5*n
    d,a,b=first(n)
    assert verify(n,d,a,b,True) and raw(n,pack((d,a,b)))
    full=pack((d,a,b))
    assert rawD(n,full[:14]) and unconditional(n,d,a)
    proj=project(n,d,a)
    assert compact(n,*proj)
    assert pow(a*a+d,(n-1)//3,n)==1
    assert jac(-d,n)==jac(a*a+d,n)==-1
    assert (2*M*e*(M+1)+1)**3<n*n
    assert (2*M*e*(M+1)+1)*max(M*e+1,2*M+1)<n
    assert (M*e+1)**2<n and (2*M+1)**2<n
    assert n>=(1+2*M*(M+1))*((M+2)*(M+1)-1)
    assert all(not raw(n,q) for q in [full+'1',full[1:],'0'*21,full[:-7]+format(1,'07b')])
    assert not compact(n,d,0,1) and not compact(n,d,n,1)
    h=sq(R*M//2)
    # 平方 2 乘，变底环乘 3 乘，固定小系数另付线性工作。
    l=(n-1)//M
    short=sq((n-1)//3)+1
    split=2*(sq((n+1)//2)+sq(m))+1+short
    pre=2*sq(m)
    tail=2*sq(D)+3*mu(D)
    digit=pre+tail+1
    dual=digit+short
    out=2+sq(M//2)+tail
    gen=pre+sq((l-m)//2)+2
    # 以单独的 n 模算术工作比较，辅助算在每端一次。
    fail=(b-2)*short
    print("bits",g,"D",D.bit_length(),"ones",mu(D)+1,"mass",round(((n-1)*(n+1)//4*(D-1)//D)/(1<<(2*g)),5),
          "aux",h,"split",split,"dual",dual,"digit",digit,"gen/out",gen,out,
          "beta reject",fail,"grand",2*(split+h)+fail,2*(dual+h)+fail,2*(digit+h),gen+2*(out+h),
          "depth",sq(m)+sq(D),sq(D),"external traffic",128*g*g*(digit+h),
          "EF lower",3*(g-2)+2*(g-2)+2*(g-2))
    # 以下为验证完成后的独立合成性见证，不用于预选证书。
    t=next(i for i in range(1,2000000,2) if D%(M*i+1)==0)
    assert M*t+1<D
    Path('../checkpoints/cert-'+path.name).write_text(str((d,a,b,proj,full,D,t)))

for f in sorted(Path('../checkpoints').glob('duo-*')):run(f)
