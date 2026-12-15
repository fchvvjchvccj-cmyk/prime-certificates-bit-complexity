"""只数幂的全宽变元乘积和逐乘积恢复的必要环数，不把模拟当成机器接受。"""
from pathlib import Path

def sq(a):
    return a.bit_length()-1

def mul(x,y,n):
    a,b=x
    c,d=y
    return ((a*c+6*b*d)%n,(a*d+b*c)%n)

def step(x,n):
    a,b=x
    v=a*b
    return (((a+2*b)*(a+3*b)-5*v)%n,2*v%n)

def drive(t):
    n,C,D=24*t+7,4*t+1,3*t+1
    small=[(1,0)]
    for i in range(48):
        small.append(mul(small[-1],(3,1),n))
    x,a,b=small[48],625,125
    for bit in bin(t//2)[3:]:
        x,a,b=step(x,n),a*a%C,b*b%D
        if bit=='1':
            x,a,b=mul(x,small[48],n),a*625%C,b*125%D
    assert mul(x,small[7],n)==(3,n-1) and a==C-1 and b==D-1
    assert n*C*D>0
    return 4*sq(t//2)

def costs(tag,j):
    t=int(Path('checkpoints',tag).read_text())
    n,C,D,P=24*t+7,4*t+1,3*t+1,1<<j
    direct=2*sq(n)+sq(2*t)+sq(3*t//2)
    shared=drive(t)
    main=2*sq(n)
    small=sq(t//P)
    # 两次平方产生四次幂，一平方一乘产生三次幂。
    pair=2*small+4
    ext=2*(j-1)
    z=pow(5,t//P,C*D)
    for m,g in ((C,4),(D,3)):
        assert pow(z,g,m)==pow(5,g*t//P,m)
        assert pow(pow(z,g,m),P//2,m)==m-1
    scalar=sq((n-1)//2)+sq(2*t)
    print(tag,'直接、共享、标量',direct,shared,scalar,'主式',main,
          '投影、核验、生成含全部自检、外验',pair,ext,pair+ext+main,ext+main,
          '合模生成宽度、平方、另加窄乘',(C*D).bit_length(),small,4)

def profile(b):
    K=16384
    N=(b+1)//K+1
    tau=4*((9*K+3)*N+1)
    print('位长、列、单趟、最大趟、仅单链必要趟、截断前可完成乘积上界',
          b,N,tau,288*N,(b-7)*(N+1),288*N//(N+1))

if __name__=='__main__':
    for tag,j in [('main',171),('mix',171),('scalar',192)]:
        costs(tag,j)
    profile(771)
    profile(2**21)
