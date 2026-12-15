"""固定列往返的乘法退路。这里只计算所述排程，未生成整台机器的代码表。"""
from pathlib import Path
from random import Random
from race_ratio import shape

def column(m,x,y,t,g):
    # 低位正扫同时保留原和及减模数的差，借位可延伸至最高位。
    a=x&1
    out=[]
    for z,w in [(t,a*y),(y,y)]:
        c=d=0
        raw=sub=0
        for i in range(g):
            s=(z>>i&1)+(w>>i&1)+c
            c=s>>1
            raw|=(s&1)<<i
            e=(s&1)-(m>>i&1)-d
            d=int(e<0)
            sub|=(e&1)<<i
        assert c<=d
        out.append(sub if c==d else raw)
    # 反扫时将乘数字段向低位移动一格。
    r=0
    prev=0
    for i in reversed(range(g)):
        r|=prev<<i
        prev=x>>i&1
    assert r==x//2 and out==[(t+a*y)%m,2*y%m]
    return r,out[1],out[0]

def trials():
    rand=Random(20261213)
    count=0
    for g in [3,4,5,8,17,32,64,128,256,512,1024]:
        for j in range(30 if g<128 else 2):
            m=rand.randrange(2,1<<g)
            x,y=rand.randrange(m),rand.randrange(m)
            n=x*y%m
            t=0
            for i in range(m.bit_length()):
                x,y,t=column(m,x,y,t,g)
                count+=1
            assert x==0 and t==n
    print("checked",count)

def power(e,width,base):
    # 首位初始化、取每个次位、平方和条件乘、末次比较。
    return 2+(e.bit_length()-1)*(width+3)+(e.bit_count()-1)*(base+2)

def old():
    n=11417981541647679048466288523226636277065449473
    P=1<<24
    C=(n-1)//(3*P)
    def times(a,b):
        c,d=a
        e,f=b
        return ((c*e+d*f)%n,(c*f+d*e+3*d*f)%n)
    def exp(a,k):
        z=a
        for bit in bin(k)[3:]:
            z=times(z,z)
            if bit=="1":z=times(z,a)
        return z
    V=exp((-11,3),3*P//2)
    W=exp(V,C)
    c,d=V
    N=(c*c+3*c*d-d*d)%n
    assert W==exp((-11,3),(n-1)//2) and W in [(0,1),(0,n-1)]
    assert N!=n-1 and pow(N,C,n)==n-1 and N*N%n==pow(13,3*P,n)
    def s(e):return e.bit_length()-1
    def m(e):return e.bit_count()-1
    k=3*P//2
    print("quadratic",(s(k*C),m(k*C)),(s(k),m(k)),(s(C),m(C)),
          "small fixed",3*s(k*C)+s(3*P),3*(s(k)+s(C)+m(C))+2,
          "all",3*(s(k*C)+m(k*C))+s(3*P)+m(3*P),3*(s(k)+m(k)+s(C)+m(C))+2)

def main():
    trials()
    old()
    for path in sorted(Path("../checkpoints").glob("n-*-*")):
        n=int(path.read_text())
        g=n.bit_length()
        p,q,H=shape(n)
        b=q.bit_length()
        K=(q-1)//H
        u=power(K,b,3)
        t=power(H//2,b,b)
        v=power(q,g,g)
        f=power(2*p,g,2)
        d=power(2*p,g,g)
        clock=128*g+2
        def io(extra):return (3*32+1)*g+2+2*clock+g+b+extra+1
        print(path.name,(u,t,f,d,v),"projection+self2",(u+t+f+v)*clock+io(0),
              "random",(u+t+d+v)*clock+io(g),
              "verification",(t+v)*clock+io(1))

if __name__=="__main__":main()
