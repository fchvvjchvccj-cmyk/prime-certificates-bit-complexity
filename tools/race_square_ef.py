"""只在盲验之后运行的小规模对照，完整标签的分解费用单独计时。"""
from race_square_bench import *

def ef(n):
    t0=process_time_ns()
    fs=fmpz(n-1).factor()
    assert prod(int(x)**e for x,e in fs)==n-1 and all(x.is_prime() for x,e in fs)
    ms=(process_time_ns()-t0)//1000
    qs=sorted(int(x) for x,e in fs if x!=2)
    rng=Random(33030)
    fail=0
    for trial in range(1,128):
        a,b=(rng.getrandbits(n.bit_length())%n for _ in range(2))
        cost0=2*cost((n-1)//2,1)
        w=[pow(t,(n-1)//2,n) for t in (a,b)]
        if not all(y in (1,n-1) for y in w) or w==[1,1]:
            fail+=cost0; continue
        acc=(w[0] if w[0]!=1 else w[1])-1
        for q in qs:
            e=(n-1)//q
            x=pow(a,e,n)
            cost0+=cost(e,1)
            if x==1:
                x=pow(b,e,n)
                cost0+=cost(e,1)
            if x==1:break
            acc=acc*(x-1)%n
        else:
            assert acc
            print(n.bit_length(),len(qs)+1,'factor-us',ms,'trials',trial,'EF33',cost0,'failed',fail,'both',2*cost0+fail,'EF32',2*(cost0+len(qs))+fail,'max',2*(cost((n-1)//2,1)+sum(cost((n-1)//q,1) for q in qs)))
            return
        fail+=cost0
    raise ValueError('失败')

if __name__=='__main__':
    for i,n,*_ in cases():
        if i in (0,1,2,4):ef(n)
