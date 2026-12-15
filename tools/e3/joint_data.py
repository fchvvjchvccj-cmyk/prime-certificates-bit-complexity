"""只将公开输入交给恢复进程。构造参数留作结果比对。"""
from pathlib import Path
def data():
    for j in (200,400):
        P=1<<j
        for w in (31,35,40,45,49):
            k=(1<<(w*j//100))+2*w
            for off in (2,4):
                l=(P//(k*k))>>off
                l+=1-l%2
                r=(3<<(3*j//2))//(8*k*k*l)
                s=1+P*l-r
                e=1+P*k
                n=(1+P*e*r)*(1+P*e*s)
                assert (2*n)**2<=P**13 and r*r>=P and 0<r<=s and k*k*l<=P
                assert ((n-1)&(1-n))==P
                yield n,j,k,l,r,s
    for j in (200,400,600):
        P=1<<j
        for w in (31,35,40,45,49):
            # 高位和尾数都有变化。首位所需进位随 j 无界。
            k=(7<<(w*j//100))//6+3*w
            k+=k%2
            l=(P//(k*k))>>(j//100)
            l+=1-l%2
            r=(3<<(3*j//2))//(8*k*k*l)
            s=1+P*l-r
            e=1+P*k
            n=(1+P*e*r)*(1+P*e*s)
            assert (2*n)**2<=P**13 and r*r>=P and 0<r<=s and k*k*l<=P
            yield n,j,k,l,r,s
if __name__=='__main__':
    for i,(n,*_) in enumerate(data()):
        p=Path('checkpoints',str(i)+'.n')
        if p.exists():
            assert int(p.read_text())==n
        else:
            p.write_text(str(n))
