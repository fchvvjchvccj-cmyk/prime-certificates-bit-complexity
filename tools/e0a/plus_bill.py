"""固定帧保守排程。统计往返上界，另核对小常数直投和每个中间截点。"""
from pathlib import Path
from plus_check import data,wire,accept,small_div


def bill(m):
    h,n = data(m)
    g = n.bit_length()
    Q = 16**m
    assert n==81*Q*Q-9*Q+1==80*Q*Q+(Q-9)*Q+1
    x = small_div(pow(5**27,Q,n),125,n)
    y = small_div(pow(5**81,Q,n),5**9,n)
    assert pow(x,1<<(2*m),n)==int((Path('checkpoints')/('m%d'%m)).read_text()[::-1],2)
    assert accept(n,wire(y,n),'half')
    for j in range(4*m-1):
        assert pow(x,1<<(4*m-2-j),n)==pow(5,(n-1)//12,n)
        x = x*x%n
    F = 48*m+1
    def cost(p,d,io,flag):
        return 4*F*(16+(p+d)*(m+6))+g+io+3+flag
    for mode,p,d,io in [('quarter',6*m,2*m-2,g),('half',4*m,4*m-1,g),
                        ('half4',4*m,4*m-2,g),('direct',0,8*m-1,1)]:
        print(m,mode,p,d,p+d,io,cost(p,0,io,0) if p else '-',
              cost(p,d,io,0),cost(0,d,io,1))


if __name__=='__main__':
    bill(26)
    bill(417)
