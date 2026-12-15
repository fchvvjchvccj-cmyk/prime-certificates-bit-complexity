"""多坐标缩放扫描，逐轮核对范围，和前轮标准模证书独立对照。"""
from pathlib import Path
from plus_check import data,small_div,wire
from ray_check import points
from ray_four import price


def budget(m,k,t,e):
    p,L = 4*k,m//(2*k)
    return 4*((16*p+16)*L+1)*(64+6*p+t*(L+10))+2*(8*m+7)+3+e


def run(m,k):
    H,N = data(m)
    p,L = 4*k,m//(2*k)
    c = 3<<(2*m-4*k*L)
    B = 1<<(4*L)
    assert B>=256 and H==c*B**k
    c2,c4,c6 = c**2,c**4,c**6
    J = 2*p*p*c**14
    W = 8*J
    cap = [B]*(p-1)+[c4*B]
    counter = [0,0,0]
    def scan(value):
        counter[0] += 1
        y = value
        x = []
        for d in cap:
            y,t = divmod(y,d)
            x.append(t)
        assert y==0
        prev = [0]*p
        # 对同一源预排线性公式，机器里由当前有限字选择固定常数。
        for j in range(L,-1,-1):
            u = [(t>>(4*j)) if j==L else ((t>>(4*j))&15) for t in x]
            assert max(u)<c4
            P = [0]*(2*p-1)
            for a,v in enumerate(u):
                if v:
                    for i,t in enumerate(x):
                        P[i+a] += v*t
            z = [16*r+c6*t for r,t in zip(prev,P)]
            for i in range(p,6*k):
                z[i-2*k] += c4*P[i]
                z[i-p] -= c2*P[i]
            for i in range(6*k,2*p-1):
                z[i-6*k] -= P[i]
            rem = [0]*p
            for i in range(p):
                q,v0 = divmod(z[i],cap[i])
                rem[i] += v0
                if i==p-1:
                    assert abs(q)*c2<=2*J
                    rem[0] -= q
                    rem[2*k] += q*c2
                else:
                    assert abs(q)<=2*J
                    rem[i+1] += q
                counter[1] = max(counter[1],abs(q).bit_length())
            assert all(-W<=t<d+W for d,t in zip(cap,rem))
            prev = rem
        y = 0
        for t in reversed(prev):
            y = y*B+t
        q,out = divmod(y,N)
        counter[2] = max(counter[2],abs(q).bit_length())
        assert abs(q)<=4*W and out==value*value*c6%N
        return out
    for z in (0,N-1,N//2,B-1,5**81%N):
        scan(z)
    cert = Path(f"../ray/checkpoints/field-{m}-1").read_text()
    z = small_div(5**81%N,c6,N)
    for _ in range(4*m):
        z = scan(z)
    z = small_div(z,5**9,N)
    assert c6*z%N==pow(5,9*(H*H-1),N)
    for _ in range(2*m):
        z = scan(z)
    assert wire(c6*z%N,N)==cert
    y = small_div(int(cert[::-1],2),c6,N)
    assert y==z
    for _ in range(2*m-3):
        z = scan(z)
    assert c6*z%N in points(m)[1]
    for _ in range(2*m-3):
        y = scan(y)
    assert y==z
    print("缩放",m,k,L,c,counter,[budget(m,k,t,e) for t,e in ((6*m,0),(8*m-3,0),(2*m-3,1))])


if __name__=="__main__":
    for m in (26,417):
        print("原四坐标",m,[price(m,t,e) for t,e in ((6*m,0),(8*m-3,0),(2*m-3,1))])
        for k in (2,4):
            run(m,k)
