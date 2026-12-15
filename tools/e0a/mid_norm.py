"""分歧处次数和局部范数的精确小例。以 ξ 的幂基作乘法矩阵。"""
from flint import fmpq_poly as P, fmpq_mat as Q
from plus_check import data


def order(x,p):
    assert x
    t = 0
    while not x%p:
        t += 1
        x //= p
    return t


def check(m,d):
    x = P([0,1])
    h,n = data(m)
    tau = 2**m*x**d
    f = 81*tau**8-9*tau**4+1
    assert f.degree()==8*d and int(f(1))==n
    # 倒数多项式的三进斜率给根的赋值 −1/(2d)，二进为 −m/d。
    assert [order(int(f[i*d]),3) for i in (0,4,8)]==[0,2,4]
    assert [order(int(f[i*d]),2) for i in (0,4,8)]==[0,4*m,8*m]
    H = 3*tau**2
    T = tau*(H**3-2*H)%f
    assert not (T**2-H)%f and not (T**12+1)%f
    U = pow(5,(n-1)//16,n)
    assert pow(U,24,n)==n-1
    j, = [i for i in range(1,24,2) if pow(int(T(1)),i,n)==U*U%n]
    terms = [(i,(2*i*d+m)//(2*m)) for i in range(U.bit_length()) if U>>i&1]
    A = sum(2**i*x**l for i,l in terms)%f
    assert int(A(1).numerator)*pow(int(A(1).denominator),-1,n)%n==U and all(2*abs(d*i-m*l)<=m for i,l in terms)
    for e,G in [(2,A*A-T**j),(24,A**24+1)]:
        G = G%f
        M = Q([[v[i] for i in range(8*d)] for v in [(G*x**i)%f for i in range(8*d)]])
        D = M.det()
        num,den = abs(int(D.numerator)),int(D.denominator)
        assert den==2**order(den,2)*3**order(den,3)
        D0 = num//(2**order(num,2)*3**order(num,3))
        assert D0%n==0
        # 无穷及二进两个方向合计至多 m/d，三进方向使用最大下标。
        assert D0<=2**(8*d)*(len(terms)**(8*d*e))*(2**(8*e*m))*3**(4*e*max(l for i,l in terms))
        print("范数",m,d,e,j,D0.bit_length())


if __name__=="__main__":
    for m,d in ((1,1),(2,3),(4,4),(10,2)):
        check(m,d)
