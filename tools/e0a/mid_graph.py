"""约数格的整数图嵌入。只在小秩正反例验证递归与取根。"""
from math import comb,prod
from flint import fmpz_poly
from mid_space import Z,shorten,vol


def run(j,h,a,t):
    J = 1<<j
    U = 8
    x0 = 1+J
    x = x0+t*J
    n = x*(9*J-1)
    z = -x0*pow(J,-1,n**a)%n**a
    base = []
    for i in range(h):
        c = [comb(i,l)*(-z)**(i-l)*n**max(0,a-i)*U**l for l in range(i+1)]+[0]*(h-i-1)
        for l in reversed(range(i)):
            q = (2*c[l]+base[l][l])//(2*base[l][l])
            c = [v-q*w for v,w in zip(c,base[l])]
        base.append(c)
    A = Z(base).transpose()
    I = Z([[int(i==l) for l in range(h)] for i in range(h)])
    graph = Z(A.tolist()+I.tolist())
    det = n**(a*(a+1)//2)*U**(h*(h-1)//2)
    assert int(A.det())==det and vol(graph)<=det**2*(h+1)**h
    y,stats = shorten(graph)
    p = []
    for i in range(h):
        coeff,r = divmod(int(y[i,0]),U**i)
        assert not r
        p.append(coeff)
    f = fmpz_poly(p)
    assert f and f(t)%x**a==0
    good = sum(abs(c)*U**i for i,c in enumerate(p))<x**a
    roots = [int(k) for k,_ in f.roots() if 0<=k<U and n%(x0+int(k)*J)==0]
    if good:
        assert t in roots
    print("图",j,h,a,t,stats,good,roots)
    return good


if __name__=="__main__":
    assert run(64,4,2,3)
    assert run(80,8,4,5)
