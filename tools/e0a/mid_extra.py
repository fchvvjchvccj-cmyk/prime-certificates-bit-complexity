"""在真实符号窗口保留低层坏行，额外取高于二维的核切片。"""
from fractions import Fraction as F
import ray_grid as rg
from mid_space import Z,kernel,shorten,vol
from mid_grid import clear


def test(a,h):
    A,d,T = 6,3*a-1,6*a-2
    cols = list(rg.normalized(A,a,T))
    raw = [p.to_dict() for p,t,z in cols]
    bad,good = [],[]
    for v in range(T,-1,-1):
        for i in range(v//2+1):
            l = v-2*i
            row = [F(int(p.get((l,i),0)))*F(A)**(i//2-c[1]) for p,c in zip(raw,cols)]
            if l+i>d:
                bad.append(clear(row))
            else:
                good.append(((l,i),row))
    M = Z(bad)
    B,piv,free = kernel(M)
    indices = piv+free[:h]
    S,_,_ = kernel(Z([[v[i] for i in indices] for v in bad]))
    print("附加窗口",a,h,len(bad),len(cols),B.ncols(),vol(S).bit_length())
    v,stats = shorten(S,True)
    vec = [0]*len(cols)
    for i,x in zip(indices,v.entries()):
        vec[i] = int(x)
    assert (M*Z([[x] for x in vec])).is_zero()
    old,_ = rg.old(A,a,d,[m for m,_ in good])
    vals = clear([sum(t*x for t,x in zip(row,vec))/F(A**(i//2)) for (l,i),row in good])
    assert any(vals) and (old*Z([[x] for x in vals])).is_zero()
    print("附加短解",rg.bits(vec),rg.bits(vals),stats)


if __name__=="__main__":
    test(7,4)
    test(8,8)
    test(9,16)
    test(12,32)
