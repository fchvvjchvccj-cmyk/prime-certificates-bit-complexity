"""独立枚举最小对，计算二三光滑零支的例外。"""
from ec_grid import power,add,mul,norm,scale,exact
one=1,0
zero=0,0
def box(m):
    for a in range(-7,8):
        for b in range(-7,8):
            if 1<=norm((a,b))<=m:yield a,b
def orbit():
    sq={(i%4,j%4) for i,j in (power((a,b),2) for a in range(4) for b in range(4))}
    found=set()
    for x in box(20):
        for y in box(28):
            if norm(y)<norm(x):continue
            v=add(one,mul(x,y))
            u=add(power(x,2),power(y,2))
            if v==zero:
                assert u!=zero
                continue
            k=exact(u,v)
            if k is None or norm(k)>64:continue
            if norm(add(mul(k,x),scale(y,-1)))<norm(y):continue
            found.add(k)
            if (k[0]%4,k[1]%4) not in sq:continue
            print('余下',k,x,y)
            assert k in [(0,1),(-1,-1)]
            assert x==mul(k,y)
    print('全表',sorted(found))
    for z in [(0,1),(-1,-1)]:
        a,b=zero,one
        for j in range(1,16):
            assert (exact(b,(2,0)) is not None)==(j%5==0)
            assert (exact(b,(1,-1)) is not None)==(j%3==0)
            if j==15:assert norm(b)==90768 and norm(b)%31==0
            a,b=b,add(mul(z,b),scale(a,-1))
    print('单位零支',90768)
if __name__=='__main__':orbit()
