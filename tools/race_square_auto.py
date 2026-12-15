"""唯一输入是 n。按固定顺序搜两种块数和两种余类，重复标签经整除后放行。"""
from race_square_clock import *
from itertools import combinations_with_replacement

def produce(n):
    if n<=3 or n%2==0:return
    b=n.bit_length()
    s=-1 if n%8==5 else 1
    bills=gcds=0
    for k in (2,3):
        h=(b+6+2*k)//(2*k+1)
        if h<3:continue
        for mode,a in [('pow',3),('tr',5)]:
            aux=cost(rr(h)*(1<<h)//(2 if mode=='pow' else 4),1 if mode=='pow' else -1,True)+k-1
            ds=extract(n,s,h,mode,a,k)
            gcds+=k
            bills+=aux
            for ix in combinations_with_replacement(range(k),k):
                row=[ds[i] for i in ix]
                P=prod(row)
                if min(row)<=1 or (n-s)%P:continue
                if search(n,1<<h,k,mode=='tr')[0]:return
                _,pr,t,*_=rates(n,s,h,mode,ix,row)
                base=bills
                for seed in range(2,128):
                    z=(pow if s==1 else trace)(seed,(n-s)//P,n)
                    bills+=pr+t
                    if not check(n,s,row,z):continue
                    bits=pack(n,s,h,mode,ix,z,True)
                    assert read(n,bits)
                    v=rates(n,s,h,mode,ix,row)[4]
                    return k,h,mode,ix,base,gcds,seed,bills,v,bills+v,len(bits)

if __name__=='__main__':
    for i,n,*_ in cases():
        r=produce(n)
        assert r
        print(i,r,flush=True)
