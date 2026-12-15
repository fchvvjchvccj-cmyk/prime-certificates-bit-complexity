"""只读取 n、实际公共曲线和公开窗。两个理想取乘积，兼容重叠模数。"""
from joint_probe import fmpz_mat, fmpz_poly, Path, read, split, json, monotonic
from math import gcd
from resource import getrusage,RUSAGE_SELF

def product(P,C,coeff,d,a,b):
    M=abs(coeff[0])
    assert M and len(coeff)>=2
    x=fmpz_poly([0,1])
    F=fmpz_poly(coeff)
    z=-pow(P,-1,C**a)%C**a
    rows=[]
    for i in range(a+1):
        for j in range((b+len(coeff)-1)//len(coeff)+1):
            Q=(x-z)**i*C**(a-i)*F**j*M**max(0,b-len(coeff)*j)
            for l in range(d-Q.degree()+1):
                rows.append([0]*l+[int(Q[k]) for k in range(d-l+1)])
    H=fmpz_mat(rows).hnf()
    assert not any(any(r) for r in H.tolist()[d+1:])
    return fmpz_mat(H.tolist()[:d+1]),len(rows)

def small():
    # 模数重叠、退化导数和三重消失，逐项检验。这里仅测试整除接口。
    for coeff in [[-6,3,0],[12,0,1],[24,0,0]]:
        k=2
        P=4
        C=9*3
        assert gcd(C,abs(coeff[0]))>1 and fmpz_poly(coeff)(k)%k**3==0
        H,_=product(P,C,coeff,7,2,4)
        assert all(fmpz_poly(v)(k)%(9**2*k**4)==0 for v in H.tolist())

def recover(n,box):
    P,C,_=read(n)
    a=box['a']
    Q={tuple(k):v for k,v in box['relation']}
    assert all(not v or not j or i>=2 for (i,j),v in Q.items())
    c=[Q[i,0] for i in range(2)]
    print('系数公因子',gcd(*c),'模数公因子',gcd(c[0],C),'与输入公因子',gcd(c[0],n))
    common=gcd(c[0],n)
    if 1<common<n:
        assert common*(n//common)==n
        print('立即拒绝',common,'以下单独测试结构恢复')
    for d,s,b in [(19,4,4),(20,5,4),(21,5,4),(22,5,4)]:
        t0=monotonic()
        H,L=product(P,C,c,d,s,b)
        X=1<<(a+1)
        W=fmpz_mat([[r[i]*X**i for i in range(d+1)] for r in H.tolist()])
        t1=monotonic()
        R,T=W.lll(delta=0.76,eta=0.501,rep='zbasis',gram='approx',transform=True)
        assert R==T*W and abs(T.det())==1
        t2=monotonic()
        goal=(P<<a)**s<< (a*b)
        qualified=[v for v in R.tolist() if 0<sum(map(abs,v))<goal]
        print('维数',d+1,'原行',L,'短行',len(qualified),'构造与约化秒',round(t1-t0,6),round(t2-t1,6),flush=True)
        if qualified:
            pol=fmpz_poly([u//X**i for i,u in enumerate(qualified[0])])
            for k,_ in pol.roots():
                k=int(k)
                if not (1<<a<=k<X and C%(1+P*k)==0 and (c[0]+c[1]*k)%k**2==0):
                    continue
                pair=split(n,P*(1+P*k))
                if pair and pair[0]*pair[1]==n and min(pair)>1:
                    return [k,*pair]
    return None

if __name__=='__main__':
    small()
    start=monotonic()
    n=int(Path('checkpoints/0.n').read_text())
    comp=json.loads(Path('checkpoints/component-0-62-10-1-3.json').read_text())
    found=recover(n,comp)
    print('结果',n.bit_length(),found and found[0],round(monotonic()-start,5),getrusage(RUSAGE_SELF).ru_maxrss)
    assert found
    Path('checkpoints/ideal.json').write_text(json.dumps(found))
