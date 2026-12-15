"""同一输入分开核算候选验证、重复自验、外验和失败字段。"""
from joint_scale import *
from joint_stage import *
from joint import verify as check
from probe import unpack

def validate():
    for path in sorted(Path('checkpoints').glob('sample-*.json')):
        _,j,i=path.stem.split('-')
        j,i=int(j),int(i)
        a=json.loads(path.read_text())
        n,z=a['n'],a['z']
        new=sample(j,i)
        assert all(a[k]==new[k] for k in ['n','z','p','u'])
        word=format(z,f'0{n.bit_length()}b')
        g,v,h=Counter(),Counter(),Counter()
        assert check(n,word,g) and check(n,word,h) and check(n,word,v) and h==g==v
        assert not check(n,word,Counter(),cap=g['位置']-1)
        print('核验',j,i,g['乘']+g['平方']+g['合乘'],(g+h)['长迹'],v['长迹'])
    # 让高次三部存在，且晚失败确实进入合数长链。
    for j in (128,192,256):
        P=1<<j
        for s in (1,-1):
            for r in range(50,500):
                n=P*3**r+s
                if n%5==0:break
            else:raise ArithmeticError
            for z in range(100):
                c=Counter()
                assert not check(n,format(z,f'0{n.bit_length()}b'),c)
                if c['长迹']:
                    print('合数',j,s,n.bit_length(),z,c)
                    break
            else:raise ArithmeticError
    # 完整二部层共用一条链。逐层和直接复合及饱和支持比较。
    for M in (7*17*41,7**2*17,3**3*5*13):
        for z in range(40):
            P,d,U=4,15,10
            for a,G in enumerate(probe(M,P,d,z,U,Counter())):
                h=isqrt(U-1)+1
                J=(U+2*h-1)//(2*h)
                full=prod(dick(z,(P<<a)*d*k//4,M) for k in range(1,2*h*(J+1),2))
                assert gcd(pow(full,M.bit_length(),M),M)==gcd(pow(G,M.bit_length(),M),M)
    print('完整层通过')

if __name__=='__main__':validate()
