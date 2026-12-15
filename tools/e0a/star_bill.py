"""同一输入重放三迹、单迹及仅两方向的固定点，核对每个模数的扫描费用。"""
from star_check import source,parse,generate,verify
from tri_bill import Book,auxbill,kernel,project


def bill(h):
    n = source(h)
    s,_,K,hs = parse(n)
    g = n.bit_length()
    proof = generate(n)
    assert proof and verify(n,proof)
    x,p = project(66,(n+1)//hs[0],n)
    assert x==proof[0]
    print('input',g,'projection',p)
    auxs = auxbill(h,K,s,hs)
    for mode,ids in [('three',[0,1,2,3]),('one',[0]),('two',[0,2])]:
        book = Book(n)
        t = x,0
        if mode=='three':
            y = book.apply(t,s)
            first = book.cost
            z = book.apply(y,s)
            print('iterations',first,book.cost-first)
            zz = book.mul(z,z)
            xyz = book.mul(book.mul(t,y),z)
            assert (x*x+y[0]**2+zz[0]-xyz[0]-4)%n==0
        elif mode=='one':
            assert book.apply(t,hs[0])[0]==2 and x!=2
        else:
            y = book.apply(t,s)
            assert book.apply(y,s+1)[0]==x
            assert [hs[i] for i in ids]==[s*(s+1)+1,s*(s+1)-1]
        assert book.cost==len(book.line)
        ct = [auxs[i] for i in ids]
        ag = sum(kernel(a[0]+c,l) for l,a,c in ct)
        av = sum(kernel(c,l) for l,a,c in ct)
        bits = g+sum(l for l,_,_ in ct)
        G = kernel(p[0]+book.cost,g)+ag
        V = kernel(book.cost,g)+av
        saved = sum(kernel(auxs[i][1][0]-auxs[i][1][1],auxs[i][0])
                    for i in ids if i<2)
        print(mode,book.stats(),bits,ag,av,G,V,G-saved)


if __name__=='__main__':
    for h in (80,116,250):
        bill(h)
