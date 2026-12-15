"""在同一模数上分列算术图、最大连续平方和已装帧乘积内核。"""
from tri_verify import *
from gauss_pay import Graph,ordinary,plan,count,kernel,power


class Book(Graph):
    def __init__(self,n):
        super().__init__(n)
        self.line = ''
        self.sq = {}

    def mul(self,x,y,minus=0):
        # 仅复用同一主输入的首平方，避免假定可缓存整条轨迹。
        if x is y and x[1]==0 and x in self.sq:
            v,h = self.sq[x]
            return (v-minus)%self.n,h
        self.line += 's' if x is y else 'm'
        t = super().mul(x,y,minus)
        if x is y and x[1]==0:
            self.sq[x] = (t[0]+minus)%self.n,t[1]
        return t

    def apply(self,t,j):
        assert j>0
        v = t
        a = (j&-j).bit_length()-1
        m = j>>a
        if m>1:
            if m==3 or len(count(plan(m,4)))<len(count(ordinary(m))):
                v = self.smooth(t,m)
            else:
                v = self.diff(t,m)
        for _ in range(a):
            v = self.dbl(v)
        assert v[0]==D(t[0],j,self.n)
        return v

    def stats(self):
        return (self.cost,self.line.count('s'),max(map(len,self.line.split('m'))),self.peak)


def project(T,e,n):
    out = Book(n)
    x = out.apply((T%n,0),e)
    return x[0],out.stats()


def auxbill(h,K,s,hs):
    result = []
    packet = aux(h,K)
    assert auxiliary(s,h,K,hs,packet)
    for m,((i,j),r) in enumerate(zip(forms,hs)):
        d = K*(s+i)
        if j==1:
            z,c = power((5,7)[m],d,r)
            line = ''.join('s'+'m'*(v=='1') for v in bin(d)[3:])
            start = c,line.count('s'),max(map(len,line.split('m'))),c
        else:
            z,start = project(66,d,r)
        assert z==packet[m]
        result.append((r.bit_length(),start,h-1 if j==1 else h-2))
    print('aux',result)
    return result


def bill(h,A,method):
    K,s,hs,n = data(h,A)
    auxs = auxbill(h,K,s,hs)
    g = n.bit_length()
    for name in method:
        ids = [0,1] if name in ['B','D','pair'] else list(range(4))
        if name.startswith('A'):
            ids = [int(name[1])]
        ct = [auxs[i] for i in ids]
        agr = sum(kernel(t[0]+v,l) for l,t,v in ct)
        avr = sum(kernel(v,l) for l,_,v in ct)
        bits = sum(l for l,_,_ in ct)
        # 另列小常数乘移到固定仿射控制的结果。
        saved = sum(kernel(auxs[i][1][0]-auxs[i][1][1],auxs[i][0])
                    for i in ids if i<2)
        options = []
        for i in (ids if name.startswith('A') else [0,1]):
            j = 0
            if name=='quarter':
                j = next(j for j in range(2,h*2+4) if (min(hs)*(1<<j)-1)**3>n)
            v,pro = project(66 if A==6 else -3,(n+1)//(hs[i]<<j),n)
            book = Book(n)
            t = v,0
            if j:
                a,k = book.apply(t,1<<(j-1))
                t = (-a)%n,k
            x = t[0]
            assert 2!=x and gcd(x-2,n)==1
            if name.startswith('A') or name=='pair':
                assert book.apply(t,hs[i])[0]==2
            elif name=='D':
                y = book.apply(t,s)
                assert book.apply(t,s*s+1)[0]==y[0]
            else:
                y = book.apply(t,s)
                z = book.apply(y,s)
                if name=='B':
                    assert book.apply(z,s)[0]==x and z[0]!=x and gcd(n,s**6-1)==1
                else:
                    z2 = book.mul(z,z)
                    xyz = book.mul(book.mul(t,y),z)
                    assert (x*x+y[0]**2+z2[0]-xyz[0]-4)%n==0
                    assert (x-2)**2%n
            print(name,i,pro,book.stats())
            assert book.cost==len(book.line)
            options.append((pro[0],book.cost))
        if name=='pair':
            p,v = map(sum,zip(*options))
        else:
            p,v = min(options)
        wire = bits+g*(1+(name=='pair'))
        print('total',g,name,p,v,agr,avr,kernel(p+v,g)+agr,kernel(v,g)+avr,wire,'affine',kernel(p+v,g)+agr-saved)


def extra():
    s = 12486
    hs,n = values(s)
    x,fee = project(-3,(n+1)//hs[0],n)
    b = Book(n)
    t = x,0
    y = b.apply(t,s)
    z = b.apply(y,s)
    b.mul(z,z)
    b.mul(b.mul(t,y),z)
    u = b.apply(t,7)
    w = u[0]-2,u[1]
    assert b.mul(w,w)[0]!=0 and poly(x,s,n)==0
    print('extra',n.bit_length(),fee,b.stats())


if __name__=='__main__':
    bill(88,0,['A0','A1','B','C','D','E'])
    bill(88,20,['pair'])
    bill(90,6,['quarter'])
    extra()
