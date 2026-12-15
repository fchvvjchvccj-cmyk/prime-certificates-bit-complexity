"""固定列宽扫描的参考实现。外层列表和计费器属于模拟器，不传入列更新函数。"""
from dataclasses import dataclass

@dataclass
class Cell:
    src: tuple = ()
    val: tuple = ()
    first: bool = False
    last: bool = False
    hole: bool = False
    mark: bool = True


def chi(y):
    return -1 if y % 8 in (3, 5) else 1


class Snapshot:
    """低两字和去掉高端零对之后的最高六字。"""
    def __init__(self, k):
        self.k = k
        self.low = [0, 0]
        self.high = [0, 0]
        self.used = 0
        self.hist = [0, 0]
        self.cut = self.nz = self.big = False

    def add(self, x, y):
        k = self.k
        for j, d in enumerate((x, y)):
            if self.used < 2:
                self.low[j] |= d << (self.used*k)
            self.hist[j] = (self.hist[j] >> k) | (d << (5*k))
        self.used = min(self.used+1, 7)
        self.nz |= x != 0
        self.big |= y > 1 or (self.used > 1 and y != 0)
        if x or y:
            self.high = self.hist.copy()
            self.cut = self.used > 6
            if not self.cut:
                self.high = [a >> ((6-self.used)*k) for a in self.high]

    def matrix(self):
        # 每行均为有符号系数，公共分母是 2 的已完成步数次幂。
        a, b, c, d = 1, 0, 0, 1
        s, unsure = 1, False
        x, y = self.low
        u, v = self.high
        for j in range(self.k):
            l = ((a*x+b*y) >> j) % 8
            r = ((c*x+d*y) >> j) % 8
            assert r & 1
            if not l & 1:
                s *= chi(r)
                c, d = 2*c, 2*d
            else:
                h = (a-c)*u+(b-d)*v
                unsure = abs(h) <= ((2 << j) if self.cut else 0)
                if h >= 0 or unsure:
                    s *= chi(r)
                    a, b, c, d = a-c, b-d, 2*c, 2*d
                else:
                    s *= chi(l)*(-1 if l%4 == r%4 == 3 else 1)
                    a, b, c, d = c-a, d-b, 2*a, 2*b
            if unsure:
                break
        assert max(abs(a)+abs(b),abs(c)+abs(d)) <= 2**(j+1)
        return (a,b,c,d),j+1,s,unsure


class Tape:
    def __init__(self, n, X, k):
        assert k >= 8 and n > 1 and n%2 == 1 and 0 <= X < 1 << n.bit_length()
        b = n.bit_length()
        self.k = k
        self.B = 1 << k
        self.N = (b+1)//k + 1
        # 仅模拟 Seeded 的装载结果，首位分别是 1 与 0。
        def slot(i):
            return Cell(tuple((t >> (i*k)) % self.B for t in (2*n+1,2*X)))
        self.cells = [slot(i) for i in reversed(range(self.N))]
        self.dummy = Cell(hole=True,mark=False)
        self.used = self.scans = self.ambiguities = 0

    def scan(self, fn, ring=False):
        # 内时钟按最短档 18N 跑。其它档只会更宽松。
        take = not self.used
        self.used = 17 if take else self.used-1
        for cell in self.cells:
            if take and cell.mark:
                cell.mark = take = False
            fn(cell)
        assert not take
        if ring:
            fn(self.dummy)
        self.scans += 1

    def convert(self):
        # 首趟拆去补位，以后每趟取最高剩余源，前插上一趟的源。
        on = True
        saved = ()
        cmp = 0
        while True:
            carry, saved = saved, ()
            hi, head = (0,0), True
            def insert(cell):
                nonlocal carry,saved,hi,head,cmp
                if on:
                    a,d = cell.src
                    cell.src = ((a>>1)+hi[0],(d>>1)+hi[1])
                    hi = (a%2*(self.B//2),d%2*(self.B//2))
                    if not cmp and cell.src[0]!=cell.src[1]:
                        cmp = 1 if cell.src[0]>cell.src[1] else -1
                if cell.src and not saved:
                    n,x = cell.src
                    saved,cell.src = (n,x,0,x,n,on,False),()
                if carry:
                    cell.val,carry = carry,cell.val
                    cell.first = head
                    cell.last = cell.val[5]
                    head = False
            self.scan(insert)
            if not saved:
                return cmp>0
            on = False

    def sweep(self, op):
        # 环的虚列由控制状态保存。移位更新从首列开始，见空位后结束。
        active = seen = done = False
        def visit(cell):
            nonlocal active,seen,done
            if done:
                return
            if cell.first:
                active = True
            if not active:
                return
            final = cell.hole
            val = op(None if final else cell.val,cell.first)
            cell.first = bool(val) and not seen
            cell.hole = not val
            cell.val = val
            cell.last = bool(val) and val[5]
            seen |= bool(val)
            done = final
        self.scan(visit,True)
        if not done:
            self.scan(visit,True)
        assert done

    def symbols(self, use_d, shift=4):
        k, B = self.k,self.B
        t = Snapshot(k)
        pending = ()
        extra = shift
        diff = False
        def start(v, first):
            nonlocal pending,extra
            old = pending
            if v:
                n,x,z,_,_,last,_ = v
                u = x
                if use_d:
                    extra,u = divmod(z+extra,B)
                t.add(u,n)
                pending = (n,x,z,u,n,last,first)
            return old
        self.sweep(start)
        sign, minus = 1,False
        while t.nz:
            (a,b,c,d),j,s,h = t.matrix()
            self.ambiguities += int(h)
            sign *= s
            if minus:
                a,c = -a,-c
            pos,neg = Snapshot(k),Snapshot(k)
            carry1,carry2,negcarry = 0,0,0
            prev = ()
            mask = (1 << j)-1
            diff = False
            def update(v, first):
                nonlocal carry1,carry2,prev,negcarry,diff
                if v:
                    n,x,z,u,y,last,cur = v
                    carry1,r = divmod(a*u+b*y+carry1,B)
                    carry2,l = divmod(c*u+d*y+carry2,B)
                    assert abs(carry1)<=B and abs(carry2)<=B
                else:
                    r,l = carry1-a*minus,carry2-c*minus
                    assert l>=0 and l<=mask and -(mask+1)<=r<=mask
                out = ()
                if first:
                    assert not ((r|l)&mask)
                else:
                    nn,xx,zz,rr,ll,high,mark = prev
                    uu = rr | ((r&mask)<<(k-j))
                    yy = ll | ((l&mask)<<(k-j))
                    out = (nn,xx,zz,uu,yy,high,mark)
                    negcarry,vv = divmod(negcarry-uu,B)
                    diff |= yy != nn
                    pos.add(uu,yy)
                    neg.add(vv,yy)
                if v:
                    prev = (n,x,z,r>>j,l>>j,last,cur)
                else:
                    carry1 = r
                return out
            self.sweep(update)
            minus = carry1<0
            assert not minus or h
            t = neg if minus else pos
            if minus and t.low[1]%4==3:
                sign = -sign
        if shift==1:
            return not (t.big and diff)
        return 0 if t.big else sign

    def square(self):
        B = self.B
        # 首位和令牌由单独的取数趟交给有限控制。
        digit = None
        def get(v):
            nonlocal digit
            if v.first:
                digit = v.val[1]
        self.scan(get,True)
        while True:
            next_digit = None
            end = need = False
            carry = q = 0
            prev = ()
            def op(v,first):
                nonlocal next_digit,end,need,carry,q,prev
                if v is None:
                    assert 0 <= carry < B
                    n,x,_,_,_,last,cur = prev
                    return (n,x,carry,0,0,last,cur)
                n,x,z,_,_,last,cur = v
                if first:
                    q = (-(z+digit*x)*pow(n,-1,B))%B
                carry,t = divmod(z+digit*x+q*n+carry,B)
                assert 0 <= carry < 2*B
                if first:
                    assert t == 0
                    out = ()
                else:
                    nn,xx,_,_,_,high,flag = prev
                    out = (nn,xx,t,0,0,high,flag)
                if need:
                    next_digit = x
                prev = (n,x,0,0,0,last,need)
                need = cur
                end |= last and cur
                return out
            self.sweep(op)
            if end:
                return
            digit = next_digit
            assert digit is not None

    def accept(self):
        if not self.convert() or not self.symbols(False):
            return False
        self.square()
        return self.symbols(True) == -1
