"""核对符号的精确分布、退化点、选择子的实际阶和五条路径的同一输入。"""
from collections import Counter
from itertools import product
from math import gcd
from random import Random
from lucas_balance import Full, exps, ref, params, execute
from lucas_seventh import seventh,jac,direct


def group():
    tail = Counter()
    for a,b,c in product(range(7),repeat=3):
        assert (3*a-2*b-c+4*(a+4*b+2*c))%7==0
        for u,v,w in product((-1,1),repeat=3):
            if (3*a-2*b-c)%7:
                tail["hit"] += 1
                if u*v*w==-1:
                    tail["filter"] += 1
                    if (a+b+c)%7:
                        tail["full"] += 1
                    if (a+b+c)%7 or len({u,v,w})>1:
                        tail["either"] += 1
    print("group",tail,flush=True)


def check():
    got = {}
    selected = 0
    largest = Counter()
    for n in (13,41,97,293,1373):
        if not ref.prime(n) or n%14!=13:
            continue
        a,k,m = params(n)
        L = a*7**k
        h = L//7**(k//2)
        counts = Counter()
        for v in range(n if n<=293 else 30):
            g = Full(n)
            y = g.generate(v,a,k,m,True)
            w = g.mixed(y,tuple(i*(a//2) for i in exps(k)[1]))
            d = g.fieldnorm(w)
            z = g.fieldnorm(y)
            assert ref.power(g.raw(z),h//14,n)==g.raw(d)
            j,neg = direct(v,n)
            if j and neg:
                counts["pre"] += 1
                assert ref.power(g.raw(z),h//2,n)==ref.red(ref.scale(-1,ref.ONE),n)
                if g.raw(d)==ref.red(ref.scale(-1,ref.ONE),n):
                    got.setdefault("no7",(n,v))
                if g.raw(z)==ref.red(ref.scale(-1,ref.ONE),n):
                    got.setdefault("minus",(n,v))
                for mode in (False,True):
                    try:
                        g.balanced(y,a,k,mode)
                        counts["full" if mode else "union"] += 1
                    except ValueError as e:
                        got.setdefault(str(e),(n,v))
            g = Full(n)
            x = g.generate(v,a,k,m,False)
            try:
                t = g.extract(x,a,k,True)
            except ValueError:
                continue
            # 另起标准迹链实算正侧的全部阶，避免循环使用待验结论。
            r = g.v[t]
            l = g.scalar(g.sub(t,g.two))
            assert g.v[g.power(l,L//2)[0]]==n-2
            assert g.v[g.power(l,L//7)[0]]!=2
            assert pow(r,(n-1)//2,n)==n-1
            selected += 1
        print("field",n,counts,flush=True)
    print("cases",got,"selected",selected,flush=True)
    for n in range(13,350,14):
        if ref.prime(n):
            continue
        for v in range(min(n,25)):
            e = seventh(v,n)
            expected = 0
            r = n
            for p in range(2,n+1):
                if r%p:
                    continue
                if p%7!=6:
                    expected = None
                    break
                while r%p==0:
                    expected += seventh(v%p,p)
                    r //=p
            if expected is not None:
                assert e==expected%7
            if e and jac(sum(v**j for j in range(7)),n)==-1:
                got.setdefault("fake",(n,v,e))
    print("fake",got.get("fake"),flush=True)


def no_filter():
    # 与第五条相同的选择子，故意跳过互反，分离两种收益。
    n = 17310213343266618525358315567
    rng = Random(731)
    b = n.bit_length()
    total = success = words = 0
    for i in range(192):
        v,w,z = [rng.getrandbits(b) for _ in range(3)]
        if v>=n:
            continue
        g = Full(n)
        a,k,m = params(n)
        try:
            x = g.generate(v,a,k,m,False)
            r = g.extract(x,a,k,True)
            words += 1
            if 0<z<n:
                t = g.minus_six(r,z)
                g.negative(r,t)
                for j in (*x,t):
                    g.op("out",j)
                assert execute(n,"E",certificate=g.raw((*x,t)))[0] is not None
                success += 1
        except ValueError:
            pass
        total += g.bill()[-1]
    print("unfiltered valid-input core",success,total,words,total//success,flush=True)


def bench():
    n = 17310213343266618525358315567
    a,k,m = params(n)
    L = a*7**k
    assert L*L<n<(6*L+1)*(L-1)
    rng = Random(731)
    b = n.bit_length()
    for i in range(300):
        v,w,z = [rng.getrandbits(b) for _ in range(3)]
        if max(v,w,z)>=n or not z or jac(sum(v**j for j in range(7)),n)!=-1 or not seventh(v,n):
            continue
        table = {}
        for mode in "EADBC":
            c,_,bill,prefix,stats = execute(n,mode,v,w,z)
            if not c:
                break
            out = execute(n,mode,certificate=c)
            assert out[0]==c
            table[mode] = prefix,bill,out[2],stats
        if len(table)==5:
            print("same",i,v,w,z,flush=True)
            for mode in "ABCDE":
                print(mode,table[mode],flush=True)
            return
    raise AssertionError("未遇到共同样本")


if __name__=="__main__":
    group()
    bench()
    check()
    no_filter()
