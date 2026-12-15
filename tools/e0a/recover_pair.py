"""只读公开四元组，分别用三进制扫描和双重整除格恢复因子。"""
from math import gcd, comb, isqrt, prod
from pathlib import Path
import json
from flint import fmpz_mat, fmpz_poly
from cubic_lattice import taylor, roots, exact

disk = Path('checkpoints/recover')
public = Path('checkpoints/hidden-public.txt')


def inputs():
    n, C, F, H = map(int, public.read_text().split())
    assert F*C == n+1 and F >= 4 and F & (F-1) == 0
    assert gcd(C, 6) == 1 and H >= 3 and (C-1) % H == 0
    return n, C, F, H


def strip(x):
    assert x > 0
    a = 0
    while x % 3 == 0:
        a += 1
        x //= 3
    return a, x


def semi(C, H, limit=64):
    a = strip(C-1)[0]
    stats = dict(sqrt=0, digits=0, check=0, pairs=0)
    def check(x):
        stats['check'] += 1
        if 1 < x < C and C % x == 0 and (x-1) % H == 0 and (C//x-1) % H == 0:
            return min(x, C//x)
    for m in range(1, limit+1):
        for U in range(1, m+1):
            V = m//U
            if U*V != m or m % 3 == 0 or gcd(U, V) > 1:
                continue
            stats['pairs'] += 1
            # 同层先检二次方程，避免多做三进制扫描。
            if U <= V:
                stats['sqrt'] += 1
                w = isqrt((U+V)**2+4*m*(C-1))
                d = (w-U-V)//(2*m)
                if (1+U*d)*(1+V*d) == C:
                    x = check(1+U*d)
                    if x:
                        return x, stats
            for j in (0, 1):
                stats['sqrt'] += 1
                R = isqrt(C//(m*3**j))
                i = zeros = 0
                while R:
                    stats['digits'] += 1
                    if R % 3:
                        if zeros >= a and 2*(i-a)+j > 0:
                            x = check(1+U*3**a*R)
                            if x:
                                return x, stats
                        zeros = 0
                    else:
                        zeros += 1
                    R //= 3
                    i += 1
    return None, stats


def basis(C, M, H, a, b, d, U):
    assert gcd(C, M*H) == 1 and a <= d and b <= d
    z = (-pow(H, -1, C**a)) % (C**a)
    out = []
    for j in range(d+1):
        v = [0]*(d+1)
        v[j] = C**max(0,a-j)*M**max(0,b-j)
        for i in reversed(range(min(a,j))):
            c, m = C**(a-i), M**max(0,b-i)
            # 仅需逆元模 c，平移幂也在模 c 下求。
            w = sum(v[l]*comb(l,i)*pow(z,l-i,c) for l in range(i+1,j+1))
            v[i] = m*((-w*pow(m,-1,c)+c//2) % c-c//2)
        out.append([u*U**i for i,u in enumerate(v)])
    assert prod(v[i] for i,v in enumerate(out)) == C**(a*(a+1)//2)*M**(b*(b+1)//2)*U**(d*(d+1)//2)
    return z, out


def strict(C, M, H, L, U, d, a, b):
    D = d+1
    return (D**D << (d*D//2))*C**(a*(a+1))*M**(b*(b+1))*U**(d*D) < (H**a*L**(a+b))**(2*D)


def params(C, M, H, L, U, d):
    # 两个整数最大值可分别用相邻比比较。
    D = d+1
    def pick(N, x):
        top = x**D
        return sum(N**j < top for j in range(1,D))
    a,b = pick(C,H*L), pick(M,L)
    return (a,b) if strict(C,M,H,L,U,d,a,b) else None


def recover(C, H, M, L, U, d, a, b, tag=None):
    assert strict(C,M,H,L,U,d,a,b)
    z, mat = basis(C,M,H,a,b,d,U)
    file = disk/(tag+'.json') if tag else None
    if file and file.exists():
        v = json.loads(file.read_text())
    else:
        red = fmpz_mat(mat).lll(delta=0.8, eta=0.501, gram='approx')
        v = [exact(int(red[0,i]),U**i) for i in range(d+1)]
    height = sum(abs(u)*U**i for i,u in enumerate(v))
    assert 0 < height < H**a*L**(a+b)
    assert all(x % M**max(0,b-i) == 0 and taylor(v,z,i) % C**max(0,a-i) == 0 for i,x in enumerate(v))
    width = (U-1).bit_length()
    rr = sorted(roots(v,width)[0])
    assert rr == sorted(int(x) for x,_ in fmpz_poly(v).roots() if 0 <= x < 2**width)
    hits = [H*t+1 for t in rr if L <= t < U and M%t == 0 and C%(H*t+1) == 0 and (H*t+1)**2 <= C]
    if file and not file.exists():
        disk.mkdir(exist_ok=True)
        file.with_suffix('.tmp').write_text(json.dumps(v))
        file.with_suffix('.tmp').replace(file)
    return hits, len(rr)


def windows(C,H):
    # 理论覆盖支路。与最高尺度的快探针分开，后者落空才需要继续。
    if not (C>=2**768 and gcd(C,6)==1 and (C-1)%H==0 and
            H**9>=C*C and strip(H)[1]==1):
        return
    K, width = 1, (C.bit_length()+1023)//1024
    while 3**(128*K)<C:
        K += 1
    jump = 3**K
    assert strict(C,64*(jump//3)*((C-1)//H),H,1,2**width,28,10,4)
    for e in range(1,17):
        M = 4*e*(jump//3)*((C-1)//H)
        if gcd(M,C)>1:
            # 公因子必来自 e。取出后仍可处理其余分支。
            yield (0,gcd(C,M),0,0)
            continue
        J = H
        while J<isqrt(C):
            top = (isqrt(C)-1)//J
            for i in reversed(range((top.bit_length()+width-1)//width)):
                L = 1<<(i*width)
                yield J,M,L,min(L<<width,top+1)
            J *= jump


def covered(C,H):
    for J,M,L,U in windows(C,H):
        if not J:
            yield M
            continue
        # 先尝试低维数，失败时保留已证的固定维上限。
        for d in range(1,29):
            ab = params(C,M,J,L,U,d)
            if ab is not None:
                break
        assert ab
        hits,_ = recover(C,J,M,L,U,d,*ab)
        yield from hits


def first(C,H,layer):
    # 先试最高尺度及最小缺失倍数，命中就可独立验证。分层版先试三部恰为 H。
    M = 4*(C-1)//(H if layer else 1)
    top = (isqrt(C)-1)//H
    for i in reversed(range(top.bit_length())):
        L = 1 << i
        U = min(2*L,top+1)
        for d in range(1,97):
            ab = params(C,M,H,L,U,d)
            if ab is not None:
                break
        assert ab
        hits, num = recover(C,H,M,L,U,d,*ab,tag=f'first-{layer}-{i}')
        print('grid',layer,i,d,ab,'roots',num,'hits',len(hits),flush=True)
        if hits:
            return min(hits)


if __name__ == '__main__':
    n,C,F,H = inputs()
    for layer in (True,False):
        r = first(C,H,layer)
        assert r and C%r == 0
        print('LLL',layer,r.bit_length(),(C//r).bit_length())
    p, stats = semi(C,H)
    assert p == r
    assert next(covered(C,H)) == p
    print('all scheduled windows',sum(1 for _ in windows(C,H)))
    print('semiprime',stats,'r',p,'three',strip(p-1)[0])
