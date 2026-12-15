"""单个双侧范数证书与四次格证书的独立整数试验。只在云端运行。"""
from fractions import Fraction as Rat
from math import comb
from pathlib import Path
import json
import sys


def check(h):
    if not h:
        raise ValueError("证书核验失败")


def trace(x, j, n):
    a, b = 2, x
    for bit in bin(j)[2:]:
        c = (a*b-x) % n
        a, b = (c, (b*b-2) % n) if bit == "1" else ((a*a-2) % n, c)
    return a


def joint(n, k, z):
    # 以 1 和三次单位根为基，直接验证正侧原始七次迹多项式的范数。
    def mul(x, y):
        a, b = x
        c, d = y
        return ((a*c-b*d) % n, ((a+b)*(c+d)-a*c-2*b*d) % n)

    def add(x, t):
        return ((x[0]+t) % n, x[1])

    a = (0, z)
    for _ in range(k-1):
        b = mul(a, a)
        a = mul(a, add(mul(b, add(mul(b, add(b, -7)), 14)), -7))
    x, y = add(mul(a, add(mul(a, add(a, 1)), -2)), -1)
    return (x*x-x*y+y*y) % n == 0


def issue(k):
    h = 7**k
    m = 6*h
    # 只用费马同余跳过不可能的输入，素性结论依赖后面的完整整数核验。
    n = 2*m**3+2*h-1
    while pow(2, n-1, n) != 1:
        n += m
    w = next(t for g in range(2, 256) if (t := pow(g, (n-1)//3, n)) != 1)
    for seed in range(3, 256):
        z = w*trace(seed, (n+1)//h, n) % n
        if joint(n, k, z):
            return n, z
    raise ValueError("没有找到范数见证")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def reduce_basis(rows):
    # 有理数精确正交化。重复计算规模仅为五阶，生成效率不作理论保证。
    def gram():
        v, d, mu = [], [], []
        for y in rows:
            f = [dot(y, x)/q for x, q in zip(v, d)]
            w = [Rat(t)-sum(a*x[i] for a, x in zip(f, v)) for i, t in enumerate(y)]
            v.append(w)
            d.append(dot(w, w))
            mu.append(f)
        return mu, d

    swaps = 0
    i = 1
    mu, d = gram()
    while i < len(rows):
        for j in range(i-1, -1, -1):
            s = round(mu[i][j])
            if s:
                rows[i] = [x-s*y for x, y in zip(rows[i], rows[j])]
                for t in range(j):
                    mu[i][t] -= s*mu[j][t]
                mu[i][j] -= s
        if d[i] >= (Rat(3, 4)-mu[i][i-1]**2)*d[i-1]:
            i += 1
        else:
            rows[i], rows[i-1] = rows[i-1], rows[i]
            swaps += 1
            i = max(i-1, 1)
            mu, d = gram()
    return swaps


def make_row(n, m, a, b):
    r = -pow(m, -1, n) % n
    weights = [1, a, a*a, a*a*b, a*a*b*b]
    rows = [[weights[i]*n**max(2-j, 0)*comb(j, i)*(-r)**(j-i) if i <= j else 0
             for i in range(5)] for j in range(5)]
    swaps = reduce_basis(rows)
    v = min(rows, key=lambda x: sum(map(abs, x)))
    return [x//w for x, w in zip(v, weights)], swaps


def value(c, x):
    y = 0
    for t in reversed(c):
        y = y*x+t
    return y


def signs(c, a, b):
    # 代入 (a+bt)/(1+t)，消去四次分母后查系数同号，端点必须严格非零。
    v = [0]*5
    for j in range(5):
        for i in range(j+1):
            for k in range(5-j):
                v[i+k] += c[j]*comb(j, i)*a**(j-i)*b**i*comb(4-j, k)
    return v[0]*v[4] > 0 and all(x*v[0] >= 0 for x in v)


def sign_cover(c, a, b):
    if signs(c, a, b):
        return [(a, b, 1)]
    if a == b:
        return [(a, b, 0)]
    mid = (a+b)//2
    return sign_cover(c, a, mid)+sign_cover(c, mid+1, b)


def merge(c, cover):
    # 相邻段的并集若可用同一符号证书验证，则直接合并。
    out = []
    for l, r, direction in cover:
        if direction and out and out[-1][2] and signs(c, out[-1][0], r):
            out[-1] = (out[-1][0], r, 1)
        else:
            out.append((l, r, direction))
    return out


def verify(n, k, z, q, rows):
    m = 6*7**k
    check(n > 1 and n % m == 2*7**k-1 and joint(n, k, z))
    check(q > 1 and n <= m*q**len(rows))
    for i, (c, cover) in enumerate(rows):
        a, b = q**i, q**(i+1)
        t, u, v, w, x = c
        check(any(c) and (m**4*t-m**3*u+m*m*v-m*w+x) % (n*n) == 0)
        check((m**3*u-2*m*m*v+3*m*w-4*x) % n == 0)
        check(abs(t)+a*abs(u)+a*a*(abs(v)+b*abs(w)+b*b*abs(x)) <= a*a*m*m)
        start = a
        for l, r, direction in cover:
            check(start == l <= r < b)
            start = r+1
            if direction == 0:
                check(l == r and (value(c, l) != 0 or 1+m*l >= n or n % (1+m*l) != 0))
                continue
            check(direction == 1 and signs(c, l, r))
        check(start == b)


def emit_lean(out, n, k, z, q, rows):
    # 从整数证书生成云端重放输入。没有外部素性预言或可信布尔值。
    m = 6*7**k
    lines = ["import RaceSumInterval",
             "namespace BitRace.OrbitEnd.Joint.SumGate.Sample",
             "open Quartic Tower", "set_option maxRecDepth 30000",
             "set_option maxHeartbeats 3000000", f"def N := {n}",
             f"theorem witness : Tower.check ({z} : ZMod N) {k-1}=0 := by decide +kernel"]
    for i, (c, cover) in enumerate(rows):
        lines.extend([f"def c{i} : Vec := ({','.join(map(str, c))})",
                      f"theorem row{i} : Row N {m} {q} {i} c{i} := by",
                      "  refine ⟨?_,by decide +kernel,?_⟩",
                      "  · unfold fits;decide +kernel",
                      "  intro u lo hi",
                      f"  change {q**i}≤u at lo", f"  change u<{q**(i+1)} at hi"])
        for l, r, direction in cover:
            check(direction == 1)
            lines.extend([f"  by_cases h{l} : u≤{r}",
                          f"  · apply excludes (l:={l}) (r:={r}) (by decide +kernel) <;> omega"])
        lines.append("  omega")
    lines.extend(["theorem prime : Nat.Prime N := by",
                  f"  apply Tower.proof (Q:={q}) (L:={len(rows)}) (by decide +kernel) (by decide +kernel) " +
                  "(by decide +kernel) (by decide +kernel) _ witness (by decide) (by decide +kernel)",
                  "  intro i hi", "  interval_cases i"])
    lines += [f"  · exact ⟨_,row{i}⟩" for i in range(len(rows))]
    lines.extend(["#print axioms prime", "end BitRace.OrbitEnd.Joint.SumGate.Sample"])
    out.write_text("\n".join(lines)+"\n")


def main(out):
    k, q = 24, 4096
    n, z = issue(k)
    m = 6*7**k
    check(5**5*n**3*q**3 < m**10 and n > m**3)
    print("输入", n, "位数", n.bit_length(), "见证", z, "模数", m, flush=True)
    rows = []
    if out.exists():
        nn, kk, zz, qq, rows = json.loads(out.read_text())
        check((n, k, z, q) == (nn, kk, zz, qq))
        rows = [(c, sign_cover(c, q**i, q**(i+1)-1)) for i, (c, _) in enumerate(rows)]
        print("复用已生成的前缀", len(rows), flush=True)
    while m*q**len(rows) < n:
        a = q**len(rows)
        c, s = make_row(n, m, a, a*q)
        cover = sign_cover(c, a, a*q-1)
        rows.append((c, cover))
        print("区间", len(rows), "格交换", s, "符号段", len(cover), flush=True)
        temp = out.with_suffix(".tmp")
        temp.write_text(json.dumps([n, k, z, q, rows]))
        temp.replace(out)
    rows = [(c, merge(c, cover)) for c, cover in rows]
    verify(n, k, z, q, rows)
    compact = out.with_suffix(".compact.json")
    compact.write_text(json.dumps([n, k, z, q, rows]))
    verify(*json.loads(compact.read_text()))
    emit_lean(Path("RaceSumSample.lean"), n, k, z, q, rows)
    print("已通过整数核验，符号段合计", sum(len(x[1]) for x in rows),
          "系数绝对值位长合计", sum(abs(x).bit_length() for row, _ in rows for x in row))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
