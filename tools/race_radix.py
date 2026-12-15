"""七倍投影、有限进位覆盖与独立实例。运行产物只落在云盘。"""
from itertools import combinations
from math import isqrt, lcm
from pathlib import Path
from race_twist_probe import N, check, gate, project, trace, regression
import sys


def step(x, y, n, k):
    t = x*x % n
    if k == 2:
        return (t-2) % n, x*y % n
    if k == 3:
        return x*(t-3) % n, y*(t-1) % n
    check(k == 7)
    v = t*t % n
    h = v*t % n
    return x*(h-7*v+14*t-7) % n, y*(h-5*v+6*t-1) % n


def eighth(c, n):
    check(n % 2 == 1)
    c %= n
    return (c+((-n*c) % 8)*n)//8


def radix(n):
    x, y, i = -5, 1, 1
    for k in [2, 3, 3, 3, 2]+[7]*48:
        if i == 108:
            p, q, r = x*a, y*b, (x+y)*(a+b)
            c, d = (p+21*q) % n, (r-p-q) % n
        x, y = step(x, y, n, k)
        i *= k
        if i == 6:
            a, b = x, y
        check(trace(-5, i, n) == x)
        check((2*trace(-5, i+1, n)+5*x-21*y) % n == 0)
        check((x*x-21*y*y-4) % n == 0)
    z = eighth(x*(c-7*d)+y*(21*d-7*c), n)
    check(2*z % n == (trace(-5, i+114, n)-7*lucas(i+114, n)) % n)
    return z


def lucas(i, n):
    # 独立二进制伴随矩阵，避免在 3、7 的倍数上约去 21。
    a, b = 0, 1
    for bit in bin(i)[2:]:
        a, b = (a*(2*b+5*a)) % n, (b*b-a*a) % n
        if bit == "1":
            a, b = b, (-5*b-a) % n
    return a


def down(z, n):
    a = (3*z*z+2) % n
    return -z*((a+1)*(a*a-2)+1) % n


def params(l):
    m, a, b = 6*7**(24-l), 6*7**(3*l), 229*7**l
    check(3*N == a*m**3+b*m-3)
    return m, a, b


def cuts(m, a, b):
    t = (3*a*m+b)//(m-3)

    def first(f):
        x, y = 0, 1
        while not f(y):
            x, y = y, 2*y
        while x+1 < y:
            j = (x+y)//2
            if f(j):
                y = j
            else:
                x = j
        return y

    check(3*t < m and a < m and b < m)
    lo = first(lambda j: (u := (a-1)//j)*(b+3*u)+a < m)
    hi = first(lambda j: (w := (3*(a*m+j))//(m*j-b))*(w+b)+3*t < m)
    return lo, hi, (a-1)//lo, 3*(a*m+hi)//(m*hi-b), t


def primes(limit):
    return [p for p in range(3, limit+1, 2)
            if p != 7 and all(p % i for i in range(2, isqrt(p)+1))]


def mask(p):
    return ((1 << p)-1) ^ sum(1 << i for i in {j*j % p for j in range(p)})


def wheel(p, m, a, b, start):
    # 一阶差分每次只加上固定二阶差分。
    d = ((b-m*start)**2+12*(a*m+start)) % p
    e = (m*m*(2*start+1)-2*b*m+12) % p
    f = 2*m*m % p
    v = mask(p)
    bits = 0
    for i in range(p):
        bits |= (1-(v >> d & 1)) << i
        d, e = (d+e) % p, (e+f) % p
    return bits


def repeat(bits, p, size):
    while p < size:
        bits |= bits << p
        p *= 2
    return bits & ((1 << size)-1)


def minimal(m, a, b, lo, hi):
    full = (1 << (lo+hi-1))-1
    table = {p: repeat(wheel(p, m, a, b, 1-lo), p, lo+hi-1) for p in primes(47)}
    for size in range(1, len(table)+1):
        good = []
        for ps in combinations(table, size):
            x = full
            for p in ps:
                x &= table[p]
            if not x:
                good.append(ps)
        if good:
            print("最少模数", size, len(good), min(good, key=sum))
            return min(good, key=sum)
    raise ValueError("没有覆盖")


def sieve(l, lo, hi):
    m, a, b = params(l)
    size = lo+hi-1
    unit = 1 << 21
    table = {}
    path = Path(f"../checkpoints/l{l}.pos")
    start = int(path.read_text()) if path.exists() else 0
    for i in range(start, size, unit):
        count = min(unit, size-i)
        x = (1 << count)-1
        for p in primes(251):
            if p not in table:
                v = wheel(p, m, a, b, 1-lo)
                table[p] = repeat(v, p, unit+p)
            x &= table[p] >> (i % p)
            if not x:
                break
        while x:
            t = i+(x & -x).bit_length()-lo
            d = (b-m*t)**2+12*(a*m+t)
            print("余项", t, flush=True)
            check(isqrt(d)**2 != d)
            x &= x-1
        temp = path.with_suffix(".tmp")
        temp.write_text(str(i+count))
        temp.replace(path)
    print("覆盖完成", 24-l, size, max(table, default=0), flush=True)


def sample():
    m, a, b = params(4)
    lo, hi, u, w, t = cuts(m, a, b)
    ps = minimal(m, a, b, lo, hi)
    check(all((i*i*(i-b)-9*a) % 5 for i in range(5)))
    z = radix(N)
    for k in range(24, 17, -1):
        h = (N+1)//(2*7**k)
        check(z == project(N, h) and gate(N, k, z))
        print("等级、位数、二进制乘积", k, z.bit_length(), 2*((h//2).bit_length()-1))
        if k == 20:
            short = z
        z = down(z, N)
    for j in range(3, 350, 2):
        h = 216*7**48+229
        z = radix(j)
        check(z == (trace(-5, h//2, j)-7*lucas(h//2, j))*((j+1)//2) % j)
        check(down(z, j) == (trace(-5, 7*h//2, j)-7*lucas(7*h//2, j))*((j+1)//2) % j)
    regression()
    tab = ",".join(f"({p},{mask(p)})" for p in ps)
    print("参数", m, a, b, lo, hi, u, w, t, "周期上界", lcm(*(p-1 for p in ps)))
    print("掩码", tab)
    Path("RaceRadixSample.lean").write_text(f"""import RaceRadixReuse
namespace BitRace.OrbitEnd.Joint.SumGate.Radix.Sample
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
def N := {N}
def masks : List Mask := [{tab}]
theorem signal : Twist.check ({short} : ZMod N) 19=0 := by decide +kernel
theorem safe : ∀ q ∈ masks, valid q := by
  simp only [masks,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const]
  decide +kernel
theorem covers : cover masks {m} {a} {b} 0 {lo} {lo+hi-1}=true := by decide +kernel
theorem certified : N.Prime := by
  apply Radix.prime (A:={a}) (B:={b}) (C:=0) (r:=5) (L:={lo}) (K:={hi})
    (U:={u}) (W:={w}) (T:={t}) (s:=masks)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ signal _ (by decide +kernel) (by decide +kernel) safe
  · exact covers
  · constructor <;> decide +kernel
theorem reuse (v : ℤ) (p : 1≤v) (cong : v ≡ 1 [ZMOD period]) :
    cover masks ({m}*v^6) ({a}*v^3) ({b}*v) 0 {lo} {lo+hi-1}=true := by
  have div : ∀ q ∈ masks, q.1 ∣ period := by
    simp only [masks,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const]
    decide +kernel
  have hp : 1≤v^3 := one_le_pow₀ p
  have gp : 1≤v^6 := one_le_pow₀ p
  apply transport div _ _ _ (Int.ModEq.refl 0) _ (by decide +kernel) covers
  · simpa using (Int.ModEq.refl ({m}:ℤ)).mul (cong.pow 6)
  · simpa using (Int.ModEq.refl ({a}:ℤ)).mul (cong.pow 3)
  · simpa using (Int.ModEq.refl ({b}:ℤ)).mul cong
  · nlinarith [mul_le_mul hp gp (by decide) (by positivity)]
#print axioms reuse
#print axioms certified
end BitRace.OrbitEnd.Joint.SumGate.Radix.Sample
""")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        sample()
    else:
        m, a, b = params(5)
        lo, hi, *_ = cuts(m, a, b)
        sieve(5, lo, hi)
        m, a, b = params(6)
        check(a == m)
        lo, hi = 300000000, 600000000
        u = (m-1)//lo
        w = 3*(m*m+hi)//(m*hi-b)
        check(2*u*(b+3*u) < m and b+4 < m+1)
        check(w*(w+b)*2 < m and m > 100 and b > 24)
        check(all(0 < 27+b*j**3-j**4 < m*j-3 for j in range(1, 25)))
        check(all((i*i*(i-b)-9*a) % 5 for i in range(5)))
        print("十八级端点", u, w, flush=True)
        sieve(6, lo, hi)
