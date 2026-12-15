"""在云端从固定种子生成扭转迹证书，独立检查稀疏三次式及格证书复用。"""
import json
import sys
from pathlib import Path

from race_sum_probe import check, joint, trace, value

N = 3037684238877695016957645920318013246594045803196333038037418489
K = 24
H = 7**K
M = 6*H


def div3(v, n):
    # 这里只需模数为一模三。按余数选一次修正，整除可由三状态逐位实现。
    check(0 <= v < n and n % 3 == 1)
    return (v + ((-v) % 3)*n)//3


def project(n, m):
    # s=1，起点为负五。首个一位已知，初始相邻迹为负五和二十三。
    check(m >= 3 and m % 2 == 1)
    a, b = -5 % n, 23 % n
    for bit in bin(m//2)[3:]:
        c = (a*b+5) % n
        a, b = (c, (b*b-2) % n) if bit == "1" else ((a*a-2) % n, c)
    return div3((-a-b) % n, n)


def gate(n, k, z):
    if n < 3 or n % 6 != 1 or k < 1 or not 0 <= z < n or (n+1) % 7**k:
        return False
    a = (-3*z*z-2) % n
    for _ in range(k-1):
        b = a*a % n
        c = (b*(b-7)+14) % n
        a = a*((b*c-7) % n) % n
    return ((a+1)*(a*a-2)+1) % n == 0


def regression():
    for n, z, old in [(1651, 40, 77), (13201, 280, 125), (97, 31, 2)]:
        check(gate(n, 1, z) and joint(n, 1, old))
    check(1651 == 13*127 and 13201 == 43*307 and 97-1 == 96)
    check(13509*11403 % 14299 == 0 and 3913*4033 % 14299 != 0)
    for d in (5, 13):
        v = trace(997, d, 14299)
        b = trace(997, 65, 14299)
        check(b == 2 and (v-2) % 14299 != 0)
    check((trace(997, 5, 14299)-2)*(trace(997, 13, 14299)-2) % 14299 == 0)
    check(gate(13**2*41, 1, 3) is False)
    for n in (0, 1, 2, 3, 7, 49, 14299):
        check(not gate(n, 1, 1))
    check(not any(gate(97, k, z) for k, z in [(0, 31), (1, -1), (1, 97), (1, 0)]))
    # 不预设素性，穷举小奇环，核对降阶理想和向下投影。
    from math import gcd
    tested = 0
    for n in range(3, 501, 2):
        for a in range(n):
            for h in (3, 5, 7, 9, 15):
                if trace(a, h, n) != 2:
                    continue
                for d in range(1, h+1):
                    if h % d == 0:
                        t = trace(a, d, n)
                        check(gcd(t+2, n) == 1)
                        check(gcd(t-2, n) == gcd(trace(a*a-2, d, n)-2, n))
                        tested += 1
    print("降阶回归", tested)


def reuse(path):
    n, k, old, q, rows = json.loads(path.read_text())
    check((n, k, q) == (N, K, 4096))
    counts = []
    bits = 0
    for lo, hi in [(0, 2), (2, 4), (4, 8), (8, 12)]:
        c = rows[lo][0]
        check(all(cs == c for cs, _ in rows[lo:hi]))
        bits += sum(abs(x).bit_length() for x in c)
        a, b = q**lo, q**hi
        t, u, v, w, x = c
        check((M**4*t-M**3*u+M*M*v-M*w+x) % (n*n) == 0)
        check((M**3*u-2*M*M*v+3*M*w-4*x) % n == 0)
        check(abs(t)+a*abs(u)+a*a*(abs(v)+b*abs(w)+b*b*abs(x)) <= a*a*M*M)
        p = next((r for r in (2, 3, 5, 7, 11, 13) if all(value(c, j) % r for j in range(r))), 0)
        check(p or all(x > 0 for x in c))
        counts.append(p)
    print("合并后小模数，零表示正系数", counts, "系数位长", bits)
    return old


def emit(z, z21):
    Path("RaceTwistSample.lean").write_text(f"""import RaceTwistProof
namespace BitRace.OrbitEnd.Joint.SumGate.Twist.Sample
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def N := {N}
theorem witness : Twist.check ({z} : ZMod N) 23=0 := by decide +kernel
theorem certified : Nat.Prime N := by
  apply Twist.prime (A:=6) (B:=229) (r:=5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ witness (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · decide +kernel
theorem shortWitness : Twist.check ({z21} : ZMod N) 20=0 := by decide +kernel
theorem shortPrime : Nat.Prime N := by
  apply Twist.prime (A:=242121642) (B:=78547) (r:=5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ shortWitness (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · decide +kernel
#print axioms certified
#print axioms shortPrime
end BitRace.OrbitEnd.Joint.SumGate.Twist.Sample
""")


def main(path):
    m = (N+1)//(2*H)
    check(m == 6*M**2+229 and N+1 == 2*H*m)
    check(all((i*i-229**2-72*M) % 5 for i in range(5)))
    z = project(N, m)
    check(gate(N, K, z) and (-3*z*z-2-trace(-5, m, N)) % N == 0)
    print("直接投影", z, "实际位长", z.bit_length(), "循环", (m//2).bit_length()-1)
    # 下面的对照与回归均不参与上面的制证。
    old = reuse(path)
    check(z != old)
    x = pow(2, (N-1)//3, N)
    check((x*x+x+1) % N == 0)
    for s in range(3, 6):
        a = trace(s, 2*m, N)
        check(joint(N, K, x*a % N) == (s == 5))
        check(gate(N, K, div3((-(2*x+1)*a) % N, N)) == (s == 5))
    check(x*a % N == old)
    print("旧双标量位长", x.bit_length(), a.bit_length(), "旧单标量", old.bit_length())
    regression()
    r = 7**3
    a, b, l = 6*r**3, 229*r, M//r
    check(3*N == a*l**3+b*l-3 and l > 40*a*a+10*a*b)
    check(all((i*i*(i-b)-9*a) % 5 and (i*i-b*b-12*a*l) % 5 for i in range(5)))
    z21 = project(N, m*r)
    check(gate(N, 21, z21))
    print("缩阶", z21, z21.bit_length(), "循环", (m*r//2).bit_length()-1)
    emit(z, z21)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
