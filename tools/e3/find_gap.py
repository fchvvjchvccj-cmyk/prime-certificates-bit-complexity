"""搜寻同一个素模数下四个数都不是平方的等差类。"""
from math import gcd, isqrt, lcm

x = 3**16
for q in range(5, 2000):
    if any(q % i == 0 for i in range(2, isqrt(q)+1)) or (x-1) % q == 0:
        continue
    residues = {i*i % q for i in range(q)}
    m = lcm(16, q-1)
    for r in range(17, m, 16):
        if gcd(r, m) != 1:
            continue
        n = (pow(x, r, q)-1)*pow(x-1, -1, q) % q
        vals = [n] + [(c*n+1) % q for c in (6560, 255, 1679615)]
        if not residues.intersection(vals):
            print(q, m, r, n, vals)
            raise SystemExit(0)
raise RuntimeError("没有命中")
