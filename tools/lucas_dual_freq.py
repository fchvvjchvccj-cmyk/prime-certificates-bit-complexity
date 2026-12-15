"""第四十三轮的局部投影、窗口读数与逐槽宽度对照。"""
from itertools import product
from math import prod
from random import Random
from sys import argv

from lucas_dual_math import Dual, center, small_product
from lucas_split_twist import fold


def projections(op, x):
    # 第一块取特征五上的二次因子，第二块保留特征七的整个代数。
    assert op.r % 4 == 1 and op.d % 2 and op.cyclic
    z = [a*pow(6, t, 35) % 35 for a, t in zip(x, op.shift)]
    return (tuple(sum(a*2**(k//2) for k, a in enumerate(z) if k % 2 == e) % 5
                  for e in range(2)), tuple(v % 7 for v in z))


def spectra():
    for r in (1, 5):
        j = 69*r-(2 if r > 1 else 0)
        op = Dual(j, r)
        p, b, m = op.p, op.b, op.m
        a, scale, two = 6**57, 6**12, op.split(2)
        old = None
        variants = set()
        plus = set()
        for t in range(35):
            # 平移量为 35m 的倍数，商的增量恰为 mt。
            off = t*m*scale//4
            delta = scale//8+off-off % (35*m)
            assert delta < 6**23
            x = [2*delta]*p
            x[0] += 2*a
            low = small_product(x, x, two, p, m, op.table)
            u, v = ([(l+(b-s)*(l & 1))//2 for l in op.lane(x, x, two, s)] for s in (1, -1))
            c = [center(i+k-l, m) for i, k, l in zip(u, v, low)]
            assert not any(c)
            sample = (projections(op, x), projections(op, u)[0], projections(op, v)[1],
                      tuple(c), tuple(z % m for z in x+u+v+low))
            if old is None:
                old = sample
            assert sample == old
            y = op.step(x, x, two, True)
            left, right = projections(op, y)
            variants.add(left)
            plus.add(right)
        assert len(variants) == 5 and len(plus) == 7
        print("同一局部输入", j, r, op.d, op.w, len(variants), len(plus), *op.report())


def windows():
    rng = Random(4306)
    # 直接枚举小窗口的低位进位和有符号减模商，两个份额均可用补码读。
    for j in (8, 98, 672):
        n = 6**(4*j)+6**(2*j)-1
        b = n.bit_length()
        k = b//11
        for _ in range(32):
            u, v = (rng.randrange(-2*n, 2*n) for _ in range(2))
            for i in range(1, b-k, max(1, b//137)):
                read = lambda x: (x >> i) % (1 << k)
                possible = {(read(u)+read(v)-read(q*n)+h) % (1 << k)
                            for q in range(-4, 4) for h in (-1, 0, 1)}
                assert read((u+v) % n) in possible and len(possible) <= 24
        print("分离定窗", b, k)
    # 混合基上的非局部加法读数。遍历全部原像，用精确分母核对字符拉回。
    for m in (5, 7):
        bases = (6, 1, 6, 6)
        hit = 0
        for digits in product(*(range(b) for b in bases)):
            u = sum(digits) % m
            v = (digits[0]-digits[2]+digits[3]) % m
            if not (u & 1) and v & 2:
                hit += 1
            for h, t in product(range(m), repeat=2):
                assert (h*u+t*v-sum(x*y for x, y in zip(
                    digits, (h+t, h, h-t, h+t)))) % m == 0
        assert 0 < hit <= 2**len(bases)*m**(len(bases)-2)*((m+1)//2)**2
        print("字符", m, prod(bases), hit)


def independent():
    # 独验从普通字段重新装入，不携带生成方的任何中间状态。全零也走同样的终检。
    from lucas_ray_math import dickson
    for u, v, r in ((8, 8, 1), (276, 290, 4), (286, 324, 5), (324, 343, 5)):
        h = 2**u*3**v
        n = h**4+h*h-1
        witness = dickson(-pow(13, -1, n) % n, h**3+h, n)
        for field in (witness, 0):
            op = Dual(u, r, v)
            x, two, three = map(op.split, (field, 2, 3))
            for _ in range(v-1):
                x = op.step(op.step(x, x, three), x, op.zero)
            for _ in range(u-1):
                x = op.step(x, x, two)
            z = op.normalize(x)
            assert z == dickson(field, h//6, n) and (z == 1) == (field == witness)
            print("重新独验", n.bit_length(), z == 1, *op.report(), flush=True)


def adaptive():
    independent()
    # 此处刻意显式恢复整数，作为备用路线的空间对照，不用于任何接续修正。
    rng = Random(4307)
    for j, r in ((8, 1), (44, 3), (101, 7), (211, 11)):
        op = Dual(j, r)
        p = op.p
        samples = [[rng.randrange(b) for b in op.bases] for _ in range(8)]
        samples.append([op.b//4]+[0]*(p-1))
        for ell in range(1, 7):
            m = 2**ell
            sizes, counts = [], []
            for ix, row in enumerate(samples):
                z = [0]*(2*p-1)
                for i in range(p):
                    for k in range(p):
                        z[i+k] += op.table[i][k]*row[i]*row[k]
                y = fold(z, p)
                y[0] -= 2
                assert op.read(y) == (op.read(row)**2-2) % op.n
                sizes.append(sum(abs(a).bit_length()+1 for a in y))
                counts.append(sum(abs(a)**4 >= op.b**m for a in y))
                samples[ix] = y
            assert counts[-1] == 1 and max(counts[:-1]) == p
            print("逐槽", j, p, m, min(counts[:-1]), min(sizes[:-1]), max(sizes[:-1]),
                  counts[-1], sizes[-1])


if __name__ == "__main__":
    {"spectra": spectra, "windows": windows, "adaptive": adaptive}[argv[1]]()
