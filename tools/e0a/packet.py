"""E0a 整数排除包的参考生成器和独立核验器。只作为数学试验，不折算机器计时。"""

from dataclasses import dataclass
from decimal import Decimal, localcontext
from math import comb, gcd
from typing import Callable


@dataclass(frozen=True)
class Piece:
    """按次数递增保存有符号系数，正负部分别还原为两个盒内向量。"""

    poly: tuple[int, ...]
    cuts: tuple[int, ...]


@dataclass
class Stats:
    swaps: int = 0
    reductions: int = 0
    layers: int = 0
    max_active: int = 0
    endpoints: int = 0


def scale(k: int, n: int) -> int:
    return (n.bit_length() + 4 * k - 1) // (4 * k)


def height(k: int, z: int, i: int) -> int:
    return z * ((k + 2 + i) ** 2 - 1)


def evaluate(poly: tuple[int, ...], x: int) -> int:
    result = 0
    for coeff in reversed(poly):
        result = result * x + coeff
    return result


def shifted(poly: tuple[int, ...], x: int, j: int) -> int:
    return sum(comb(m, j) * poly[m] * x ** (m - j) for m in range(j, len(poly)))


def differences(poly: tuple[int, ...]) -> list[tuple[int, ...]]:
    """依次计算所有非零前向差分，保留原多项式。"""
    result = []
    while any(poly):
        result.append(poly)
        poly = tuple(shifted(poly, 1, j) - poly[j] for j in range(len(poly) - 1))
    return result


def exact_order(n: int, f: int, y: int, factors: tuple[int, ...]) -> bool:
    """核验本实验用的阶，素因子用试除或可复核的 Proth 见证。"""
    if n < 2 or f < 1 or not (0 < y < n) or pow(y, f, n) != 1:
        return False
    left = f
    for q in factors:
        if q < 2 or left % q or not certified_prime(q):
            return False
        while left % q == 0:
            left //= q
        if gcd(n, pow(y, f // q, n) - 1) != 1:
            return False
    return left == 1


def certified_prime(n: int) -> bool:
    """不完备的试验输入认证。超过试除门槛时只在有确定的二幂阶证明时返回真。"""
    if n < 2:
        return False
    if n < 1 << 20:
        d = 2
        while d * d <= n:
            if n % d == 0:
                return False
            d += 1
        return True
    if n % 2 == 0:
        return False
    power = (n - 1) & -(n - 1)
    return power * power > n and any(pow(a, (n - 1) // 2, n) == n - 1 for a in range(2, 64))


def verify_piece(k: int, n: int, f: int, u: int, i: int, piece: Piece) -> bool:
    """直接检验整除和断点条件，不调用格基约化、格细分或任何概率子程序。"""
    z, t, degree = scale(k, n), k + 2 + i, 4 * k - 1
    poly, cuts = piece.poly, piece.cuts
    if len(poly) != degree + 1 or not any(poly):
        return False
    if any(abs(c) >= 1 << (height(k, z, i) - z * (i + 1) * j) for j, c in enumerate(poly)):
        return False
    if any(shifted(poly, u, j) % n ** (t - j) for j in range(t)):
        return False
    lo = 1 << (z * i)
    hi = (1 << (z * (i + 1))) - 1
    if not 2 <= len(cuts) <= degree * (degree + 1) // 2 + 2:
        return False
    if cuts[0] != lo or cuts[-1] != hi or any(a >= b for a, b in zip(cuts, cuts[1:])):
        return False
    diffs = differences(poly)
    for x in cuts:
        if evaluate(poly, x) == 0 and f * x + 1 < n and n % (f * x + 1) == 0:
            return False
    for a, b in zip(cuts, cuts[1:]):
        if b <= a + 1:
            continue
        for j, q in enumerate(diffs):
            left = evaluate(q, a + 1)
            right = evaluate(q, b - 1)
            if (left < 0 < right or right < 0 < left) or (j == 0 and (not left or not right)):
                return False
    return True


def verify(k: int, n: int, f: int, y: int, factors: tuple[int, ...], packet: tuple[Piece, ...]) -> bool:
    """只对显式整数对象作实验核验。代码中不解析不可信的任意长度字节流。"""
    if k < 2 or n < 2 or f < 1 or len(packet) != k - 2:
        return False
    z = scale(k, n)
    if (1 << z) <= 4 * k or f < (1 << (z * (k + 2))) or (n - 1) % f:
        return False
    if not exact_order(n, f, y, factors):
        return False
    return all(verify_piece(k, n, f, (n - 1) // f, i, piece) for i, piece in enumerate(packet))


def zoom(poly: tuple[int, ...], base: int, v: int) -> tuple[int, ...]:
    """固定线性转移，恰好等于 base^D * P((v+X)/base)。"""
    degree = len(poly) - 1
    return tuple(
        sum(comb(m, j) * base ** (degree - m) * v ** (m - j) * poly[m]
            for m in range(j, degree + 1))
        for j in range(degree + 1)
    )


def sign(value: int) -> int:
    return (value > 0) - (value < 0)


def chart(poly: tuple[int, ...], lo: int, hi: int, block: int, stats: Stats) -> tuple[int, ...]:
    """精确整数细分。控制表取小块作试验，代码不试图分配极大固定状态表。"""
    if not any(poly) or not 0 <= lo <= hi or block <= 0:
        raise ValueError("断点参数无效")
    degree = len(poly) - 1
    levels = max(1, (hi.bit_length() + block - 1) // block)
    base = 1 << block
    initial = [tuple(c << (block * levels * j) for j, c in enumerate(q))
               for q in differences(poly)]
    live = [(0, initial)]
    cuts = {lo, hi}
    for remaining in reversed(range(levels)):
        stats.layers += 1
        more = []
        for slot, rows in live:
            # 本机试验逐个端点求值。固定块宽时，可用同一趟扫描在控制器中并列求符号。
            signs = [tuple(sign(evaluate(tuple(c << (block * (len(q) - 1 - j))
                                                for j, c in enumerate(q)), v))
                           for q in rows) for v in range(base + 1)]
            stats.endpoints += len(signs)
            for v, (left, right) in enumerate(zip(signs, signs[1:])):
                child = base * slot + v
                if remaining == 0:
                    if lo <= child <= hi and any(a == 0 or a * b < 0 for a, b in zip(left, right)):
                        cuts.add(child)
                elif any(a * b <= 0 for a, b in zip(left, right)):
                    more.append((child, [zoom(q, base, v) for q in rows]))
        live = more
        stats.max_active = max(stats.max_active, len(live))
        if len(live) > degree * (degree + 1):
            raise ArithmeticError("超过活跃区间界")
    if len(cuts) > degree * (degree + 1) // 2 + 2:
        raise ArithmeticError("超过断点界")
    return tuple(sorted(cuts))


def lattice(k: int, n: int, u: int, i: int) -> list[list[int]]:
    """带权三角基的第 j 行为 n^max(t-j,0) (X-u)^j，列乘对应的区间权。"""
    length, t, stride = 4 * k, k + 2 + i, scale(k, n) * (i + 1)
    rows = []
    for j in range(length):
        row = [(n ** max(t - j, 0) * comb(j, m) * (-u) ** (j - m)) << (stride * m)
               if m <= j else 0 for m in range(length)]
        # 先对三角基做精确整行消减，以免把很大的初值交给浮点近似。
        for m in reversed(range(j)):
            weight = rows[m][m]
            r = (row[m] + weight // 2) // weight
            if r:
                for l in range(m + 1):
                    row[l] -= r * rows[m][l]
        rows.append(row)
    return rows


def reduce_basis(rows: list[list[int]], limit: int, precision: int,
                 stats: Stats, max_swaps: int = 500000) -> list[int]:
    """浮点 Gram–Schmidt 只决定整数行操作。精度不足可以失败，绝不据此接受。"""
    size = len(rows)
    with localcontext() as ctx:
        ctx.prec, ctx.Emax, ctx.Emin = precision, 9999999, -9999999
        # 下三角基的正交方向起初就是坐标轴。
        mu = [[Decimal(row[j]) / Decimal(rows[j][j]) for j in range(i)] for i, row in enumerate(rows)]
        norm = [Decimal(row[j]) ** 2 for j, row in enumerate(rows)]
        half, delta = Decimal("0.5"), Decimal("0.28")
        k = 1
        start = stats.swaps
        def reduce_pair(k: int, j: int) -> None:
            f = mu[k][j]
            if abs(f) <= half:
                return
            r = int(f.to_integral_value())
            stats.reductions += 1
            rows[k] = [a - r * b for a, b in zip(rows[k], rows[j])]
            mu[k][j] -= r
            for l in range(j):
                mu[k][l] -= r * mu[j][l]

        while k < size:
            # 先做相邻消减，只在无需交换时才把更早各行消减完。
            reduce_pair(k, k - 1)
            f = mu[k][k - 1]
            total = norm[k] + f * f * norm[k - 1]
            if total >= delta * norm[k - 1]:
                for j in reversed(range(k - 1)):
                    reduce_pair(k, j)
                if all(abs(c) < limit for c in rows[k]):
                    return rows[k]
                k += 1
                continue
            stats.swaps += 1
            if stats.swaps - start > max_swaps or total <= 0:
                raise ArithmeticError("达到约化试验上限或精度不足")
            ratio = norm[k - 1] / total
            mu[k][k - 1] = f * ratio
            norm[k], norm[k - 1] = norm[k] * ratio, total
            rows[k], rows[k - 1] = rows[k - 1], rows[k]
            mu[k][:k - 1], mu[k - 1] = mu[k - 1], mu[k][:k - 1]
            for j in range(k + 1, size):
                old = mu[j][k]
                mu[j][k] = mu[j][k - 1] - f * old
                mu[j][k - 1] = old + mu[k][k - 1] * mu[j][k]
            k = max(1, k - 1)
        if all(abs(c) < limit for c in rows[0]):
            return rows[0]
    raise ArithmeticError("未在给定精度下产生足够短的向量")


def generate(k: int, n: int, f: int, stats: Stats, *, block: int = 2,
             precision: int | None = None,
             checkpoint: Callable[[int, Piece], None] | None = None,
             saved: tuple[Piece, ...] = ()) -> tuple[Piece, ...]:
    if k < 2 or f <= 0 or (n - 1) % f:
        raise ValueError("无效的候选分解")
    u, z = (n - 1) // f, scale(k, n)
    digits = precision or 60 + ((2 * k + 2) * n.bit_length()) // 3
    packet = list(saved)
    for i in range(len(packet), k - 2):
        stride = z * (i + 1)
        try:
            vec = reduce_basis(lattice(k, n, u, i), 1 << height(k, z, i), digits, stats)
        except ArithmeticError as exc:
            raise ArithmeticError(f"第 {i} 段，精度 {digits}，累计交换 {stats.swaps}") from exc
        poly = tuple(v >> (stride * j) for j, v in enumerate(vec))
        if any(v != poly[j] << (stride * j) for j, v in enumerate(vec)):
            raise ArithmeticError("非整数列")
        if not any(poly) or any(shifted(poly, u, j) % n ** (k + 2 + i - j) for j in range(k + 2 + i)):
            raise ArithmeticError("未能验证所生成的向量")
        cuts = chart(poly, 1 << (z * i), (1 << stride) - 1, block, stats)
        packet.append(Piece(poly, cuts))
        if checkpoint is not None:
            checkpoint(i, packet[-1])
    return tuple(packet)
