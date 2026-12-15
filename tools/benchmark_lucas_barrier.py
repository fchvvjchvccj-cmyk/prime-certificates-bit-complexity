"""对四进制拼接族逐例生成并核验素性证书，比较相同完整因子集上的实际指令。"""

import argparse
import json
import subprocess
from collections import Counter
from math import gcd, prod
from pathlib import Path

from .lucas_barrier import proth_plan, star_lengths, star_plan
from .lucas_stream import StreamPlan
from .test_lucas_flex import reference

# 由云端试探得到，三元组为 k、r、见证。每项都重新作确定性核验。
CASES = ((5, 5, 5), (7, 26, 10), (11, 17, 5), (13, 16, 7), (17, 29, 13),
         (19, 22, 5), (23, 89, 5), (31, 98, 5), (43, 61, 5), (61, 89, 5),
         (79, 89, 78), (101, 140, 11), (313, 400, 5), (701, 797, 5))


def _split(n):
    """只借助系统 factor 寻找候选因子。其输出的素性不作为证明依据。"""
    if n <= 1:
        return []
    parts = list(map(int, subprocess.check_output(["factor", str(n)], timeout=5).split()[1:]))
    if prod(parts) != n:
        raise ArithmeticError("因子乘积不符")
    return parts


def _pieces(k):
    """按 k-1 的约数拆开 2^(k-1)-1，跳过过大的块。"""
    chunks = {}
    factors = [2]
    for d in range(1, k):
        if (k-1) % d:
            continue
        v = ((1 << d)-1) // prod(x for t, x in chunks.items() if d % t == 0)
        chunks[d] = v
        if v.bit_length() <= 128:
            factors.extend(_split(v))
    factors.remove(3)
    return factors


def _prove(n, cert, parts=None):
    if n == 2 or str(n) in cert:
        return
    parts = _split(n-1) if parts is None else parts
    f = prod(parts)
    if f*f <= n or (n-1) % f:
        raise ArithmeticError("已分解部分不足")
    for q in sorted(set(parts)):
        _prove(q, cert)
    for a in range(2, 512):
        if reference(n-1, set(parts), a):
            cert[str(n)] = [a, parts]
            return
    raise ArithmeticError("未找到辅助证书见证")


def verify_aux(n, cert):
    """递归核验。每个素因子对应的完整素数幂整除任意模素因子下的见证阶。"""
    verified = {2}

    def verify(p):
        if p in verified:
            return True
        if p <= 2 or p % 2 == 0 or str(p) not in cert:
            return False
        a, parts = cert[str(p)]
        f = prod(parts)
        if f <= 0 or (p-1) % f or f*f <= p or pow(a, p-1, p) != 1:
            return False
        for q in set(parts):
            if not 2 <= q < p or not verify(q) or gcd(pow(a, (p-1)//q, p)-1, p) != 1:
                return False
        verified.add(p)
        return True

    return verify(n)


def measure(k, r, a, lib, cert):
    p = ((1 << k)+1)//3
    n = ((3*p) << (r+1))+1
    qs = [2, 3, p]
    if not verify_aux(p, cert) or n-1 != (3*p << (r+1)) or not reference(n-1, qs, a):
        raise ArithmeticError("完整分解或见证未通过核验")
    star = star_plan(r, k)
    half = proth_plan(r, k)
    if not star.verify(qs) or not star.check(a) or not half.check(a):
        raise ArithmeticError("拼接或半指数计划核验失败")
    row = dict(k=k, r=r, witness=a, bits=n.bit_length(), star=star.counts,
               lengths=star_lengths(k//2), half=half.counts)
    bases = [a, a+1, -1, 0, 1, 2, 7, n+3]
    expected = [reference(n-1, qs, b) for b in bases]
    for mode in ("fast", "compact"):
        for flag in (False, True):
            batch = StreamPlan(n-1, qs, lib, compact=mode == "compact", use_star=flag)
            if not batch.export().verify(qs) or batch.check(bases) != expected:
                raise ArithmeticError("原生检查与独立判据不符")
            if batch.residues(bases) != [[pow(b, e, n) for e in batch.expected] for b in bases]:
                raise ArithmeticError("槽位输出与独立模幂不符")
            row[mode + ("_new" if flag else "_old")] = batch.counts
    return row


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--library", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True, parents=True)
    rows = []
    for k, r, a in CASES:
        dest = args.output / f"{k}.json"
        if dest.exists():
            cert = json.loads(dest.read_text(encoding="utf-8"))["aux"]
        else:
            cert = {}
            _prove(((1 << k)+1)//3, cert, _pieces(k))
        row = measure(k, r, a, args.library, cert)
        data = dict(row=row, aux=cert)
        if dest.exists():
            if json.loads(dest.read_text(encoding="utf-8")) != json.loads(json.dumps(data)):
                raise ArithmeticError("已有记录与当前代码不同，请另选输出目录")
        else:
            tmp = dest.with_suffix(".tmp")
            tmp.write_text(json.dumps(data), encoding="utf-8")
            tmp.replace(dest)
        rows.append(row)
        print(k, row["bits"], row["compact_old"], row["compact_new"], flush=True)
    for mode in ("fast", "compact"):
        old, new = mode+"_old", mode+"_new"
        delta = Counter()
        for row in rows:
            d = sum(row[old])-sum(row[new])
            delta["缩短" if d > 0 else "持平" if d == 0 else "增加"] += 1
        for key in (old, new):
            s, t = (sum(row[key][i] for row in rows) for i in range(2))
            print(key, s, t, s+t)
        print(mode, dict(delta))


if __name__ == "__main__":
    main()
