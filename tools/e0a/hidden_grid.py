"""两层格的云端实验。候选向量来自 FLINT，所有捕获条件及根表另用整数核对。"""
import json
from time import monotonic
from math import comb, gcd, prod
from pathlib import Path
from sys import argv
from flint import fmpz_mat, fmpz_poly
from cubic_lattice import roots, taylor, exact


def base(n, F, C, t, k, h=24):
    scale = [n**max(0, k-i) for i in range(h+1)]
    mod = [F**(h-i)*C**max(0, t-i) for i in range(h+1)]
    rows = []
    for j in range(h+1):
        a = [0]*(h+1)
        a[j] = mod[j]
        for i in range(j-1, -1, -1):
            r = sum(a[l]*scale[l]*comb(l, i) for l in range(i+1, j+1))
            a[i] = (-r*pow(scale[i], -1, mod[i])+mod[i]//2) % mod[i]-mod[i]//2
        rows.append(a)
    return rows, scale, mod


def problem(n, C, F, H, layer):
    if layer == 1:
        return C, H, 1, 0, 7
    return n, F, C, 7, 12


def weights(U, V, k):
    return [V**max(0, k-i)*U**max(0, i-k) for i in range(25)]


def run(n, C, F, H, layer, prefix, only=None):
    N, A, E, t, k = problem(n, C, F, H, layer)
    data, scale, mod = base(N, A, E, t, k)
    b = N.bit_length()
    h = (b+255)//256
    known = Path("checkpoints") / prefix
    known.mkdir(exist_ok=True)
    hits = set()
    queried = reused = skipped = 0
    prior, cache = [], {}
    seen = 0
    for j in reversed(range(256)):
        L = 1 << (j*h)
        if L >= 1 << b or (layer == 1 and L**10 > C**3):
            continue
        U, V = L << h, 1 << (b-j*h)
        w = weights(U, V, k)
        rhs = A**600*(C**105 if layer == 2 else 1)
        assert 25**25*2**300*(prod(w)*E**(t*(t+1)//2))**2 < rhs
        if only is not None and j != only:
            continue
        # 由整除与大小下界直接排除窗口，精确比较十分次幂。
        if only is None and ((layer == 1 and U <= H+1) or
                             (layer == 2 and min((U-1)**10, (V+1)**10) <= F**10*C**3)):
            skipped += 1
            continue
        tmp = known / f"layer{layer}-{j}.json"
        def good(v):
            height = sum(abs(x)*u for x, u in zip(v, w))
            return 0 < height and (height < H**24 if layer == 1 else height**10 < F**240*C**21)
        if tmp.exists():
            a = json.loads(tmp.read_text())
        elif any(good(v) for v in prior):
            a = next(v for v in prior if good(v))
            reused += 1
        else:
            st = monotonic()
            mat = fmpz_mat([[v*u for v, u in zip(row, w)] for row in data])
            red = mat.lll(delta=0.76, eta=0.501, gram='approx')
            data = [[exact(int(red[i, l]), w[l]) for l in range(25)] for i in range(25)]
            a = data[0]
            print(layer, j, "LLL", round(monotonic()-st, 3), flush=True)
        assert good(a)
        p = [x*y for x, y in zip(a, scale)]
        assert all(taylor(p, 1, i) % mod[i] == 0 for i in range(25))
        if tuple(p) not in cache:
            rr, peak = roots(p, b)
            ref = sorted(int(x) for x, _ in fmpz_poly(p).roots() if 0 <= x < 1 << b)
            assert sorted(rr) == ref
            cache[tuple(p)] = rr
        rr = cache[tuple(p)]
        seen += len(rr)
        for x in rr:
            if L <= x < U and 1 < x < N and N % x == 0 and x % A == 1:
                if (layer == 1 and x**10 <= C**3) or (layer == 2 and gcd((x-1)//F, C)**10 > C**3):
                    hits.add(x)
        if not tmp.exists():
            tmp.write_text(json.dumps(a))
        queried += 1
        prior.append(a)
    print("layer", layer, "checked", queried, "distinct", len(cache), "roots", seen, "reuse", reused, "skip", skipped, "hits", sorted(hits))
    return hits


if __name__ == "__main__":
    n, C, F, H = map(int, Path("checkpoints/hidden-public.txt").read_text().split())
    assert n+1 == F*C and C % 2 and C % 3 and C >= 2**768
    assert C <= F**4 < 16*C and C**2 <= H**9 < 3**9*C**2
    for i in ([int(argv[1])] if len(argv) > 1 else [1, 2]):
        assert not run(n, C, F, H, i, "hidden-25", int(argv[2]) if len(argv)>2 else None)
