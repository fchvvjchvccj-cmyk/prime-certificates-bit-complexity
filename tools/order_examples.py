"""Reproduce finite tests for the one-word construction, not VM time bounds."""
from __future__ import annotations

import json
import sys
from pathlib import Path

if __package__:
    from .order_sample import hit, profile, project, verify_known_q, widths
else:
    from order_sample import hit, profile, project, verify_known_q, widths


def proth(bits_above: int, skip: int = 0) -> tuple[int, int]:
    # q-1 = odd * 2^j with odd < 2^j. The exhibited base satisfies
    # a^((q-1)/2) = -1. Every prime divisor must equal 1 mod 2^j.
    for odd in range(1, 100000, 2):
        q = (odd << bits_above) + 1
        if any(q % d == 0 for d in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)):
            continue
        if pow(2, q-1, q) != 1:
            continue
        for a in range(2, 65):
            if pow(a, (q-1)//2, q) == q-1 and odd < (1 << bits_above):
                if not skip:
                    return q, a
                skip -= 1
                break
    raise RuntimeError("search cap reached")


def make_prime(bits: int, k: int) -> dict:
    args = widths(bits, k)
    j = args["min_order_exponent"]
    q, a = proth(j, int(k == 6 and bits == 320))
    u = ((1 << (bits-1)) - 1 + q - 1)//q
    u += u % 2
    for offset in range(0, 100000, 2):
        p = q*(u+offset)+1
        if p.bit_length() != bits:
            break
        if any(p % d == 0 for d in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)):
            continue
        if pow(2, p-1, p) != 1:
            continue
        word = (1 << args["random_bits"])//3
        base, y = project(p, q, k, word)
        if verify_known_q(p, q, y):
            return dict(bits=bits, k=k, p=p, q=q, proth_base=a, word=word, base=base, y=y)
    raise RuntimeError("search cap reached")


def verify_prime(case: dict) -> dict:
    p, q = case["p"], case["q"]
    k, a = case["k"], case["proth_base"]
    j = widths(case["bits"], k)["min_order_exponent"]
    if p.bit_length() != case["bits"] or not (2 < q < p and q % 2 == 1):
        raise ValueError("bad sizes")
    if (q-1) % (1 << j) or (q-1)//(1 << j) >= (1 << j):
        raise ValueError("invalid power-of-two part")
    if pow(a, (q-1)//2, q) != q-1:
        raise ValueError("invalid certificate for q")
    if project(p, q, k, case["word"]) != (case["base"], case["y"]):
        raise ValueError("wrong projection")
    if not verify_known_q(p, q, case["y"]):
        raise ValueError("invalid certificate for p")
    return profile(p, q, k)


def make_composite(q: int) -> dict:
    # Two separately verified factors congruent to 1 modulo q.
    factors = []
    for x in range(2, 50000, 2):
        d = q*x+1
        y = pow(2, x, d)
        if verify_known_q(d, q, y):
            factors.append((d,y))
            if len(factors) == 2:
                break
    (d, y), (e, z) = factors
    n = d * e
    fake = 1 + e * ((y-1)*pow(e, -1, d) % d)
    return dict(n=n, q=q, d=d, e=e, yd=y, ye=z, fake=fake)


def verify_composite(c: dict) -> None:
    n, q, d, e, fake = (c[key] for key in ("n", "q", "d", "e", "fake"))
    if not (verify_known_q(d, q, c["yd"]) and verify_known_q(e, q, c["ye"])):
        raise ValueError("invalid factors")
    if not (d*e == n and (q+1)**2 <= n < q**3 and d != e):
        raise ValueError("wrong composite construction")
    if not (1 < fake < n and pow(fake, q, n) == 1 and hit(q, (n-1)//q)):
        raise ValueError("missing order or discriminant witness")
    if verify_known_q(n, q, fake):
        raise ValueError("composite accepted")


def run(doc: dict) -> None:
    known = set()
    for c in doc["primes"]:
        info = verify_prime(c)
        known.add(c["q"])
        print(c["bits"], c["k"], info["random_bits"], c["q"].bit_length(),
              info["uniform_failure_bound"], info["conditional_F"])
    for c in doc["composites"]:
        if c["q"] not in known:
            raise ValueError("uncertified q")
        verify_composite(c)
        print("order passed and discriminant rejected", c["n"].bit_length(), "bits")


if __name__ == "__main__":
    file = Path(__file__).parent / "bit-race-replay" / "order-examples.json"
    if sys.argv[1:] == ["--generate"]:
        cases = [make_prime(b, k) for b in (256,320,512) for k in range(2,7)]
        cases.append(make_prime(2048, 6))
        bad = [make_composite(c["q"]) for c in cases if c["bits"] == 320]
        file.write_text(json.dumps(dict(primes=cases, composites=bad), indent=2)+"\n", encoding="utf8")
    run(json.loads(file.read_text(encoding="utf8")))
