"""Exact integer worksheet and a small-input emulator for the raw stack loader.

Stacks are top first. The emulator chooses one direct binary encoding for
the fixed-width columns. The Lean proof quantifies over any two bijections.
"""
from __future__ import annotations

import argparse
from collections import deque
import json

if __package__:
    from .marked_order import profile
else:
    from marked_order import profile


def charges(b: int, j: int, k: int) -> dict:
    if min(b,j) < 0 or k <= 0:
        raise ValueError("invalid widths")
    m = 5*k+1
    n = (b+k+1)//k
    sweep = 4*(m+1)*n+4
    pack = 5*b+8+n*(m+1)
    feed = j+1+(j//k+1)*sweep
    turn = 2*(m+1)*n+2
    return dict(limbs=n, word_bits=j, pack=pack, word=feed, turn=turn,
                loading=pack+feed+turn)


def whole(b: int, k: int = 16384) -> dict:
    row = profile(b,k)
    row.update(charges(b,row["physical_bits"],k))
    row["through_guard"] = row["loading"]+row["generation_fixed"]+row["unrolled_guard_clock"]
    if 64*row["through_guard"] > b*b:
        raise ArithmeticError("joint bound failed")
    return row


def high(n: int) -> list[int]:
    return [int(bit) for bit in format(n,"b")] if n else []


def emulate(modulus: int, x: int, k: int) -> tuple[int,int,int,int]:
    """Return modulus, accumulator, resident base, and charged instructions."""
    if not 0 <= x <= modulus or k < 1:
        raise ValueError("expected 0 <= x <= modulus and a positive block width")
    a,b = deque(high(modulus)),deque(high(x))
    radix = 1 << k
    width = 5*k+1
    def bits(num, length):
        return [(num >> j) & 1 for j in range(length)]
    def value(ds):
        return sum(bit << i for i,bit in enumerate(ds))
    def put(q,v):
        nonlocal steps
        q.appendleft(v)
        steps += 1
    def pop(q):
        nonlocal steps
        steps += 1
        return q.popleft() if q else None
    def push(q, col):
        for v in col:
            put(q,v)
        put(q,1)
    def read(q):
        return [pop(q) for _ in range(width)]
    steps = 0
    for v in (0,0,1):
        put(b,v)
    while (v := pop(a)) is not None:
        put(b,v)
        put(b,1)
    put(a,0)
    # Incoming values are low first. Zero extension produces the final
    # extra block even when the dummy bit completed a whole block.
    while True:
        buf = []
        while len(buf) < k and pop(b):
            buf.append(pop(b))
        push(a,bits(value(buf) << (2*k),width))
        if len(buf) < k:
            break
    while True:
        j,carry = 0,0
        while j < k and (v := pop(b)) is not None:
            carry = 2*carry+v
            j += 1
        put(b,0)
        while pop(a):
            push(b,read(a))
        put(a,0)
        while pop(b):
            col = read(b)
            raw = value(col[4*k+1:])
            carry,w = divmod((raw << j)+carry,radix)
            col[3*k:4*k] = bits(w,k)
            col[4*k+1:] = bits(w,k)
            push(a,col)
        if carry:
            raise ArithmeticError("word did not fit")
        if j < k:
            break
    put(b,0)
    while pop(a):
        push(b,read(a))
    # Decode the final stack without charging any additional operation.
    ns,ts,xs = [],[],[]
    while b.popleft():
        col = [b.popleft() for _ in range(width)]
        if any(col[:2*k]) or col[4*k]:
            raise ArithmeticError("work track not blank")
        ns.extend(col[2*k:3*k])
        ts.extend(col[3*k:4*k])
        xs.extend(col[4*k+1:])
    if b or a:
        raise ArithmeticError("trailing data")
    return value(ns),value(ts),value(xs),steps


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits",type=int,default=131072)
    parser.add_argument("--block",type=int,default=16384)
    args = parser.parse_args()
    print(json.dumps(whole(args.bits,args.block),indent=2))
