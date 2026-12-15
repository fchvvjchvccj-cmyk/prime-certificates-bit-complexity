"""用显式指定的本机动态库批量重放 Lucas 判定链。"""

import ctypes as ct
from math import gcd
from pathlib import Path


class MontgomeryBatch:
    def __init__(self, plan, library):
        if not plan.verify([2, *(q for q, *_ in plan.tests)]):
            raise ValueError("无效计划")
        self.plan = plan
        self.size = (plan.modulus.bit_length() + 7) // 8
        self.mod = plan.modulus.to_bytes(self.size, "big")
        self.slots = sorted({plan.half, *(i for _, x, b, _ in plan.tests for i in (x, b))} - {0, 1})
        self.outputs = (ct.c_int * len(self.slots))(*self.slots)
        self.parents = (ct.c_int * (2 * len(plan.parents)))(*(i for p in plan.parents for i in p))
        self.call = ct.CDLL(str(Path(library).resolve(strict=True))).lucas_batch
        ip = ct.POINTER(ct.c_int)
        self.call.argtypes = [ct.c_char_p, ct.c_int, ct.c_char_p, ct.c_int, ip, ct.c_int,
                              ip, ct.c_int, ct.POINTER(ct.c_char), ct.c_int]
        self.call.restype = ct.c_int

    def residues(self, bases, threads=1):
        if not 1 <= threads <= 64:
            raise ValueError("线程数需在 1 至 64 之间")
        n, size, width = self.plan.modulus, self.size, len(self.slots)
        reduced = [a % n for a in bases]
        if not reduced:
            return []
        if max(size, len(reduced), len(self.plan.parents), width) >= 2 ** 31 - 2:
            raise OverflowError("超出本机接口的下标范围")
        packed = b"".join(x.to_bytes(size, "big") for x in reduced)
        out = ct.create_string_buffer(size * width * len(reduced))
        if not self.call(self.mod, size, packed, len(reduced), self.parents, len(self.plan.parents),
                         self.outputs, width, out, min(threads, len(reduced))):
            raise ArithmeticError("Montgomery 重放失败")
        rows = []
        for k, a in enumerate(reduced):
            values = {0: 1, 1: a}
            for i, slot in enumerate(self.slots):
                start = (k * width + i) * size
                values[slot] = int.from_bytes(out[start:start + size], "big")
            rows.append(values)
        return rows

    def check(self, bases, threads=1):
        n = self.plan.modulus
        return [v[self.plan.half] == n - 1 and all(
            gcd(v[i] - sign * v[b], n) == 1 for _, i, b, sign in self.plan.tests)
            for v in self.residues(bases, threads)]
