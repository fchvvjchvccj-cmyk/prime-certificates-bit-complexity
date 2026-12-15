"""按三轨物理列打包每个逻辑窗口，核对正反向读写、缩放、分流和时钟。"""

import random
import unittest
from unittest.mock import patch

from . import lucas_sweep as sweep
from .test_lucas_resident import frame


def split_cell(word, h):
    k = (len(word)-1)//(3*h)
    size = k*h
    parts = [word[i:i+size] for i in range(0, 3*size, size)]
    return "".join("1"+"".join(p[j-k:j] for p in parts)+word[-1]
                   for j in range(size, 0, -k))[1:]


def combine_cell(cell, k, h):
    width = 3*k+2
    cells = "1"+cell
    mark = cells[-1]
    parts = ["", "", ""]
    for i in range(0, width*h, width):
        if cells[i] != "1" or cells[i+width-1] != mark:
            raise ValueError("内部标记或重复的热点位不同")
        for j in range(3):
            parts[j] = cells[i+1+j*k:i+1+(j+1)*k]+parts[j]
    return "".join(parts)+mark


def physical(k, h, count, n, x, length, pair):
    """在原扫描器每一趟的边界检查栈帧，将读写空间换成带标志的实际窗口。"""
    original = sweep._pass
    body = count*((3*k+2)*h)
    logical = count*(3*k*h+2)
    seen = 0

    def expand(stack):
        tail = stack[:-logical]
        words = "".join(reversed(stack[-logical:]))
        step = 3*k*h+2
        return tail + list(reversed("".join(
            "1"+split_cell(words[i+1:i+step], h) for i in range(0, logical, step))))

    def collapse(stack):
        tail = stack[:-body]
        words = "".join(reversed(stack[-body:]))
        step = (3*k+2)*h
        return tail + list(reversed("".join(
            "1"+combine_cell(words[i+1:i+step], k, h) for i in range(0, body, step))))

    def grouped(src, dst, width, transform, reverse, trace):
        nonlocal seen
        if width != 3*k*h+1:
            raise AssertionError("逻辑列宽错误")
        if not reverse:
            src[:] = expand(src)
            if seen == 0 and src[-body-1:] != list(reversed(frame(k, h*count, x, n))):
                raise AssertionError("初始标准帧并非原位")
        def lift(word):
            logical_word = combine_cell(word, k, h)
            return split_cell(transform(logical_word), h)
        original(src, dst, (3*k+2)*h-1, lift, reverse, trace)
        if reverse:
            dst[:] = collapse(dst)
            seen += 1

    with patch.object(sweep, "_pass", grouped):
        z, paid = sweep.replay(x, n, k*h, count, length, bridge=pair)
    return z, paid, seen


class TileTests(unittest.TestCase):
    def check(self, k, h, count, n, x, length, pair):
        radix = 1 << (k*h*count)
        expected = radix*pow(x*pow(radix, -1, n), 1 << length, n) % n
        ref, _ = sweep.replay(x, n, k, count*h, length)
        z, paid, trips = physical(k, h, count, n, x, length, pair)
        self.assertEqual(z, ref)
        self.assertEqual(z % n, expected)
        self.assertLess(z, 2*n)
        self.assertEqual(trips, (count*length+1)//2 if pair else count*length)
        side = trips*((3*k+2)*h*count+1)
        self.assertEqual(paid, sweep.Trace(side, side, side+length, side))

    def test_windows(self):
        rng = random.Random(2424)
        for k in (2, 5, 13):
            for h in (1, 2, 3, 4):
                for count in (1, 2, 3, 6):
                    n = rng.randrange(1, (1 << (k*h*count-2))+1, 2)
                    for x in (0, n, 2*n-1, rng.randrange(2*n)):
                        for pair in (False, True) if count > 1 else (False,):
                            self.check(k, h, count, n, x, 3, pair)

    def test_dispatch(self):
        for cols in range(1, 20):
            k = 5
            n = (1 << (k*cols-2))-1
            for length in (1, 2, 5):
                h = 3 if cols % 3 == 0 else 1
                pair = h == 1 and cols != 1
                self.check(k, h, cols//h, n, n+3, length, pair)
                left, right = list("010")+list(reversed(frame(k, cols, n+3, n))), list("011")
                before = left.copy()
                tape = list("1010"+"0"+"1"*(length-1))
                right.append("0")
                while tape.pop() == "1":
                    right.append("1")
                self.assertEqual(tape, list("1010"))
                saved = right.copy()
                t = sweep.Trace()
                residue = 0
                def count(word):
                    nonlocal residue
                    residue = (residue+1) % 3
                    return word
                sweep._pass(left, right, 3*k+1, count, False, t)
                sweep._pass(right, left, 3*k+1, lambda s: s, True, t)
                self.assertEqual((left, right, residue), (before, saved, cols % 3))
                self.assertEqual(t.total, (12*k+8)*cols+4)

    def test_large(self):
        n = (1 << 131072)-1
        self.check(16384, 3, 3, n, 2*n-1, 2, False)
        self.check(16384, 2, 5, n, 2*n-1, 3, True)

    def test_budget(self):
        cap = 16*131072**2//25
        for length, remaining in ((2070, 4447439), (2071, -861208)):
            price = 2*length+(3*length+1)*1769548+length
            self.assertEqual(cap-price, remaining)
