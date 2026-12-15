"""Fixed slot count, block-major multiplication, one repack and a common vote.

The Python oracle mirrors logical digit transitions. Only the Lean Runs lemmas
justify bit-stack clocks. Inputs are already on the aligned sheet.
"""
from dataclasses import dataclass
from .projective_race import comparison, width
from .wide_slot import compare


def sweep(h, k, columns):
    if min(h, k, columns) < 1:
        raise ValueError("positive dimensions required")
    return 4 * (h * (3 * k + 1) + k + 3) * columns + 4


@dataclass(frozen=True)
class Result:
    slots: tuple
    after: tuple
    equal: bool
    product_steps: int
    layout_steps: int
    reduction_steps: int
    decision_steps: int

    @property
    def steps(self):
        return self.product_steps + self.layout_steps + self.reduction_steps + self.decision_steps


def run(k, columns, rounds, n, x, y, ref=0):
    """Admit only the proved domain. The host-side checks are not a decoder."""
    h = len(x)
    c = sweep(h, k, columns)
    if len(y) != h or not 0 <= ref < h or not 0 < rounds < columns:
        raise ValueError("bad vector, reference or marker")
    base, capacity = 1 << k, 1 << (k * columns)
    if (min(x) < 0 or max(x) >= base**rounds or min(y) < 0 or max(y) >= capacity
            or not 0 < n < capacity or n % 2 == 0):
        raise ValueError("invalid input digits or modulus")

    # A shifted multiplier can lose high digits even when the visible
    # final carry is zero. Reject such out-of-contract products up front.
    if any(sum(x[i] * y[(j-i) % h] for i in range(h)) >= capacity for j in range(h)):
        raise ValueError("untruncated product does not fit")

    def digits(values, i):
        return tuple((a >> (k * i)) & (base - 1) for a in values)

    zero = (0,) * h
    rows = [(digits(x, i), digits(y, i), zero, (n >> (k * i)) & (base - 1),
             i == 0, i == columns - rounds) for i in range(columns)]
    done = 0
    while True:
        done += 1
        if done > columns:
            raise ArithmeticError("no end marker")
        chosen = carry = previous = zero
        select = end = False
        out = []
        for xv, yv, tv, digit, m, r in rows:
            if m:
                chosen = xv
            sums = tuple(carry[j] + tv[j] + sum(chosen[i] * yv[(j-i) % h] for i in range(h))
                         for j in range(h))
            carry = tuple(v // base for v in sums)
            if max(carry) >= h * base:
                raise ArithmeticError("carry outside the finite control")
            out.append((xv, previous, tuple(v % base for v in sums), digit, select, end))
            previous, select, end = yv, m, r
        if any(carry):
            raise ValueError("convolution exceeds slot capacity")
        rows = out
        if end:
            break

    # The fan-out uses only data from this column. Reconstructing the input
    # of each independent comparison is just the oracle's projection lemma.
    lanes = [tuple((tv[i], tv[ref], d, mark) for i in range(h))
             for _, _, tv, d, mark, _ in rows]

    def read(i, col, radix=base):
        return sum(line[i][col] * radix**j for j, line in enumerate(lanes))

    slots = tuple(read(i, 0) for i in range(h))
    steps = columns - done
    after = []
    for i in range(h):
        ref_value, modulus, marker = read(i, 1), read(i, 2), read(i, 3, 2)
        if (ref_value, modulus, marker) != (slots[ref], n, 1 << rounds) or done != rounds:
            raise ArithmeticError("layout or end marker corrupted")
        result = compare(k, columns, steps, modulus, slots[i], ref_value)
        if (result.second, result.modulus, result.mark, result.rounds) != (ref_value, n, 0, steps):
            raise ArithmeticError("comparison lost its frame")
        after.append(result)
    return Result(slots, tuple(r.first for r in after), all(r.equal for r in after),
                  done * c, c, steps * c, c)


def example(h, d, b=131072, k=16384):
    """Priced call using the smallest positive factor degree and R=floor(b/k)."""
    i, j, a, z, columns, _, _ = comparison(h, d, b, k, minimum=True)
    w = width(h, a, z)
    rounds = b // k
    if not (b < w <= k * columns and a + 2 <= k * rounds and 0 < rounds < columns):
        raise ValueError("projective hypothesis not met")
    c = sweep(h, k, columns)
    return dict(h=h, degrees=(i, j), width=w, columns=columns, rounds=rounds,
                product=rounds*c, repack=c, cancellation=(columns-rounds)*c, vote=c,
                total=(columns+2)*c)


if __name__ == "__main__":
    for h, d in [(13, 1), (17, 1), (17, 4), (19, 1), (19, 2)]:
        print(example(h, d))
