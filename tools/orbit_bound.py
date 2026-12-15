"""Arithmetic filters from BitRace.OrbitBound. No timing is inferred from a Python run."""
from math import gcd, lcm

from .orbit_race import orbit, period
from .character_race import totient


def joint_exponent(indices=()):
    """Include all scalar leaf AND alignment indices. Pure sign rows cost no extra factor."""
    result = 2
    for i in indices:
        if type(i) is not int or i <= 0:
            raise ValueError("positive subgroup index required")
        result = lcm(result, i)
    return result


def local_index(n, h):
    if h < 2 or gcd(n, h) != 1:
        raise ValueError("expected a unit modulo h > 1")
    return totient(h) // period(n, h)


def covers(n, h, e):
    """Small-model check only. Include all odd lifts, also for odd h."""
    if h < 2 or gcd(n, h) != 1 or e <= 0:
        return False
    classes = set(orbit(n, h))
    return all(pow(x, e, h) in classes for x in range(1, 2*h, 2) if gcd(x, h) == 1)


def gate(b, e):
    """Assumes a valid Limited network and the End property, as in Lower.barrier."""
    return b >= 131072 and e > 0 and e % 2 == 0 and 20*b.bit_length()*e <= b


def lower_bits(b, e, h_bits=None):
    """Strict lower exponent for period, without constructing H. None means no bound here."""
    if not gate(b, e):
        return None
    # Centred alternative impossible here. n < H^2 implies b <= 2*H.size.
    minimum = (b+1)//2
    if h_bits is None:
        h_bits = minimum
    if h_bits < minimum:
        raise ValueError("inconsistent terminal size")
    a = (h_bits-1)//e
    # a - bit_length(a) is monotone including at transitions to powers of two.
    return a - a.bit_length() - 4


if __name__ == "__main__":
    for indices in [(), (4, 6), (6, 9, 11), (364,), (365,)]:
        e = joint_exponent(indices)
        print(indices, "e =", e, "period > 2^k with k =", lower_bits(131072, e))
