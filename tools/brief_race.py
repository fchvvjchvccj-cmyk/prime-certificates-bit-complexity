"""Recompute the exact prefix and test the conditional short-word budgets."""
import json

if __package__:
    from .exact_race import window
else:
    from exact_race import window


def prefix(bits=131072, c=0, k=16384):
    if not (0 <= c <= 32 and k >= 16384 and 8*k <= bits):
        raise ValueError("parameters outside the proved range")
    s = bits.bit_length()
    w = 1+c*s*(s+1)
    limbs = (bits+k+1)//k
    fee = 10*bits-4*bits.bit_count()+2*s+7+((2*s+13+6*c)*s*(s+1)+21*s+30)//3
    sweep = (20*k+8)*limbs+4
    common = (fee+(5*limbs+(w+4)//k+7)*sweep
              +11*bits+w+18+3*(5*k+2)*limbs)
    row = window(bits, k)
    h = common+w
    success = (16*bits**2//25 if c == 0 else 11*bits**2//20)
    failure = 0 if c == 0 else bits**2//512
    total = h+success+(1 if c == 0 else 9)*(h+failure)
    assert h+31*bits <= row["H"] and total < row["V"] <= row["U"]
    return dict(bits=bits, K=k, C=c, width=w, common=common, H=h,
                saving=row["H"]-h, V=row["V"], U=row["U"], success_cap=success,
                failure_cap=failure, conditional_total=total, slack=row["V"]-total)


def guard_failures(prime, scale, width, overwrite=0, patch=0):
    """Tiny finite control. Caller supplies a prime and nonzero scale."""
    if not (0 <= overwrite <= width <= 16 and 0 <= patch < 1 << overwrite
            and scale % prime and 12*(width+4) < prime.bit_length()):
        raise ValueError("unsupported guard sample")
    for z in range(1 << width):
        word = ((z >> overwrite) << overwrite) | patch
        x = (1 << (width+3))+8*word+3
        if pow(x*scale, 12, prime) == 1:
            yield z, x


if __name__ == "__main__":
    print(json.dumps([prefix(c=c) for c in (0, 1, 2, 3, 32)], indent=2))
