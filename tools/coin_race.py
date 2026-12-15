"""Costs for the combined one-bit sampler and two early rejection gates."""
from .brief_race import prefix
from .ternary_race import label,rounds,scan
from .guarded_race import bill


def marker(bit):
    if type(bit) is not bool:
        raise ValueError("one bit required")
    stack = []
    for d in (True,True,False,bit,True):
        stack.insert(0,d)
    return tuple(stack)


def grid_fee(b):
    s = b.bit_length()
    return 10*b-4*b.bit_count()+2*s+7+((2*s+13)*s*(s+1)+21*s+30)//3


def breakdown(b,j,k=16384):
    old = prefix(b,0,k)
    if not 0<=j<=rounds(b):
        raise ValueError("invalid sweep count")
    base = old["common"]-grid_fee(b)
    fixed = label(b,j)+9+base
    no_inverse = fixed-bill(b,k)["fixed_saving"]
    cap = 16*b*b//25
    return dict(b=b, scans=j, pack=base, front=fixed, guard_hit=no_inverse,
                old=old["H"], saved=old["H"]-fixed,
                retry_cap=2*fixed+cap, limit=old["V"], cap=cap)


def trial(n,guard=False,k=16384):
    """Arithmetic precheck only, no fictitious fallback decision."""
    fast = scan(n)
    if fast.reject:
        return "three terms",fast.reject_fuel
    times = breakdown(n.bit_length(),fast.scans,k)
    if guard:
        return "same frame",times["guard_hit"]
    return "continue",times["front"]


if __name__ == "__main__":
    for b in (131072,131073,131075,262144,10**6):
        for j in (0,rounds(b)):
            print(breakdown(b,j))
