"""Finite coefficient certificates for POSITIVITY.md, Python 3.10+."""
from math import factorial, comb, prod
from fractions import Fraction as Q


def partitions(n, size=4, start=0):
    if size == 1:
        if n >= start:
            yield (n,)
        return
    for first in range(start, n//size+1):
        for tail in partitions(n-first, size-1, first):
            yield (first, *tail)


def bound(k):
    m = k//2
    f = [factorial(i) for i in range(k+1)]
    maximum = 0
    seen = 0
    for t in range(m+1):
        for a in partitions(k-2*t):
            if a[0]+a[1]+t < 2:
                continue
            seen += 1
            scale = prod(f[z]*f[z+t] for z in a)
            coefficient = 0
            for b in range(a[0]+1):
                s = t+2*b
                n = k-2*s
                top = f[m]*4**s*f[n]
                bot = f[m-s]*f[b]*f[b+t]*prod(f[z-b] for z in a)
                term, leftover = divmod(top, bot)
                assert leftover == 0
                coefficient += term
            maximum = max(maximum, coefficient*scale)
    result = Q(k*k*maximum, f[k]**2) + Q(6, k-1)
    assert result <= Q(20757994, 41409225) < 1
    print("k", k, "interior profiles", seen, "upper bound", result)


def tail_base():
    k = 50
    m = k//2
    c2 = Q(64, k*(k-1)**2*(k-3))
    c3 = c2 * Q(36, (k-5)*(k-2))
    cm = Q(8**m, comb(k, m)**2)
    terms = [Q(6, k-1), Q(6*k, (k-1)*(k-2)), Q(12*k*k, (k-1)**2*(k-2)),
             k*k*c2, k*k*(m-2)*c3, k*k*(m-2)*cm]
    assert sum(terms) < Q(7, 10)
    print("tail base", *terms, "sum", sum(terms))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for k in range(16, 50, 2):
        bound(k)
    tail_base()
