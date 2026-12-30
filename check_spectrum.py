"""Direct signed matrix actions and shell traces for the conditional tests."""
from fractions import Fraction as Q
from math import comb, factorial, prod
from check_triples import discriminant_power, tables


def check(k):
    p, m = k+1, k//2
    N = comb(2*k, k)
    H = discriminant_power(m)
    d = [comb(k, t) - (comb(k, t-1) if t else 0) for t in range(m+1)]
    assert sum(dt*dt for dt in d) == N//p
    eigen = [Q(0)]*(m+1)
    for x in tables(k):
        t = x[1] + x[5]
        if t > m:
            continue
        n = k-2*t
        left, right = x[5], x[2]
        q = x[4]-right
        if not (0 <= q <= n and x[3] == left+q):
            continue
        assert x == (k-t-right-q, t-left, right, q+left, q+right, left,
                     t-right, k-t-left-q)
        # Each C has signed weight 1/binom(n,q) up to sign.
        signed = (-1)**(left+right+q)*comb(t, left)*comb(t, right)*comb(n, q)
        eigen[t] += Q(signed*H[x]*prod(factorial(i) for i in x), factorial(k)**2)
    partial = Q(0)
    rank = 0
    for t, (lam, dim) in enumerate(zip(eigen, d)):
        assert lam*dim == p*(-1)**t
        partial += lam*dim**2/(k-2*t+1)
        assert partial == (-1)**t*comb(k, t)
        if t:
            along = 1+(k-1)*lam/p
            across = 1-lam/p
            assert min(along, across) >= 0
            if k >= 16:
                assert (along == 0) == (t == 1) and across > 0
            rank += dim**2*((along != 0) + (k-1)*(across != 0))
    if k >= 16:
        assert rank == k*(N//p-1) - (k-1)**2
    print("k", k, "checked", len(eigen), "actions, covariance rank", rank)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for k in (2, 4, 6, 8, 10, 12, 16, 18, 22, 28, 30):
        check(k)
