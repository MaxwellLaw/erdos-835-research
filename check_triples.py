"""Exact checks for the three-way intersection formula. Python 3.10+."""
from collections import Counter
from itertools import combinations, product
from math import comb, factorial, prod


def discriminant_power(m):
    # Coefficients in cell order 0,1,...,7. Build the discriminant
    # of det(U + zV) without a precomputed hyperdeterminant table.
    def multiply(a, b):
        out = Counter()
        for x, c in a.items():
            for y, d in b.items():
                out[tuple(u+v for u, v in zip(x, y))] += c*d
        return out

    def quad(*terms):
        return {tuple(int(i in pair) for i in range(8)): sign
                for sign, *pair in terms}

    a = quad((1, 0, 3), (-1, 1, 2))
    b = quad((1, 0, 7), (1, 3, 4), (-1, 1, 6), (-1, 2, 5))
    c = quad((1, 4, 7), (-1, 5, 6))
    poly = multiply(b, b)
    for e, v in multiply(a, c).items():
        poly[e] -= 4*v
    out = {(0,)*8: 1}
    for _ in range(m):
        out = multiply(out, poly)
    return out


def tables(k):
    # First slice is arbitrary with sum k. Margins determine the other
    # slice up to one integer, restricted by its four nonnegative entries.
    for u in range(k+1):
        for v in range(k-u+1):
            for w in range(k-u-v+1):
                z = k-u-v-w
                for h in range(max(-v, -w), min(u, z)+1):
                    yield u, v, w, z, z-h, w+h, v+h, u-h


def predictions(k):
    N, p = comb(2*k, k), k+1
    H = discriminant_power(k//2)
    q = N//p
    assert N == p*q and (q+1) % p == 0
    modulus = p**3
    radial = [-((-1)**j) * pow(comb(k, j), -1, modulus) % modulus for j in range(k+1)]
    assert all((1+g) % p == 0 for g in radial)
    assert all(((j+1)*radial[j]+(k-j)*radial[j+1]) % modulus == 0 for j in range(k))
    third = sum(comb(k, j)**2 * g**3 for j, g in enumerate(radial)) % modulus
    assert (N+3*p+third) % modulus == 0
    total = [0]*5
    out = {}
    zeros = [0]*5
    for x in tables(k):
        assert all(sum(x[i] for i in range(8) if i & mask) == k for mask in (1, 2, 4))
        T = factorial(2*k)//prod(factorial(i) for i in x)
        d = (x[1]+x[5], x[1]+x[3], x[2]+x[3])
        assert all(T % comb(k, j) == 0 for j in d)
        R = [(-1)**j * (T//comb(k, j)) for j in d]
        Hx = H[x]*N
        for j, dist in enumerate(d):
            other = sum(R) - R[j]
            if dist in (0, k):
                assert 2*Hx == other
            if dist in (1, k-1):
                assert (k-1)*Hx == -other
        if min(min(i,k-i) for i in d) >= 2 and k >= 16:
            assert k*k*abs(Hx)*(k-1) + 6*T < (k-1)*T
        assert (T + pow(q, -1, modulus)*sum(R) + H[x]*third) % modulus == 0
        assert T % p == Hx % p == 0 and all((r-T) % (p*p) == 0 for r in R)
        assert (q*(T-Hx) + sum(R) - 3*Hx) % modulus == 0
        assert (T-Hx) % (p*p) == 0
        values = [T + k*sum(R) + k*(k-1)*Hx]
        values += [T + p*r - sum(R) - (k-1)*Hx for r in R]
        values.append(T - sum(R) + 2*Hx)
        assert all(n >= 0 and n % p**3 == 0 for n in values)
        counts = tuple(n//p**3 for n in values)
        assert p*counts[0] + p*k*sum(counts[1:4]) + p*k*(k-1)*counts[4] == T
        out[x] = counts
        for i, n in enumerate(counts):
            total[i] += n
            eq = [(True, True, True), (True, False, False), (False, True, False),
                  (False, False, True), (False, False, False)][i]
            conflict = any((same and j in (1, k-1)) or (not same and j in (0, k))
                           for j, same in zip(d, eq))
            if conflict:
                assert n == 0
            elif not n:
                zeros[i] += 1
    assert all(n == (N//p)**3 for n in total)
    assert H.keys() <= out.keys()
    print("k", k, "tables", len(out), "additional zero counts", zeros)
    return out


def witt():
    def entry(i, j):
        if i == j:
            return 0
        if 5 in (i, j):
            return 1
        return 1 if (i-j) % 5 in (1, 4) else -1

    blocks = set()
    for a in product(range(3), repeat=6):
        b = tuple(sum(a[i]*entry(i, j) for i in range(6)) % 3 for j in range(6))
        t = sum(1 << i for i, v in enumerate(a+b) if v)
        if t.bit_count() == 6:
            blocks.add(t)
    assert len(blocks) == 132
    return sorted(blocks)


def direct(k, A, B, C, predicted, case):
    for family in (A, B, C):
        shadow = Counter(t ^ (1 << i) for t in family for i in range(2*k) if t >> i & 1)
        assert len(shadow) == comb(2*k, k-1) and set(shadow.values()) == {1}
    assert all(X == Y or set(X).isdisjoint(Y) for X, Y in ((A, B), (A, C), (B, C)))
    counts = Counter()
    for a, b in product(A, B):
        ab = (a & b).bit_count()
        for c in C:
            ac, bc = (a & c).bit_count(), (b & c).bit_count()
            h = (a & b & c).bit_count()
            x = (ab+ac+bc-h-k, k-ab-ac+h, k-ab-bc+h, ab-h,
                 k-ac-bc+h, ac-h, bc-h, h)
            counts[x] += 1
    assert counts.keys() <= predicted.keys()
    assert all(counts[x] == v[case] for x, v in predicted.items())


def examples(k, result):
    if k == 2:
        a, b, c = [3, 12], [5, 10], [9, 6]
        for i, families in enumerate(((a,a,a), (a,a,b), (a,b,a), (a,b,b), (a,b,c))):
            direct(2, *families, result, i)
    if k == 4:
        sets = [sum(1 << i for i in b) for b in combinations(range(8), 4)
                if b[0] ^ b[1] ^ b[2] ^ b[3] == 0]
        direct(4, sets, sets, sets, result, 0)
    if k == 6:
        sets = witt()
        direct(6, sets, sets, sets, result, 0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for k in (2, 4, 6, 10, 12, 16, 18, 22, 28, 30):
        examples(k, predictions(k))
    print("direct checks passed: k=2 all five patterns, k=4 and k=6 single designs")
