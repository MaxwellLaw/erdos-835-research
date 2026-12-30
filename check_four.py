"""Exact rank witnesses for four-block boundary restrictions. No dependencies."""
from itertools import permutations, product
from math import prod
from fractions import Fraction as Q
from random import Random


class Jet:
    """Z[w]/w^3."""
    def __init__(self, a=0, b=0, c=0):
        self.a, self.b, self.c = a, b, c

    def __neg__(self):
        return Jet(-self.a, -self.b, -self.c)

    def __add__(self, other):
        if isinstance(other, int):
            other = Jet(other)
        return Jet(self.a+other.a, self.b+other.b, self.c+other.c)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, int):
            other = Jet(other)
        return Jet(self.a*other.a, self.a*other.b+self.b*other.a,
                   self.a*other.c+self.b*other.b+self.c*other.a)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        return prod([self]*n, start=Jet(1))


def det(M):
    n = len(M)
    total = 0
    for q in permutations(range(n)):
        inv = sum(q[j]<q[i] for i in range(n) for j in range(i+1, n))
        total += (-1)**inv * prod(M[i][q[i]] for i in range(n))
    return total


def forms(x):
    H = sum((-1)**i.bit_count()*x[i]*x[15-i] for i in range(8))
    D = []
    for y in (1, 2, 4):
        z, t = [j for j in (1, 2, 4) if j != y]
        B = [[0]*3 for _ in range(3)]
        for i, j, k, l in product(range(2), repeat=4):
            a = 8*i + y*j
            b = 8*k + y*l
            B[i+k][j+l] += x[a]*x[b+z+t] - x[a+z]*x[b+t]
        D.append(det(B))
    L = det([x[i::4] for i in range(4)])
    M = det([[x[i+j] for j in (0, 8, 2, 10)] for i in (0, 1, 4, 5)])
    N = -L-M
    return H, -sum(D), L*L+M*M+N*N, (L-M)*(M-N)*(N-L)


def jet_row(X, Y):
    row = forms([Jet(u, v) for u, v in zip(X, Y)])
    assert all(z.b == 0 for z in row)
    # Independent check of second coefficient by exact Newton interpolation.
    samples = [forms([x+i*y for x, y in zip(X, Y)]) for i in range(13)]
    assert [z.a for z in row] == list(samples[0])
    coeff = [Q(0)]*4
    for n in range(1, 13):
        samples = [tuple(v-u for u, v in zip(a, b)) for a, b in zip(samples, samples[1:])]
        weight = (-1)**n*sum((Q(1, j) for j in range(1, n)), Q(0))/n
        coeff = [a+weight*b for a, b in zip(coeff, samples[0])]
    assert [z.c for z in row] == coeff
    return row


def basis(k):
    return [(k-3*a-4*b-6*c, a, b, c) for a in range(k//3+1)
            for b in range(k//4+1) for c in range(k//6+1) if 3*a+4*b+6*c <= k]


def lower_rank(rows, p):
    pivots = {}
    for row in rows:
        v = [a % p for a in row]
        for i in sorted(pivots):
            if v[i]:
                factor = v[i]
                v = [(a-factor*b) % p for a, b in zip(v, pivots[i])]
        if any(v):
            i = next(i for i, z in enumerate(v) if z)
            inverse = pow(v[i], -1, p)
            pivots[i] = [z*inverse % p for z in v]
    return len(pivots)


def main():
    X = [int(i in (0, 3, 12)) + 2*int(i == 15) for i in range(16)]
    Y = [int(i in (5, 10)) for i in range(16)]
    h, e, u, v = jet_row(X, Y)
    assert (h.a, e.a, u.a, v.a) == (3, -6, 8, -16)
    assert (h.c, e.c, u.c, v.c) == (1, 1, -12, 36)
    rng = Random(835)
    jets, full = [], []
    for _ in range(64):
        x = [rng.randrange(-8, 9) for _ in range(16)]
        full.append(forms(x))
        X = [a if i//4 in (0, 3) else 0 for i, a in enumerate(x)]
        Y = [a-b for a, b in zip(x, X)]
        jets.append(jet_row(X, Y))
    for k in (4, 6, 8, 10, 12, 16, 18, 22):
        exps = basis(k)
        plain = [[prod(v**j for v, j in zip(f, e)) for e in exps] for f in full]
        table = [[prod(v**j for v, j in zip(f, e)) for e in exps] for f in jets]
        const = [[z.a for z in row] for row in table]
        second = [[z.c for z in row] for row in table]
        for prime in (1009, 1013):
            assert lower_rank(plain, prime) == len(exps)
            assert lower_rank(const, prime) == k//2+1
            bound = sum(len({e[1] for e in exps if e[1]+2*e[2]+3*e[3] == s}) > 1
                        for s in range(k//2+1)) + k//2+1
            rank = lower_rank(const+second, prime)
            assert rank == bound
        print("k", k, "dimension", len(exps), "restriction rank", rank,
              "kernel", len(exps)-rank)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
