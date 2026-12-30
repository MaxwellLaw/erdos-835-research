"""Exact cross-checks of the local fractional extension in RADIUS_TWO.md.

Python 3.10+, standard library. No solver or floating point arithmetic.
"""
from fractions import Fraction
from itertools import combinations
from math import factorial, lcm, perm
from random import Random


def demo(square, name):
    k = len(square)
    t = k-4
    labels = range(k)
    assert k >= 16 and all(set(row) == set(labels) for row in square)
    assert all(set(col) == set(labels) for col in zip(*square))
    pairs = list(combinations(labels, 2))
    bits = {(i, j): (1 << i) | (1 << j) for i, j in pairs}
    colors = {(i, j): 1 << square[i][j] for i in labels for j in labels}
    tiles = [(I, J) for I in pairs for J in pairs]
    seen = {(I, J): colors[i, j] | colors[i, m] | colors[l, j] | colors[l, m]
            for I, J in tiles for i, l in [I] for j, m in [J]}
    q = {p: 4 - seen[p].bit_count() for p in tiles}
    assert all(x in (0, 1, 2) for x in q.values())
    coefficients = {
        (h, d, z): Fraction(3*z, 4*(t+z)) *
        Fraction((-1)**(h+d)*factorial(h)*factorial(d), perm(t, h+d))
        for h in range(3) for d in range(3) for z in (1, 2)}
    unit = lcm(*(c.denominator for c in coefficients.values()))
    weights = {p: int(unit*w) for p, w in coefficients.items()}
    scale = (k-3)*unit
    center = dict.fromkeys(tiles, scale)
    min_entry = scale

    def check_entries(D, c):
        # Direct sums over the original, unpermuted rows and columns.
        a = {(I, j): 0 for I in pairs for j in labels}
        b = dict.fromkeys(a, 0)
        for I, J in tiles:
            x = D[I, J]
            assert 0 <= x <= scale
            assert (x > 0) == (c is None or not seen[I, J] & (1 << c))
            for j in J:
                a[I, j] += x
            for i in I:
                b[J, i] += x
        for I, j in a:
            assert a[I, j] == scale * all(square[i][j] != c for i in I)
            assert b[I, j] == scale * all(square[j][i] != c for i in I)

    for c in labels:
        inverse = {row.index(c): i for i, row in enumerate(square)}
        pull = {(j, m): (1 << inverse[j]) | (1 << inverse[m]) for j, m in pairs}
        sources = [(bits[I], pull[J], q[I, J]) for I, J in tiles
                   if q[I, J] and not seen[I, J] & (1 << c)]
        assert all(not u & v for u, v, _ in sources)
        # Bit r is the r-th source. Query all sources at once by intersection.
        universe = (1 << len(sources)) - 1
        types = [sum(1 << s for s, p in enumerate(sources) if p[2] == z)
                 for z in (1, 2)]
        masks = []
        for axis in (0, 1):
            inc = [sum(1 << s for s, p in enumerate(sources) if p[axis] & (1 << i))
                   for i in labels]
            table = {}
            for i, j in pairs:
                u, v = inc[i], inc[j]
                table[bits[i, j]] = u & v, u ^ v, universe ^ (u | v)
            masks.append(table)
        D = {}
        spot = {0, 1, 11, 137, 701, 9001}
        active = 0
        for I, J in tiles:
            u, v = bits[I], pull[J]
            if u & v:
                D[I, J] = 0
                continue
            cross = masks[0][v][2] & masks[1][u][2]
            by_row = masks[0][u]
            by_col = masks[1][v]
            delta = 0
            for z, kind in enumerate(types, 1):
                group = kind & cross
                for h, A in enumerate(by_row):
                    sub = group & A
                    if sub:
                        for d, B in enumerate(by_col):
                            delta += (sub & B).bit_count() * weights[h, d, z]
            if active in spot:
                # Direct comparison, including the cross-disjointness tests.
                assert delta == sum(weights[(u & ~r).bit_count(), (v & ~s).bit_count(), w]
                                    for r, s, w in sources if not (u & s or v & r))
            active += 1
            D[I, J] = unit - delta
            min_entry = min(min_entry, D[I, J])
            center[I, J] -= D[I, J]
        assert active == len(pairs)*(k-2)*(k-3)//2
        check_entries(D, c)
    check_entries(center, None)
    print(name, "k =", k, "rectangles =", len(tiles), "repeats =", sorted(set(q.values())),
          "min other =", Fraction(min_entry, scale), "min center =", Fraction(min(center.values()), scale))


def switched():
    # Swap opposite symbols in some Latin intercalates, preserving all lines.
    rng = Random(835)
    a = [[i ^ j for j in range(16)] for i in range(16)]
    for _ in range(500):
        r, s = rng.sample(range(16), 2)
        i = rng.randrange(16)
        j = a[s].index(a[r][i])
        if a[r][j] == a[s][i]:
            for x in (r, s):
                a[x][i], a[x][j] = a[x][j], a[x][i]
    return a


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    demo([[i ^ j for j in range(16)] for i in range(16)], "binary")
    demo(switched(), "switched")
    for n in (16, 17, 18):
        demo([[(i+j) % n for j in range(n)] for i in range(n)], "cyclic")
