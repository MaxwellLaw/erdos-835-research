"""Independent checks of the cyclic truncations, using actual k-set adjacency."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

P = 17
F = range(15)
Z = range(P)


def shift(A, h):
    return tuple(sorted((i+h) % P for i in A))


def pairs(A):
    return tuple(combinations(A, 2))


def read(filename):
    data = json.loads(Path(__file__).with_name(filename).read_text())
    starters = [[tuple(e) for e in M] for M in data["starters"]]
    assert len(starters) == 15
    for M in starters:
        assert all(0 < i < j < P for i, j in M)
        assert sorted(i for e in M for i in e) == list(range(1, P))
        assert sorted(min(j-i, P+i-j) for i, j in M) == list(range(1, 9))
    assert sorted(e for M in starters for e in M) == list(pairs(range(1, P)))
    return starters, data


def assign(C, missing, T):
    assert len(missing) == len(T)-1
    assert len(set(T)) == len(T) and set(T) <= set(Z)
    for h in Z:
        key = (missing, shift(T, h))
        assert key not in C
        C[key] = h


def base(starters):
    C = {}
    assign(C, (), (0,))
    for i, M in enumerate(starters):
        for e in M:
            assign(C, (i,), e)
    assert len(C) == 17 + 15*136
    return C


def block_key(missing, T):
    # Bits 0 through 16 encode the moving points. The fixed labels use 17..31.
    return sum(1 << i for i in T) | sum(1 << (P+j) for j in F if j not in missing)


def check_adjacency(C):
    # Repeated 15-subsets within a colour are exactly adjacent blocks.
    seen = set()
    dup = Counter()
    for (missing, T), h in C.items():
        b = block_key(missing, T)
        assert b.bit_count() == 16
        remaining = b
        while remaining:
            low = remaining & -remaining
            key = (h, b ^ low)
            if key in seen:
                dup[((b ^ low) & ((1 << P) - 1)).bit_count()] += 1
            seen.add(key)
            remaining ^= low
    return dup


def check_patch():
    starters, data = read("cyclic_patch.json")
    C = base(starters)
    assert len(data["systems"]) == 2
    for row in data["systems"]:
        i, j = row["missing"]
        assert 0 <= i < j < 15 and i == 0
        assert len(row["triples"]) == 40
        for t in row["triples"]:
            assign(C, (i, j), t)
    assert len(C) == 3417
    assert not check_adjacency(C)
    print("proper cyclic patch:", len(C), "blocks, 15 pair layers, two triple layers")


def check_relaxation():
    starters, data = read("cyclic_rounds.json")
    C = base(starters)
    orbits = sorted({min(shift(t, h) for h in Z) for t in combinations(Z, 3)})
    assert len(orbits) == len(data["rounds"]) == 40
    M = [set(m) for m in starters]
    counts = Counter()
    for o, rounds in zip(orbits, data["rounds"]):
        assert len(rounds) == 17
        matched = []
        for h, flat in enumerate(rounds):
            t = shift(o, h)
            allowed = [i for i in F if M[i].isdisjoint(pairs(t))]
            assert sorted(flat) == allowed and len(flat) in (12, 14)
            for i, j in zip(flat[::2], flat[1::2]):
                assert i < j
                matched.append((i, j))
                assign(C, (i, j), t)
                counts.update((i, j, e) for e in pairs(t))
        assert sorted(matched) == list(pairs(F))
    assert len(C) == 73457
    targets = {(i, j, e) for i, j in pairs(F) for e in pairs(Z) if e not in M[i] | M[j]}
    assert len(targets) == 12600 and set(counts) <= targets
    hist = Counter(counts[u] for u in targets)
    assert sum(counts.values()) == len(targets)
    assert hist == {0:4442, 1:4855, 2:2375, 3:750, 4:149, 5:25, 6:4}
    # Verify the exact loss in the original labelled blocks after developing.
    dup = check_adjacency(C)
    assert dup == {2:17 * hist[0]}
    print("orbit relaxation only:", len(C), "blocks, coverage histogram", sorted(hist.items()))
    print("fails original properness as expected, excess incidences:", dup[2])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check_patch()
    check_relaxation()
