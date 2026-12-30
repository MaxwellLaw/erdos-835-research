"""Small exact tests of the two-deletion criterion. Python 3.10+, no packages."""
from itertools import combinations
from collections import deque, Counter


def subs(x, n):
    return [frozenset(s) for s in combinations(sorted(x), n)]


def decide(k, outer):
    ground = frozenset(range(2*k-2))
    x, y = 2*k-2, 2*k-1
    allpoints = ground | {x, y}
    colors = set(range(k+1))
    # Compare against the original single-deletion definition, including
    # the full set of outer neighbours rather than any symmetry shortcut.
    sets = subs(allpoints, k)
    outside = [s for s in sets if (x in s) == (y in s)]
    assert set(outside) == set(outer) and set(outer.values()) <= colors
    for a, b in combinations(outside, 2):
        assert len(a | b) > k+1 or outer[a] != outer[b]
    sites = subs(ground, k-1)
    gap = {}
    graph = {}

    def link(a, b):
        graph.setdefault(a, []).append(b)
        graph.setdefault(b, []).append(a)

    for s in sites:
        used = {outer[t] for t in outside if len(t | s | {x}) == k+1}
        assert used == {outer[t] for t in outside if len(t | s | {y}) == k+1}
        gap[s] = sorted(colors - used)
        if len(gap[s]) != 2:
            return "wrong gap", s
        a, b = gap[s]
        link((s, a), (s, b))
    for s, t in combinations(sites, 2):
        if len(s | t) == k:
            for a in sorted(set(gap[s]) & set(gap[t])):
                link((s, a), (t, a))
    path = {}
    for v in graph:
        if v in path:
            continue
        path[v] = [v]
        q = deque([v])
        while q:
            u = q.popleft()
            for w in graph[u]:
                if w not in path:
                    path[w] = path[u] + [w]
                    q.append(w)
                elif (len(path[w])-len(path[u])) % 2 == 0:
                    z, t = path[u], path[w]
                    while min(len(z),len(t)) > 1 and z[1] == t[1]:
                        z, t = z[1:], t[1:]
                    cycle = z + t[::-1]
                    assert cycle[0] == cycle[-1] and (len(cycle)-1) % 2
                    assert len(set(cycle[:-1])) == len(cycle)-1
                    for (i, a), (j, b) in zip(cycle, cycle[1:]):
                        assert a in gap[i] and b in gap[j]
                        assert (i == j and a != b) or (a == b and len(i | j) == k)
                    return "odd cycle", cycle
    assignment = dict(outer)
    for (s, a), trail in path.items():
        t = s | {x if len(trail) % 2 else y}
        assert t not in assignment
        assignment[t] = a
    assert set(assignment) == set(sets)
    for big in subs(allpoints, k+1):
        assert {assignment[big-{i}] for i in big} == colors
    return "extended", assignment


def factors(pts):
    if not pts:
        yield frozenset()
        return
    i = min(pts)
    for j in sorted(pts-{i}):
        edge = frozenset([i,j])
        for rest in factors(pts-edge):
            yield rest | {edge}


def cube_and_triangle_check(pts, classes):
    # A colour is missing at a 3-set iff that set is a transversal of
    # its three disjoint pairs. The layer is therefore a binary cube.
    sites = subs(pts, 3)
    gaps = {s: tuple(c for c, m in enumerate(classes) if not any(e <= s for e in m))
            for s in sites}
    assert all(len(pair) == 2 for pair in gaps.values())
    for a, matching in enumerate(classes):
        vs = [s for s in sites if a in gaps[s]]
        code = {s: tuple(int(min(e) in s) for e in matching) for s in vs}
        assert len(vs) == len(set(code.values())) == 8
        for s, t in combinations(vs, 2):
            dist = sum(i != j for i, j in zip(code[s], code[t]))
            assert dist == len(s-t)
    representatives = {pair:s for s,pair in gaps.items() if 0 in s}
    assert len(representatives) == 10
    for a,b,c in combinations(range(5), 3):
        s,t,u = representatives[a,b],representatives[b,c],representatives[a,c]
        lengths = [len(s-t),len(t-u),len(u-s)]
        assert sorted(lengths) == [1,1,2]
        for v,w,color in [(s,t,b),(t,u,c),(u,s,a)]:
            if len(v-w) == 2:
                assert any(color in gaps[z] and len(v-z)==len(z-w)==1 for z in sites)
    return 10


def examples():
    assert decide(2, {frozenset([0,1]):0, frozenset([2,3]):0})[0] == "extended"
    print("k=2: valid reconstruction verified on every triple")
    pts = frozenset(range(6))
    matchings = list(factors(pts))
    assert len(matchings) == 15
    counts = Counter()
    checked = 0
    for classes in combinations(matchings, 5):
        if len(frozenset.union(*classes)) != 15:
            continue
        checked += cube_and_triangle_check(pts, classes)
        base = {e: c for c, edges in enumerate(classes) for e in edges}
        outer = {(e | {6,7}): c for e,c in base.items()}
        outer.update({pts-e: c for e,c in base.items()})
        status, witness = decide(4, outer)
        assert status == "odd cycle"
        if not counts:
            print("k=4: matchings", [[sorted(e) for e in sorted(m, key=sorted)] for m in classes])
            print("sample cycle", [(sorted(s),c) for s,c in witness])
        counts[len(witness)-1] += 1
    assert sum(counts.values()) == 6 and checked == 60
    print("k=4: all 30 cube layers and 60 mixed obstructions verified")
    print("k=4: six complementary outer assignments up to colour names, odd cycle lengths", dict(counts))


if __name__ == "__main__":
    examples()
