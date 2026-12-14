"""Reference construction for the unrestricted convex flip-distance approximation.

The production algorithm uses no exact search, no optional packages, and no
approximation oracle. Vertices of the strictly convex input are indexed in
cyclic order. A state in a subproblem includes its polygon's boundary.
"""
from dataclasses import dataclass
from itertools import combinations

Edge = tuple[int, int]
Flip = tuple[Edge, Edge]
State = frozenset[Edge]
Polygon = tuple[int, ...]
Path = list[Flip]


def edge(a: int, b: int) -> Edge:
    if a == b:
        raise ValueError("self edge")
    return (a, b) if a < b else (b, a)


def cross(e: Edge, f: Edge) -> bool:
    a, b = e
    c, d = f
    return a < c < b < d or c < a < d < b


def boundary(P: Polygon) -> State:
    return frozenset(edge(a, b) for a, b in zip(P, P[1:] + P[:1]))


def diagonals(P: Polygon, S: State) -> list[Edge]:
    return sorted(S - boundary(P))


def check_state(P: Polygon, S: State) -> None:
    if len(P) < 3 or P != tuple(sorted(set(P))):
        raise ValueError("invalid polygon")
    if not boundary(P) <= S or len(S) != 2 * len(P) - 3:
        raise ValueError("incorrect triangulation cardinality or boundary")
    V = set(P)
    if any(a not in V or b not in V or a >= b for a, b in S):
        raise ValueError("invalid edge")
    if any(cross(e, f) for e, f in combinations(S, 2)):
        raise ValueError("crossing edges")


def region(P: Polygon, S: State) -> State:
    V = set(P)
    R = frozenset(e for e in S if V.issuperset(e))
    assert boundary(P) <= R and len(R) == 2 * len(P) - 3
    return R


def tips(P: Polygon, S: State, e: Edge) -> list[int]:
    a, b = e
    return [v for v in P if v != a and v != b
            and edge(a, v) in S and edge(b, v) in S]


def boundary_tip(P: Polygon, S: State, a: int, b: int) -> int:
    (u,) = tips(P, S, edge(a, b))
    return u


def perform(S: State, f: Flip) -> State:
    old, new = f
    assert old in S and new not in S and cross(old, new)
    # As these are the two quadrilateral diagonals, all four sides
    # must already be present. This verifies local flippability.
    assert all(edge(a, b) in S for a in old for b in new)
    return (S - {old}) | {new}


def trace(S: State, path: Path) -> State:
    for f in path:
        S = perform(S, f)
    return S


def rev(path: Path) -> Path:
    return [(b, a) for a, b in reversed(path)]


def fan_path(P: Polygon, S: State, p: int) -> Path:
    start = P.index(p)
    order = P[start:] + P[:start]
    path = []
    while True:
        neighbors = [i for i in range(1, len(P))
                     if edge(p, order[i]) in S]
        if len(neighbors) == len(P) - 1:
            return path
        i, j = next((i, j) for i, j in zip(neighbors, neighbors[1:])
                    if j > i + 1)
        d = edge(order[i], order[j])
        (q,) = [q for q in tips(P, S, d) if q != p]
        f = (d, edge(p, q))
        path.append(f)
        S = perform(S, f)


def fan_route(P: Polygon, S: State, T: State) -> Path:
    return fan_path(P, S, P[0]) + rev(fan_path(P, T, P[0]))


def split(P: Polygon, cuts) -> list[Polygon]:
    cells = [P]
    for a, b in sorted(cuts):
        i = next(i for i, C in enumerate(cells) if a in C and b in C)
        C = cells[i]
        r, s = C.index(a), C.index(b)
        assert 1 < s-r < len(C)-1
        cells[i:i + 1] = [C[r:s + 1], C[:r + 1] + C[s:]]
    return cells


def common_route(P: Polygon, S: State, T: State) -> Path:
    path = []
    for C in split(P, (S & T) - boundary(P)):
        path.extend(fan_route(C, region(C, S), region(C, T)))
    return path


def complete(P: Polygon, required) -> State:
    """Greedily complete pairwise noncrossing chords, not a search over states."""
    S = set(boundary(P)) | set(required)
    assert not any(cross(e, f) for e, f in combinations(S, 2))
    for e in combinations(P, 2):
        if e not in S and not any(cross(e, f) for f in S):
            S.add(e)
    R = frozenset(S)
    assert len(R) == 2 * len(P) - 3
    return R


def flippable_direct(P: Polygon, S: State, T: State) -> Flip | None:
    for d in diagonals(P, S):
        a, b = tips(P, S, d)
        e = edge(a, b)
        if e in T:
            return d, e
    return None


@dataclass(frozen=True)
class Gate:
    left: int
    right: int
    old: int
    new: int
    inside: Polygon  # cyclic order, so the wrap-around case is explicit


def hubs_and_gates(P: Polygon, S: State, T: State) -> tuple[set[int], list[Gate]]:
    B = boundary(P)
    D = [set(S-B), set(T-B)]
    nbr = [{v: sorted((a if b == v else b for a, b in F if v in (a, b)),
                      key=lambda u: (u < v, u)) for v in P} for F in D]

    H0 = set()
    for F in D:
        for a, b, c in combinations(P, 3):
            if (a, b) in F and (a, c) in F and (b, c) in F:
                H0.update((a, b, c))
    for i, R in enumerate((T, S)):
        for j, v in enumerate(P):
            if not nbr[i][v]:
                H0.add(boundary_tip(P, R, P[j-1], v))
                H0.add(boundary_tip(P, R, v, P[(j+1) % len(P)]))

    H = set(H0)
    for i, R in enumerate((T, S)):
        for v in P:
            old, new = nbr[i][v], nbr[1-i][v]
            if len(old) < 2:
                continue
            if len(new) != 1 or new[0] not in H0:
                H.add(v)
                continue
            (p,) = new
            gap = [u for u in old if u == p or edge(u, p) not in R]
            if len(gap) > 1 or (gap and gap[0] not in (old[0], old[-1])):
                H.add(v)

    M = {v for v in P if v not in H
         and len(nbr[0][v]) == 1 and len(nbr[1][v]) == 1
         and nbr[0][v][0] in H and nbr[1][v][0] in H}
    gates = []
    for j, a in enumerate(P):
        if a in M or P[(j+1) % len(P)] not in M:
            continue
        k = (j+1) % len(P)
        inside = []
        while P[k] in M:
            inside.append(P[k])
            k = (k+1) % len(P)
        b = P[k]
        (p,), (q,) = nbr[0][inside[0]], nbr[1][inside[0]]
        assert len({a, b, p, q}) == 4
        assert all(nbr[0][v] == [p] and nbr[1][v] == [q] for v in inside)
        gates.append(Gate(a, b, p, q, tuple(inside)))
    assert sum(len(g.inside) for g in gates) == len(M)
    return H, gates


def remove_runs(P: Polygon, gates: list[Gate]) -> Polygon:
    omitted = {v for g in gates for v in g.inside}
    return tuple(v for v in P if v not in omitted)


def compressed(P: Polygon, core: Polygon, R: State) -> State:
    """Direct combinatorial suppression; new run bases become boundary sides."""
    vertices = set(core)
    return boundary(core) | frozenset(e for e in R if vertices.issuperset(e))


def erase(P: Polygon, R: State, gates: list[Gate], new: bool) -> Path:
    path = []
    for g in gates:
        p = g.new if new else g.old
        Q = tuple(sorted((g.left, g.right, p, *g.inside)))
        seq = fan_path(Q, region(Q, R), g.left)
        assert len(seq) == len(g.inside)
        R = trace(R, seq)
        path.extend(seq)
    return path


def supported(P: Polygon, S: State, T: State, hubs: set[int]) -> set[Edge]:
    return {e for e in diagonals(P, S) if hubs.isdisjoint(e)
            and any(all(edge(p, v) in T for v in e) for p in hubs)}


def install_fans(P: Polygon, R: State, hubs: set[int],
                 hold: set[Edge], install: set[Edge]) -> Path:
    assert set(P) - hubs
    stable = R
    old_diagonals = diagonals(P, R)
    h = sum(not hubs.isdisjoint(e) for e in old_diagonals)
    d = sum(hubs.issuperset(e) for e in old_diagonals)
    path = []
    for C in split(P, [e for e in old_diagonals if not hubs.issuperset(e)]):
        if len(C) > 3:
            p = next(v for v in C if v not in hubs)
            seq = fan_path(C, region(C, R), p)
            R = trace(R, seq)
            path.extend(seq)
    assert len(path) <= 2*d and all(not hubs.issuperset(e) for e in diagonals(P, R))

    after_holes = R
    f = 0
    for p in sorted(hubs):
        C = tuple(v for v in P if v == p or
                  (v not in hubs and edge(v, p) in after_holes))
        if len(C) < 3:
            continue
        Cset = set(C)
        local_target = complete(C, (e for e in install if Cset.issuperset(e)))
        seq = rev(fan_path(C, local_target, p))
        # Domains (apart from their boundaries) are disjoint. Thus every
        # current region is still exactly the center-p fan before it is used.
        assert trace(region(C, R), seq) == local_target
        R = trace(R, seq)
        path.extend(seq)
        f += len(seq)
    assert f <= h and (hold | install) <= R
    assert trace(stable, path) == R
    return path


def branch_a(P: Polygon, S: State, T: State,
             hubs: set[int], gates: list[Gate]) -> Path:
    C = remove_runs(P, gates)
    ss, tt = compressed(P, C, S), compressed(P, C, T)
    left_pocket = erase(P, S, gates, False)
    right_pocket = erase(P, T, gates, True)
    assert region(C, trace(S, left_pocket)) == ss
    assert region(C, trace(T, right_pocket)) == tt
    if hubs == set(C):
        middle = fan_route(C, ss, tt)
    else:
        ES = supported(C, ss, tt, hubs)
        ET = supported(C, tt, ss, hubs)
        left = install_fans(C, ss, hubs, ES, ET)
        right = install_fans(C, tt, hubs, ET, ES)
        s, t = trace(ss, left), trace(tt, right)
        middle = left + common_route(C, s, t) + rev(right)
    return left_pocket + middle + rev(right_pocket)



def selected_group(P: Polygon, gates: list[Gate]) -> list[Gate]:
    index = {v: i for i, v in enumerate(P)}
    groups = {}
    clockwise = {(0, 1, 2), (1, 2, 0), (2, 0, 1)}
    for g in gates:
        coords = (2*index[g.left]+1, 2*index[g.old], 2*index[g.new])
        typ = tuple(sorted(range(3), key=coords.__getitem__))
        groups.setdefault(typ, []).append(g)
    if not groups:
        return []
    typ = min(groups, key=lambda k: (-sum(len(g.inside) for g in groups[k]), k))
    return sorted(groups[typ], key=lambda g: index[g.left], reverse=typ not in clockwise)


def gate_rows(P: Polygon, gates: list[Gate]) -> list[set[int]]:
    """Sparse-grid merge, storing the merged point set after both contractions."""
    if not gates:
        return []
    requests = [(i, q, v, g.left)
                for i, g in enumerate(gates)
                for q, v in enumerate((g.left, g.right, g.old, g.new))
                if v not in (P[0], P[-1])]
    M = len(requests)
    # Time is already increasing. Equal labels get consecutive columns;
    # within each endpoint/tip stream reverse the increasing gap order.
    order = sorted(range(M), key=lambda t: (requests[t][2],
                                            requests[t][1], -requests[t][3]))
    col = dict((t, i) for i, t in enumerate(order))
    row_strips, col_strips = list(range(M)), list(range(M))
    R = [(col[t], col[t], t, t) for t in range(M)]
    rows = [set() for _ in gates]

    def put(x: int, y: int) -> None:
        rows[requests[y][0]].add(requests[order[x]][2])

    for t in range(M):
        put(col[t], t)
    while len(R) > 1:
        nr, nc = row_strips[-1]+1, col_strips[-1]+1
        sr, sc = [0]*nr, [0]*nc
        loc = {}
        pair = None
        for j, (l, r, d, u) in enumerate(R):
            row, column = row_strips[d], col_strips[l]
            assert row == row_strips[u] and column == col_strips[r]
            if pair is None and (row, column) in loc:
                pair = loc[row, column], j
            loc[row, column] = j
            sr[row] += 1
            sc[column] += 1
        assert len(loc) <= 8*(nr+nc)
        assert max(sr + sc) <= 64
        if pair is not None:
            i, j = pair
            a, b, c, d = R[i]
            aa, bb, cc, dd = R[j]
            L, U, D, V = min(a, aa), max(b, bb), min(c, cc), max(d, dd)
            X = {x for l, r, _, _ in R for x in (l, r) if L <= x <= U}
            Y = {y for _, _, d, u in R for y in (d, u) if D <= y <= V}
            assert len(X)*len(Y) <= 67_600
            for x in X:
                for y in Y:
                    put(x, y)
            R[i] = L, U, D, V
            R.pop(j)
        else:
            s, ids = (sr, row_strips) if nr >= nc else (sc, col_strips)
            i = next(i for i in range(len(s)-1) if s[i]+s[i+1] <= 64)
            for j, u in enumerate(ids):
                if u > i:
                    ids[j] -= 1
    assert sum(map(len, rows)) <= 270_404*len(P)
    return rows


def treap(P: Polygon, priority: dict[int, int]) -> State:
    E = set()
    pending = [(0, len(P)-1)]
    while pending:
        i, j = pending.pop()
        E.add(edge(P[i], P[j]))
        if j >= i+2:
            k = min(range(i+1, j), key=lambda k: (priority[P[k]], k))
            pending.extend(((i, k), (k, j)))
    return frozenset(E)


def treap_heap_check(P: Polygon, S: State, priority: dict[int, int]) -> None:
    pending = [(0, len(P)-1, -1)]
    while pending:
        i, j, parent = pending.pop()
        if j >= i+2:
            (x,) = tips(P[i:j+1], S, edge(P[i], P[j]))
            k = P.index(x)
            assert priority[x] >= parent
            pending.extend(((i, k, priority[x]), (k, j, priority[x])))


def quad_flip(g: Gate) -> tuple[Polygon, Flip]:
    Q = tuple(sorted((g.left, g.right, g.old, g.new)))
    B = boundary(Q)
    (old,) = {edge(g.left, g.old), edge(g.right, g.old)} - B
    (new,) = {edge(g.left, g.new), edge(g.right, g.new)} - B
    return Q, (old, new)


def unprotected(P: Polygon, S: State, T: State, gates: list[Gate],
                rows: list[set[int]]) -> list[tuple[Flip, int | None]]:
    if not gates:
        return [(f, None) for f in fan_route(P, S, T)]
    future = [{v: len(rows) for v in P} for _ in range(len(rows)+1)]
    for i in range(len(rows)-1, -1, -1):
        future[i] = future[i+1].copy()
        for v in rows[i]:
            future[i][v] = i
    R = treap(P, future[0])
    W = [(f, None) for f in fan_route(P, S, R)]
    for i, g in enumerate(gates):
        treap_heap_check(P, R, future[i])
        D = (P[0], *sorted(rows[i]), P[-1])
        before = region(D, R)
        after = treap(D, future[i+1])
        Q, f = quad_flip(g)
        assert set(Q) <= set(D)
        X = complete(D, boundary(Q) | {f[0]})
        Y = perform(X, f)
        w = fan_route(D, before, X)
        z = fan_route(D, Y, after)
        W.extend((x, None) for x in w)
        W.append((f, i))
        W.extend((x, None) for x in z)
        R = trace(R, w + [f] + z)
        treap_heap_check(P, R, future[i+1])
    W.extend((f, None) for f in fan_route(P, R, T))
    assert len(W) <= 1_100_000*len(P)
    return W


def normalize(S: State, d: Edge) -> State:
    """Endpoint-fan retraction to the face containing d (STT)."""
    if d in S:
        return S
    a, _ = d
    W = {d}
    for e in S:
        if cross(e, d):
            W.update(edge(a, v) for v in e)
        else:
            W.add(e)
    assert len(W) == len(S)
    return frozenset(W)


def protected(P: Polygon, S: State, T: State, gates: list[Gate],
              raw: list[tuple[Flip, int | None]]) -> list[tuple[Flip, int | None]]:
    # Fixed order of slots, changing only old/new choices at the tagged flip.
    out = []
    R = U = S
    i = 0
    for f, tag in raw:
        R = perform(R, f)
        if tag is not None:
            assert tag == i
            i += 1
        V = R
        for j, g in enumerate(gates):
            p = g.new if j < i else g.old
            V = normalize(V, edge(g.left, p))
            V = normalize(V, edge(g.right, p))
        assert all(boundary_tip(P, V, g.left, g.right) ==
                   (g.new if j < i else g.old) for j, g in enumerate(gates))
        if U == V:
            assert tag is None
            continue
        (a,), (b,) = U - V, V - U
        flip = a, b
        assert perform(U, flip) == V
        assert tag is None or f == flip
        out.append((flip, tag))
        U = V
    assert R == U == T and i == len(gates)
    return out


def expand(P: Polygon, core: Polygon, R: State, keep: list[Gate]) -> State:
    W = set(boundary(P) | (R - boundary(core)))
    for g in keep:
        p = boundary_tip(core, R, g.left, g.right)
        W.update(edge(p, v) for v in g.inside)
    X = frozenset(W)
    assert len(X) == 2*len(P)-3
    return X


def lift(P: Polygon, core: Polygon, S: State,
         gates: list[Gate], steps: list[tuple[Flip, int | None]]) -> Path:
    X = expand(P, core, S, gates)
    out = []
    for f, tag in steps:
        S = perform(S, f)
        if tag is None:
            seq = [f]
        else:
            g = gates[tag]
            U = tuple(sorted((g.left, g.right, g.old, g.new, *g.inside)))
            seq = fan_path(U, region(U, X), g.new)
            assert len(seq) == len(g.inside)+1
        X = trace(X, seq)
        assert X == expand(P, core, S, gates)
        out.extend(seq)
    assert len(out) == len(steps) + sum(len(g.inside) for g in gates)
    return out


def branch_b(P: Polygon, S: State, T: State, gates: list[Gate]) -> Path:
    core = remove_runs(P, gates)
    keep = selected_group(core, gates)
    keep_set = set(keep)
    discard = [g for g in gates if g not in keep_set]
    left = erase(P, S, discard, False)
    right = erase(P, T, discard, True)
    middle = remove_runs(P, discard)
    s, t = compressed(P, core, S), compressed(P, core, T)
    assert expand(middle, core, s, keep) == region(middle, trace(S, left))
    assert expand(middle, core, t, keep) == region(middle, trace(T, right))
    raw = unprotected(core, s, t, keep, gate_rows(core, keep))
    proper = protected(core, s, t, keep, raw)
    return left + lift(middle, core, s, keep, proper) + rev(right)



DELTA_DENOMINATOR = 200_000_000_000


@dataclass(frozen=True)
class IrreducibleReport:
    polygon: Polygon
    source: State
    target: State
    hubs: int
    run_vertices: int
    retained_vertices: int
    fallback: int
    fan_alignment: int
    protected_gates: int
    selected: str


def solve(n: int, source, target,
          report: list[IrreducibleReport] | None = None) -> Path:
    """Return (removed diagonal, inserted diagonal) pairs; no exact subroutine.

    Inputs list the n-3 diagonals in each triangulation. Orientations of
    individual input edges do not matter. A returned edge is always normalized.
    """
    if n < 3:
        raise ValueError("n must be at least three")
    P = tuple(range(n))
    B = boundary(P)
    S = B | frozenset(edge(*e) for e in source)
    T = B | frozenset(edge(*e) for e in target)
    check_state(P, S)
    check_state(P, T)
    out = []
    pending = [('cell', (P, S, T))]
    while pending:
        kind, item = pending.pop()
        if kind == 'emit':
            out.append(item)
            continue
        C, s, t = item
        if s == t:
            continue
        K = (s & t) - boundary(C)
        if K:
            for Q in reversed(split(C, K)):
                pending.append(('cell', (Q, region(Q, s), region(Q, t))))
            continue
        a = flippable_direct(C, s, t)
        if a is not None:
            out.append(a)
            pending.append(('cell', (C, perform(s, a), t)))
            continue
        a = flippable_direct(C, t, s)
        if a is not None:
            pending.append(('emit', (a[1], a[0])))
            pending.append(('cell', (C, s, perform(t, a))))
            continue

        hubs, gates = hubs_and_gates(C, s, t)
        base_path = fan_route(C, s, t)
        path_a = branch_a(C, s, t, hubs, gates)
        path_b = branch_b(C, s, t, gates)
        paths = (('fallback', base_path), ('dual-fans', path_a), ('gates', path_b))
        assert all(trace(s, p) == t for _, p in paths)
        label, path = min(paths, key=lambda z: len(z[1]))
        if report is not None:
            keep = selected_group(remove_runs(C, gates), gates)
            report.append(IrreducibleReport(C, s, t, len(hubs),
                           sum(len(g.inside) for g in gates),
                           sum(len(g.inside) for g in keep),
                           len(base_path), len(path_a), len(path_b), label))
        out.extend(path)
    assert trace(S, out) == T
    return out
