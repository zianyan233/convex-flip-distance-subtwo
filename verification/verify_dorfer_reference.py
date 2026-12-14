"""Tiny exhaustive original-vs-output verifier; not used by solve().

In a conventional filesystem put this and dorfer_reference.py side by side
and invoke "python -B verify_dorfer_reference.py". The larger fixtures test
actual flips, not BFS or the claimed worst-case ratio.
"""
from collections import Counter, deque
from functools import lru_cache
from random import Random
import argparse
import hashlib
import json
from pathlib import Path

if "solve" not in globals():
    from dorfer_reference import (
        DELTA_DENOMINATOR, Gate, boundary, branch_a, branch_b, check_state,
        diagonals, edge, expand, flippable_direct, perform, solve, tips,
        trace, treap,
    )


@lru_cache(None)
def triangulations(lo, hi):
    if hi-lo < 2:
        return (frozenset({(lo, hi)}),)
    return tuple(a | b | {(lo, hi)}
                 for mid in range(lo+1, hi)
                 for a in triangulations(lo, mid)
                 for b in triangulations(mid, hi))


@lru_cache(None)
def tiny_flipgraph(n):
    if n > 8:
        raise ValueError("tiny verification only")
    P = tuple(range(n))
    G = {}
    for S in triangulations(0, n-1):
        N = []
        for e in diagonals(P, S):
            a, b = tips(P, S, e)
            N.append(perform(S, (e, edge(a, b))))
        G[S] = tuple(N)
    return G


def tiny_bfs(n, source):
    """Exclusively a post hoc comparator in the verification harness."""
    G = tiny_flipgraph(n)
    todo = deque([source])
    d = {source: 0}
    while todo:
        u = todo.popleft()
        for v in G[u]:
            if v not in d:
                d[v] = d[u]+1
                todo.append(v)
    return d


def identify(P, S):
    idx = {v: i for i, v in enumerate(P)}
    return frozenset((idx[a], idx[b]) for a, b in S)


def small(n, orientations):
    P = tuple(range(n))
    G = tiny_flipgraph(n)
    stats = dict(n=n, triangulations=len(G), pairs=0, paths=0,
                 irreducible=0, gates_nonempty=0, worst_opt=0, worst_length=0, selected=Counter())
    states = list(G)
    for i, S in enumerate(states):
        distance = tiny_bfs(n, S)
        for j in range(i+1, len(states)):
            T = states[j]
            d = distance[T]
            stats['pairs'] += 1
            for s, t in ((S, T), (T, S))[:orientations]:
                rep = []
                p = solve(n, diagonals(P, s), diagonals(P, t), report=rep)
                stats['paths'] += 1
                assert trace(s, p) == t and d <= len(p)
                assert DELTA_DENOMINATOR*len(p) <= (2*DELTA_DENOMINATOR-1)*d
                if len(p)*max(1, stats['worst_opt']) > stats['worst_length']*d:
                    stats['worst_opt'], stats['worst_length'] = d, len(p)
                for r in rep:
                    stats['irreducible'] += 1
                    stats['gates_nonempty'] += bool(r.retained_vertices)
                    stats['selected'][r.selected] += 1
                    C = r.polygon
                    a, b = identify(C, r.source), identify(C, r.target)
                    d_cell = tiny_bfs(len(C), a)[b]
                    m = len(C)-3
                    q = d_cell-m
                    assert q >= 1
                    assert min(r.fallback, r.fan_alignment, r.protected_gates) >= d_cell
                    assert r.fallback <= 2*m
                    assert r.fan_alignment <= m+r.run_vertices+20_000*q
                    assert r.protected_gates <= 2*r.run_vertices-r.retained_vertices \
                        + 1_100_000*(len(C)-r.run_vertices)
    return stats


def inflate(P, S, T, schedule):
    """Insert synthetic run vertices in chosen boundary gaps."""
    points, slot = [], {}
    for x in P:
        slot[x] = len(points)
        points.append(x)
        points.extend([None]*schedule.get(x, 0))
    Z = tuple(range(len(points)))
    core = tuple(slot[x] for x in P)
    ss = frozenset(edge(slot[a], slot[b]) for a, b in S)
    tt = frozenset(edge(slot[a], slot[b]) for a, b in T)
    H, G = set(), []
    for i, x in enumerate(P):
        h = schedule.get(x, 0)
        if not h:
            continue
        y = P[(i+1) % len(P)]
        (a,) = tips(P, S, edge(x, y))
        (b,) = tips(P, T, edge(x, y))
        assert a != b
        H.update((slot[a], slot[b]))
        G.append(Gate(slot[x], slot[y], slot[a], slot[b],
                      tuple(range(slot[x]+1, slot[x]+h+1))))
    old = expand(Z, core, ss, G)
    new = expand(Z, core, tt, G)
    check_state(Z, old)
    check_state(Z, new)
    return Z, old, new, H, G


def synthetic(seed):
    rng = Random(seed)
    stats = dict(seed=seed, native_fixtures=0, inflated_fixtures=0,
                 synthetic_run_vertices=0, discovered_protected_vertices=0,
                 solve_counts=Counter(), max_n=0)
    for n, replays in ((12, 15), (18, 10), (24, 8), (40, 4), (64, 2)):
        P = tuple(range(n))
        for turn in range(replays):
            S = treap(P, {v: rng.randrange(10**9) for v in P})
            if turn % 2:
                T = treap(P, {v: rng.randrange(10**9) for v in P})
            else:
                T = frozenset(edge((a+1) % n, (b+1) % n) for a, b in S)
            check_state(P, S)
            check_state(P, T)
            rep = []
            path = solve(n, diagonals(P, S), diagonals(P, T), rep)
            assert trace(S, path) == T
            stats['native_fixtures'] += 1
            stats['max_n'] = max(stats['max_n'], n)
            for row in rep:
                stats['discovered_protected_vertices'] += row.retained_vertices
                stats['solve_counts'][row.selected] += 1

    # Pick irreducible n=6 and n=7 cores. Build long one-gate and several
    # multi-gate fixtures. Core choice may use the tiny enumerator but
    # no distance and no search over paths on the inflated inputs.
    for n in (6, 7):
        P = tuple(range(n))
        states = list(triangulations(0, n-1))
        bases = [(S, T) for i, S in enumerate(states)
                 for T in states[i+1:]
                 if (S & T) == boundary(P) and
                 flippable_direct(P, S, T) is None and
                 flippable_direct(P, T, S) is None]
        for i in range(min(14, len(bases))):
            S, T = bases[(i*7) % len(bases)]
            differing = [a for j, a in enumerate(P)
                         if tips(P, S, edge(a, P[(j+1)%n]))
                         != tips(P, T, edge(a, P[(j+1)%n]))]
            rng.shuffle(differing)
            compatible = []
            used = [set(), set()]
            for a in differing:
                b = P[(a+1) % n]
                triangles = [tuple(sorted((a, b, *tips(P, R, edge(a, b)))))
                             for R in (S, T)]
                if all(triangles[j] not in used[j] for j in range(2)):
                    compatible.append(a)
                    for j in range(2):
                        used[j].add(triangles[j])
            schedules = [{differing[0]: 12+(i % 4)},
                         {a: 2+(j % 4) for j, a in enumerate(compatible)}]
            for schedule in schedules:
                Z, ss, tt, H, G = inflate(P, S, T, schedule)
                # These direct branch calls use the supplied synthetic
                # decomposition; full solve() independently discovers its own.
                a = branch_a(Z, ss, tt, H, G)
                b = branch_b(Z, ss, tt, G)
                assert trace(ss, a) == trace(ss, b) == tt
                rep = []
                p = solve(len(Z), diagonals(Z, ss), diagonals(Z, tt), rep)
                assert trace(ss, p) == tt
                stats['synthetic_run_vertices'] += sum(len(g.inside) for g in G)
                stats['inflated_fixtures'] += 1
                stats['max_n'] = max(stats['max_n'], len(Z))
                for row in rep:
                    stats['discovered_protected_vertices'] += row.retained_vertices
                    stats['solve_counts'][row.selected] += 1
    return stats


def run_verify():
    p = argparse.ArgumentParser()
    p.add_argument("--max-tiny", type=int, choices=(4, 5, 6, 7, 8), default=8)
    p.add_argument("--orientations", type=int, choices=(1, 2), default=2)
    p.add_argument("--skip-synthetic", action="store_true")
    opts = p.parse_args()
    for n in range(3, opts.max_tiny+1):
        print(json.dumps(small(n, opts.orientations), sort_keys=True), flush=True)
    if not opts.skip_synthetic:
        print(json.dumps(synthetic(20261214), sort_keys=True), flush=True)
    if '__file__' in globals() and Path(__file__).is_file():
        source = Path(__file__).with_name('dorfer_reference.py')
        if source.is_file():
            print('reference_sha256', hashlib.sha256(source.read_bytes()).hexdigest())
        print('verifier_sha256', hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__ == "__main__":
    run_verify()
