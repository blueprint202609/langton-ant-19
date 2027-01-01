#!/usr/bin/env python3
"""Checks the lane laws of LANE-LAWS.md on random words and on the ten parts of the published five-lap spiral.
Frame: each generation moves by (2,2); ray = (x-y, y mod 2). Wall labels W and N of the part files are ant headings N and E.
Usage: python3 -I lane_laws.py [../../r5-five-laps/parts/all-parts.json]"""
import sys, json, random, os
from collections import Counter, defaultdict
V = 'RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'; DX = (0, 1, 0, -1); DY = (1, 0, -1, 0); HEAD = {'W': 0, 'N': 1}
J = lambda w: ''.join('L' if c == 'R' else 'R' for c in reversed(w))

def walk(p, w):                     # yields (x, y, heading before, turn)
    x, y, h = p
    for c in w:
        yield x, y, h, c
        h = (h + (1 if c == 'R' else 3)) % 4; x += DX[h]; y += DY[h]
def end(p, w):
    x, y, h = p
    for c in w: h = (h + (1 if c == 'R' else 3)) % 4; x += DX[h]; y += DY[h]
    return x, y, h
def lane(p, w, m):                  # the lane with m wall periods before and after the word
    d = end((0, 0, p[2]), V); return (p[0] - m * d[0], p[1] - m * d[1], p[2]), V * m + w + V * m
def outward(p):                     # height of a wall above the centre: y for W walls, x for N walls
    return p[1] if p[2] == 0 else p[0]

def crossing(A, B):                 # sum over shared cells of (lefts of A)(rights of B), (rights of A)(lefts of B)
    a = b = 0
    for k, (r, l) in B.items():
        q = A.get(k)
        if q: a += q[1] * r; b += q[0] * l
    return a % 2, b % 2
def cells(p, w):
    C = defaultdict(lambda: [0, 0])
    for x, y, _, c in walk(p, w): C[x, y][c == 'L'] += 1
    return C

def law_order(parts, shifts, m):
    res = Counter()
    for L in parts:
        E = [end(p, w) for p, w in L]; C = [cells(*lane(p, w, m)) for p, w in L]
        for i in range(len(L)):
            for j in range(i, len(L)):
                for s in shifts:
                    if i == j and s <= 0: continue
                    di = outward(L[j][0]) + 2 * s - outward(L[i][0]); do = outward(E[j]) + 2 * s - outward(E[i])
                    if abs(di) < 4 or abs(do) < 4: continue      # walls too close: the cut ends of the walls would touch
                    sw = int((di > 0) != (do > 0))
                    got = crossing(C[i], {(x + 2 * s, y + 2 * s): v for (x, y), v in C[j].items()})
                    res['exchanged' if sw else 'kept', got == (sw, sw)] += 1
    return dict(res)

def law_ports(L):                   # W sum = a, N sum = a + b + n_N (mod 2)
    us = [q[0] - q[1] for p, w in L for q in (p, end(p, w))]
    T = Counter(); lo = 10**9; hi = -lo
    for p, w in L:
        for x, y, _, _ in walk(p, w): lo = min(lo, x - y); hi = max(hi, x - y)
    lo -= 40; hi += 40; m = (hi - lo) // 4 + 20
    for p, w in L:
        for x, y, _, _ in walk(*lane(p, w, m)):
            if lo <= x - y <= hi: T[x - y, y & 1] += 1
    D = [k for k, c in T.items() if c % 2]; a = sum(r == 0 for _, r in D); b = sum(u % 2 == 0 for u, _ in D); W = N = n = 0
    for p, w in L:
        for q in (p, end(p, w)):
            if q[2] == 0: W += q[1]
            else: N += q[0]; n += 1
    return (W - a) % 2 == 0 and (N - a - b - n) % 2 == 0, b % 2

def rays(p, w, lo, hi):
    R = defaultdict(list)
    for t, (x, y, _, c) in enumerate(walk(p, w)):
        if lo <= x - y <= hi: R[x - y, y & 1].append((-y, t, c))
    return {k: [c for _, _, c in sorted(v)] for k, v in R.items()}
def law_eraser(p, w):               # white detour, then its reverse complement turned by 180 degrees on the turned trail
    U = [x - y for x, y, _, _ in walk(p, w)]; lo, hi = min(U) - 60, max(U) + 60; m = (hi - lo) // 4 + 40
    P, full = lane(p, w, m); R = rays(P, full, lo, hi)
    ok = all(c == 'RL'[i % 2] for v in R.values() for i, c in enumerate(v))
    M = {k for k, v in R.items() if len(v) % 2}
    x, y, h = end(P, full)          # backwards: start in the last cell read, heading away from the exit; the half turn undoes the "backwards"
    S = rays((-(x - DX[h]), -(y - DY[h]), h), J(full), -hi + 20, -lo - 20); T = {(-u, r) for u, r in M}
    bad = sum(c != ('LR' if k in T else 'RL')[i % 2] for k, z in S.items() for i, c in enumerate(z))
    out = {k for k, z in S.items() if (len(z) % 2) ^ (k in T)}
    return ok, len(M), bad, len(out)

def corners(T):                     # cyclic corner word, L or R: growth of every wall per generation
    return [{'LL': 4, 'LR': 0, 'RL': 0, 'RR': -4}[T[i] + T[(i + 1) % len(T)]] for i in range(len(T))]

WHITE = ['RRRLRLLLLRRRRLRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRRRRLLLLRLR', 'LRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRRRRLLLLRLR', 'RRRLRLLLLRRRRLRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRRRRLLLLRLR']
if __name__ == '__main__':
    rng = random.Random(1)
    f = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../r5-five-laps/parts/all-parts.json')
    P = [[((l['x'], l['y'], HEAD[l['heading']]), l['word']) for l in M['lanes']] for M in json.load(open(f))['modules']]
    print('same parity x+y+heading in every part:', all(len({sum(p) % 2 for p, _ in L}) == 1 for L in P))
    print('1 order, five-lap parts:', law_order(P, [0, 1, -1, 7, -40], 1100))
    R = []
    while len(R) < 300:
        L = []
        while len(L) < 2:
            x, y, h = rng.randrange(-20, 21), rng.randrange(-20, 21), rng.randrange(2); x += (x + y + h) % 2
            w = ''.join(rng.choice('RL') for _ in range(rng.randrange(1, 80)))
            if end((x, y, h), w)[2] < 2: L.append(((x, y, h), w))
        if L[0][0][2] == L[1][0][2] and end(*L[0])[2] == end(*L[1])[2]: R.append(L)
    print('1 order, random pairs:', law_order(R, range(-8, 9), 40))
    b = [law_ports(L) for L in P]; print('3 ports, five-lap parts hold:', all(x for x, _ in b), 'b of the parts', [y for _, y in b], 'sum mod 2', sum(y for _, y in b) % 2)
    print('3 ports, random bundles hold:', all(law_ports(L)[0] for L in R))
    for T in ('LLLL', 'RLLLLL', 'RLRLLLLL', 'RLLRLLLL'): print('4 corners', T, 'wall growth', corners(T), 'total', sum(corners(T)))
    print('5 J(V) is a cyclic shift of V:', J(V) in V + V)
    for w in WHITE: print('5 white detour of', len(w), 'steps: legal on white %s, rays left %d, conflicts of the eraser %d, rays left after it %d' % law_eraser((0, 0, 0), w))
