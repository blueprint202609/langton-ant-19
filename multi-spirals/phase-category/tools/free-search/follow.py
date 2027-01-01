#!/usr/bin/env python3
"""Finds the three W followers of the 104/71-step exchange again. Each follower is searched freely over the trail left before it,
the trail it has to leave is prescribed, and its word is read off and checked. Well under a minute for one word set.
Usage: g++ -O3 -march=native -fopenmp -std=c++17 -w -o joint33 joint33.cpp && python3 follow.py [number of the word set, 0..7]"""
import json, os, subprocess, sys, tempfile
from collections import Counter
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import rec
V = rec.V; H = {'W': 0, 'N': 1}

def trail(L):
    C = Counter()
    for l in L:
        h = H[l['heading']]; d = ((-4, 0), (0, 4))[h]; x, y = l['x'] - 120 * d[0], l['y'] - 120 * d[1]
        for c in V * 120 + l['word'] + V * 120:
            C[x - y, y & 1] += 1; h = (h + (1 if c == 'R' else 3)) % 4; x += rec.DX[h]; y += rec.DY[h]
    return {k for k, n in C.items() if n % 2 and -200 < k[0] < 200}

text = lambda t: ''.join('%d %d\n' % k for k in sorted(t))
S = json.load(open(os.path.join(here, 'swap-three-west-followers.json')))[int(sys.argv[1]) if len(sys.argv) > 1 else 3]['lanes']
with tempfile.TemporaryDirectory() as tmp:
    for k in (2, 3, 4):
        before, after = trail(S[:k]), trail(S[:k + 1])
        right = max(6, 30 - max(before)[0]); left = max(12, min(before)[0] - min(after)[0] + 10)
        out, paths = os.path.join(tmp, 'out'), os.path.join(tmp, 'p%d' % k); open(out, 'w').write(text(after))
        env = dict(os.environ, VB='1', EN='W', EX='W', TV='17', OUT=out, OUTL='1', PATHS='60', PATHF=paths, LAYDIR=tmp)
        proc = subprocess.run([os.path.join(here, 'joint33'), '1', str(right), str(left), '23,13', '3e8'], input=text(before), capture_output=True, text=True, env=env)
        if proc.returncode != 0:
            sys.exit('UNKNOWN: follower %d search failed with status %d' % (k-1, proc.returncode))
        r = proc.stdout
        if not os.path.exists(paths): sys.exit('follower %d not found: %s' % (k - 1, r.splitlines()[-2:]))
        found = {}
        for P in rec.load(paths):
            w, o = rec.build(P, 0, frozenset(before))
            if w and o == after: found[w[0][3]] = 1
        if not found:
            sys.exit('UNKNOWN: follower %d had no independently replayable witness' % (k-1))
        print('follower %d: %d rays before, %d after, %d legal word(s) read off, recorded %d-step word among them: %s'
              % (k - 1, len(before), len(after), len(found), len(S[k]['word']), any(S[k]['word'] in w for w in found)), flush=True)
