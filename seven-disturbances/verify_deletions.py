#!/usr/bin/env python3
"""Exact finite ray certificates for single-cell deletions (not Lean)."""
import json
D = ((0,1),(1,0),(0,-1),(-1,0))
ELEVEN = [(-2,1),(3,4),(4,4),(5,5),(4,7),(3,8),(4,8),(5,8),(5,9),(6,9),(5,10)]
TEN = [(-2,1),(3,4),(4,4),(5,5),(2,7),(4,7),(5,8),(5,9),(6,9),(5,10)]
NINE = [(-2,1),(3,4),(4,4),(5,5),(4,7),(5,10),(5,8),(2,7),(5,14)]
class Ant:
    def __init__(self, seed):
        self.black, self.x, self.y, self.d = set(seed), 0, 0, 0
    def step(self):
        p = self.x,self.y
        left = p in self.black
        self.black.symmetric_difference_update({p})
        self.d = (self.d + (-1 if left else 1)) % 4
        dx,dy = D[self.d]
        self.x += dx
        self.y += dy
        return 'L' if left else 'R'

def prove_highway(seed, phase=20000):
    s = Ant(seed)
    for _ in range(phase):
        s.step()
    initial = set(s.black)
    p = (s.x,s.y,s.d)
    reads, word = [], []
    for _ in range(104):
        reads.append((s.x,s.y))
        word.append(s.step())
    dx,dy = s.x-p[0],s.y-p[1]
    if s.d != p[2] or abs(dx) != 2 or abs(dy) != 2:
        return None
    shifted = {(x-dx,y-dy) for x,y in s.black}
    difference = initial ^ shifted
    # In the moving frame, the finite board after one period must
    # agree with the initial board everywhere on the forward read rays.
    # This exact condition is enough by induction for every future period.
    for x,y in difference:
        for u,v in reads:
            if (x-u) % dx == 0 and (x-u)//dx >= 0 and y-v == ((x-u)//dx)*dy:
                return None
    return {'from':phase,'shift':[dx,dy],'word':''.join(word),
            'difference_count':len(difference)}

assert set(TEN)==(set(ELEVEN)-{(3,8),(4,8)})|{(2,7)}
assert set(NINE)==(set(TEN)-{(5,9),(6,9)})|{(5,14)}
blank = prove_highway([])
assert blank
def deletions(seed):
    out = []
    for removed in seed:
        result = None
        for t in (20000,50000,100000,200000,500000,1000000):
            result = prove_highway(set(seed)-{removed},t)
            if result: break
        assert result and result['word'] in blank['word']*2, removed
        out.append({'removed':list(removed),**result})
    return out
if __name__=='__main__':
    print(json.dumps({'blank':blank,'eleven':deletions(ELEVEN),
                      'ten':deletions(TEN)},indent=2))
