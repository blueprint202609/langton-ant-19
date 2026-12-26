#!/usr/bin/env python3
"""Exact finite check of early alignment of the two ordinary spirals."""
from verify_deletions import Ant, ELEVEN, TEN
import json

def run(a,n):
    for _ in range(n): a.step()
def pose(a): return a.x,a.y,a.d
a,b=Ant(ELEVEN),Ant(TEN)
run(a,1671);run(b,1659)
assert pose(a)==pose(b)==(2,7,1)
only_a=a.black-b.black
only_b=b.black-a.black
assert only_a=={(1,7)}
assert only_b=={(1,5),(2,5),(3,7),(4,7)}
diff=only_a|only_b
prefix=set()
for _ in range(11623-1671):
    prefix.add((a.x,a.y))
    a.step()
assert not diff & prefix
assert pose(a)==(-26,17,3)
reads=set()
for _ in range(3760):
    reads.add((a.x,a.y))
    a.step()
assert len(reads)==1349 and pose(a)==(-30,21,3)
def f(v,lo,hi):
    return v+4 if v<lo else v-4 if v>=hi else v
def fold(z):
    return f(z[0],0,6),f(z[1],-5,13)
for z in diff:
    seen=set()
    while z not in seen:
        assert z not in reads
        seen.add(z)
        z=fold(z)
print(json.dumps({'time11':1671,'time10':1659,'pose':[2,7,1],
    'eleven_only':sorted(only_a),'ten_only':sorted(only_b),
    'read_count_lap0':len(reads),'every_difference_avoids_prefix_and_all_fold_iterates':True},indent=2))
