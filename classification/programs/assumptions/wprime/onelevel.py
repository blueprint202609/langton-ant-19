# 前の壁 (触れるもの) が、外向きの位置 Δb ごとに高々1枚のとき、正しく V を歩ける並びをすべて数える。
import itertools
from auto import cells, own, letters, vis
def mask(da,db): return sum(((vis(x-da,y-db)%2)<<s) for s,(x,y) in enumerate(cells))
rhs=sum((((letters[s]-own[s])%2)<<s) for s in range(32))
levels=list(range(-4,5))
opts={db:[None]+[a for a in range(4) if not (db==0 and a==0)] for db in levels}
M={(a,db):mask(a,db) for db in levels for a in range(4)}
sols=[]
for choice in itertools.product(*[opts[db] for db in levels]):
    v=0
    for db,a in zip(levels,choice):
        if a is not None: v^=M[(a,db)]
    if v==rhs: sols.append(tuple(zip(levels,choice)))
print("解の数",len(sols))
from collections import Counter
c=Counter()
for s in sols:
    for db,a in s:
        if a is not None: c[(a,db)]+=1
print("各ずらしを含む解の数", sorted(c.items(), key=lambda t:(t[0][1],t[0][0])))
print("(2,-2) を含まない解:")
for s in sols:
    d=dict(s)
    if d[-2]!=2: print("  ",[(a,db) for db,a in s if a is not None])
