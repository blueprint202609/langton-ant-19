import json,sys
from batch import *
from base import board as board_n
rows=[json.loads(l) for f in sys.argv[1:] for l in open(f) if '"highway": false' in l]
cache={}; res=[]
for x in rows:
    key=(x['src'],x['idx'],x['t0'])
    if key not in cache:
        B=board_n(x['idx']); cells=[tuple(c) for c in B['cells']] if x['src']=='js' else board10(x['idx']); start=tuple(B['start']) if x['src']=='js' else (0,0,0)
        t,fin,(px,py),board=ant.run(cells,x['t0'],start,pos=True,board=True)
        W=walls_of(t,px,py); i=max(j for j,w in enumerate(W) if w['s']<x['t0']); ja=prev_same(W,i)
        cache[key]=(board,fin,W[ja+1])
    board,fin,Bp=cache[key]
    g=((2+x['d'][0])%4,2+x['d'][1])
    bd=set(board)|band_cells(Bp,g,Bp['lo']-2,Bp['hi']+x['e']); bd^={tuple(x['flip'])}
    if 'flip2' in x: bd^={tuple(x['flip2'])}
    t2=ant.run(list(bd),8000000,fin)[0]
    res.append((ant.highway(t2),len(t2)))
print(len(rows),'件。800万歩までにハイウェイ',sum(r[0] for r in res),'最も遅いハイウェイの歩',max(r[1] for r in res if r[0]) if any(r[0] for r in res) else None,'ハイウェイでない',[r for r in res if not r[0]])
