# 見込みのある変更 (次の周に2回以上内側へ戻ったもの) に、角の近くの2マス目の反転を足す。
import json, sys
from batch import *
from base import board as board_n
L=[json.loads(l) for l in open('r2.jsonl')]
def alt(x): return sum(1 for a in x['seq'][1:] if a[1]<0)
P=[x for x in L if 'seq' in x and alt(x)>=2 and not (x['src']=='js' and x['idx']==45)]
part=int(sys.argv[1]); P=P[part::3]
cache={}
tries=0; out=[]
for x in P:
    key=(x['src'],x['idx'],x['t0'])
    if key not in cache:
        if x['src']=='ten': cells=board10(x['idx']); start=(0,0,0)
        else: B=board_n(x['idx']); cells=[tuple(c) for c in B['cells']]; start=tuple(B['start'])
        t,fin,(px,py),board=ant.run(cells,x['t0'],start,pos=True,board=True)
        W=walls_of(t,px,py); i=max(j for j,w in enumerate(W) if w['s']<x['t0']); ja=prev_same(W,i)
        cache[key]=(board,fin,W[ja+1])
    board,fin,Bp=cache[key]
    g=((2+x['d'][0])%4,2+x['d'][1]); corner=Bp['p']
    base=set(board)|band_cells(Bp,g,Bp['lo']-2,Bp['hi']+x['e']); base^={tuple(x['flip'])}
    for dx in range(-6,7):
        for dy in range(-6,7):
            f=(corner[0]+dx,corner[1]+dy)
            if f==tuple(x['flip']): continue
            bd=set(base); bd^={f}; tries+=1
            t2,Wn=walls_after(bd,fin,30000); sq=track(Wn,Bp)
            if sq and sq[0]==g:
                t3,Wn3=walls_after(bd,fin,400000); sq3=track(Wn3,Bp)
                r=dict(x,flip2=f,seq=sq3[:12],highway=ant.highway(t3),steps=len(t3))
                if not r['highway'] or alt(r)>=3: print(json.dumps(r),flush=True)
print(json.dumps(dict(part=part,tries=tries,variants=len(P))),flush=True)
