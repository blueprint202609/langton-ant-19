# 乗り換えの角の探索 (1つの土台 = 盤面と時刻)。出力: 1行1変更。
# 変更: 次の辺 B (と、選べば今の辺 A) の外側に帯を1本足す。δ = 足す帯の、次の壁の帯からのずれ。e = 角の側の延ばし方。
# 乗り換え = 次の B の壁が足した帯にのる。のったら長く追い、次の周に内側へ戻るか、何周もつか、ハイウェイになるかを記録する。
import sys, json
from exp import *
def walls_after(bd,fin,T):
    t,px,py=run_after(bd,fin,T); return t,walls_of(t,px,py)
def track(Wn,Bp):
    seq=[]; last=Bp
    for w in Wn:
        if w['d']==Bp['d'] and overl(w,last)>16:
            seq.append(rel(last,w)); last=w
    return seq
def main(src,idx,t0,both,flips,out):
    if src=='ten': cells=board10(idx); start=(0,0,0)
    else:
        B=board(idx)
        cells=[tuple(c) for c in B['cells']]; start=tuple(B['start'])
    t,fin,(px,py),bd0=ant.run(cells,t0,start,pos=True,board=True)
    W=walls_of(t,px,py)
    i=max(j for j,w in enumerate(W) if w['s']<t0)
    A=W[i]; ja=prev_same(W,i)
    if ja is None or ja+1>=len(W): print(json.dumps(dict(src=src,idx=idx,t0=t0,err='no prev')),file=out); return
    Ap=W[ja]; Bp=W[ja+1]
    kind='左角' if Bp['d']==rot(A['d'],1) else ('継ぎ目' if Bp['d']==A['d'] else ('内向き' if Bp['d']==rot(A['d'],-1) else '?'))
    t2,Wn=walls_after(bd0,fin,40000); base=track(Wn,Bp)[:1]
    corner=Bp['p']
    tries=0;hits=0
    for d in deltas():
        g=((2+d[0])%4,2+d[1])
        for e in (-8,-6,-4,-2,0,2,4,6):
            extra=band_cells(Bp,g,Bp['lo']-2,Bp['hi']+e)
            if both:
                gA=((2+d[0])%4,2+d[1])
                extra|={c for c in band_cells(Ap,gA,A['lo'],Ap['hi']) if c not in set()}
            fl=[None]+([(corner[0]+x,corner[1]+y) for x in range(-6,7) for y in range(-6,7)] if flips else [])
            for f in fl:
                bd=set(bd0)|extra
                if f is not None: bd^={f}
                tries+=1
                t2,Wn=walls_after(bd,fin,30000)
                sq=track(Wn,Bp)
                if sq and sq[0]==g:
                    hits+=1
                    t3,Wn3=walls_after(bd,fin,400000)
                    sq3=track(Wn3,Bp)
                    print(json.dumps(dict(src=src,idx=idx,t0=t0,kind=kind,both=both,d=d,e=e,flip=f,seq=sq3[:12],highway=ant.highway(t3),steps=len(t3),walls=len(Wn3))),file=out,flush=True)
    print(json.dumps(dict(src=src,idx=idx,t0=t0,kind=kind,both=both,flips=flips,tries=tries,hits=hits,base=base)),file=out,flush=True)
if __name__=='__main__':
    src=sys.argv[1]; idx=int(sys.argv[2]); t0=int(sys.argv[3]); both=int(sys.argv[4]); flips=int(sys.argv[5])
    main(src,idx,t0,both,flips,sys.stdout)
