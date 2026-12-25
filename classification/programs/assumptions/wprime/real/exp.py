# 実際の渦の盤面に、次の辺 B の外側の帯を足し、角 A→B でアリが足した帯にのるか (乗り換え) を調べる。
import sys, itertools
from base import *
def sh(S,d): return {((a+d[0])%4,b+d[1]) for a,b in S}
B0=set(Bset)
def overl(w,v):
    # 平面での沿った範囲の重なり
    a=[to_plane(w,(w['lo'],0)),to_plane(w,(w['hi'],0))]; b=[to_plane(v,(v['lo'],0)),to_plane(v,(v['hi'],0))]
    ax=0 if w['d'][0]!=0 else 1
    lo1,hi1=sorted(q[ax] for q in a); lo2,hi2=sorted(q[ax] for q in b)
    return min(hi1,hi2)-max(lo1,lo2)
def prev_same(W,i):
    for j in range(i-1,-1,-1):
        if W[j]['d']==W[i]['d'] and overl(W[j],W[i])>32: return j
    return None
def setup(cells,t0):
    t,fin,(px,py),board=ant.run(cells,t0,(0,0,0),pos=True,board=True)
    W=walls_of(t,px,py)
    # t0 で進行中の壁 (A)
    i=max(j for j,w in enumerate(W) if w['s']<t0)
    return W,i,fin,board
def deltas():
    out=[]
    U=sh(B0,(2,2))|sh(B0,(0,4))   # 次の壁の B と W
    for a in range(4):
        for b in range(1,10):
            g=((2+a)%4,2+b)
            if not (sh(B0,g)&U): out.append((a,b))
    return out
def band_cells(w,g,lo,hi):
    S=set()
    for x in range(lo,hi+1):
        for y in range(g[1]-6,g[1]+1):
            if (((x-g[0])%4),y-g[1]) in B0: S.add(to_plane(w,(x,y)))
    return S
def run_after(board,fin,T):
    t,f2,(px,py)=ant.run(list(board),T,fin,pos=True)
    return t,px,py
def first_new(Wn,ref,after=0):
    for w in Wn:
        if w['s']>=after and w['d']==ref['d'] and overl(w,ref)>16: return w
    return None
if __name__=='__main__':
    which=int(sys.argv[1]) if len(sys.argv)>1 else 0
    t0=int(sys.argv[2]) if len(sys.argv)>2 else 200000
    cells=board10(which)
    W,i,fin,board=setup(cells,t0)
    A=W[i]; ja=prev_same(W,i); Ap=W[ja]; Bp=W[ja+1]
    print('A',A['d'],'前の周のA',Ap['d'],'その次',Bp['d'], 'B は左回り' if Bp['d']==rot(A['d'],1) else '左角でない')
    # 変更なしの確かめ
    t,px,py=run_after(board,fin,30000); Wn=walls_of(t,px,py)
    nb=first_new(Wn,Bp); print('変更なしの次の B の枠 (前の周の B から)', rel(Bp,nb) if nb else None)
    res={}
    for d in deltas():
        g=((2+d[0])%4,2+d[1])
        for e in (-8,-6,-4,-2,0,2,4,6):
            bd=set(board)|band_cells(Bp,g,Bp['lo']-2,Bp['hi']+e)
            t,px,py=run_after(bd,fin,30000); Wn=walls_of(t,px,py)
            nb=first_new(Wn,Bp)
            r=rel(Bp,nb) if nb else None
            res[(d,e)]=r
            if r==g: print('乗り換え', d, e, r)
    from collections import Counter
    print(Counter(str(v) for v in res.values()))
