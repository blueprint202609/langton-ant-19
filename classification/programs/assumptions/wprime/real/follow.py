# 乗り換えの見つかった変更を、長く動かして追う。
import sys
from exp import *
def follow(which,t0,d,e,T=600000,show=True):
    cells=board10(which); W,i,fin,board=setup(cells,t0)
    A=W[i]; ja=prev_same(W,i); Bp=W[ja+1]
    g=((2+d[0])%4,2+d[1])
    bd=set(board)|band_cells(Bp,g,Bp['lo']-2,Bp['hi']+e)
    t,px,py=run_after(bd,fin,T); Wn=walls_of(t,px,py)
    hw=ant.highway(t)
    # 辺 B の壁を順に: 前の周の B から見た枠
    seq=[]; last=Bp
    for w in Wn:
        if w['d']==Bp['d'] and overl(w,last)>16:
            seq.append((w['s'],rel(last,w),w['e']-w['s'])); last=w
    # 全体で内側へ戻る壁の数 (同じ向き、重なる前の壁より内)
    inward=0
    for a in range(len(Wn)):
        for b in range(a-1,max(-1,a-40),-1):
            if Wn[b]['d']==Wn[a]['d'] and overl(Wn[a],Wn[b])>32:
                if rel(Wn[b],Wn[a])[1]<0: inward+=1
                break
    if show:
        print('ハイウェイ', hw, '歩', len(t), '壁', len(Wn), '直前の同じ辺より内側の壁', inward)
        print('辺 B の壁の枠の列 (時刻, 前の B からの枠, 長さ):', seq[:16])
    return hw,inward,seq
if __name__=='__main__':
    follow(int(sys.argv[1]),int(sys.argv[2]),(int(sys.argv[3]),int(sys.argv[4])),int(sys.argv[5]))
