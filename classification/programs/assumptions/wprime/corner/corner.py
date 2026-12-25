# 左角の探索の土台。上の辺 A を西へ進み、左の辺 B を南へ出る。
# 各辺の、壁の外側でない所は「黒の帯」(壁が通る前に黒であるべき8種類) の集まりと白だけ。角の近くは白と、有限個の黒 F。
# A の今の壁は帯 (0,0) を使う。出た後の南向きの V が、B のどの帯 (枠) を使っているかを調べる。
import sys, os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../..')); import ant   # programs/ の ant.py と libsim.so
V=ant.V
STEP=[(0,1),(1,0),(0,-1),(-1,0)]
def walk(n):
    x=y=0;h=0;P=[]
    for c in V*n:
        P.append((x,y)); h=(h+1)%4 if c=='R' else (h+3)%4; x+=STEP[h][0]; y+=STEP[h][1]
    return P
P0=walk(1)   # 1周期 (32 歩)
Bset={(0,-3),(1,-3),(2,-4),(2,-3),(2,-2),(3,-4),(3,-3),(3,-2)}
def P(t):
    j=t//32; x,y=P0[t%32]; return (x-4*j,y)
def inA(c,f):   # A の枠 f=(a,b) の帯に入るか
    x,y=c; return (((x-f[0])%4),y-f[1]) in Bset
def toB(c,T):  # 平面 → B の枠の座標
    x,y=c; return (y-T[1], -(x-T[0]))
def fromB(o,T):
    ox,oy=o; return (T[0]-oy, T[1]+ox)
def inB(c,f,T):
    ox,oy=toB(c,T); return (((ox-f[0])%4),oy-f[1]) in Bset
def build(Abands,Bbands,T,mA,mB,F,box=60):
    """Abands, Bbands: 枠のリスト。A の帯は x >= T[0]+mA、B の帯は y <= T[1]-mB だけに置く"""
    blk=set()
    for x in range(T[0]+mA, T[0]+mA+box*8):
        for y in range(-40,8):
            if any(inA((x,y),f) for f in Abands): blk.add((x,y))
    for y in range(T[1]-mB-box*8, T[1]-mB+1):
        for x in range(T[0]-8,T[0]+40):
            if any(inB((x,y),f,T) for f in Bbands): blk.add((x,y))
    blk^=set(F)
    # A の今の壁の、出発より前の歩の跡 (枠 (0,0))
    j0=-((box*8-40)//4); t0=32*j0
    for t in range(t0-32*80,t0):
        c=P(t)
        if c[0]>=T[0]+mA: blk^={c}
    x,y=P(t0)
    return blk,(x,y,0)
def trailB(f,T,n=400):
    S=set()
    for t in range(-32*n,32*n):
        x,y=P(t); S.add(fromB((x+f[0],y+f[1]),T))
    return S
def classify(cells,start,T,Bframes,steps=9000):
    t,fin,(px,py)=ant.run(list(cells),steps,start,pos=True)
    # 南向きの V の区間を探す
    rs=ant.runs(t,6)
    for s,c in rs:
        dx=int(px[s+32]-px[s]); dy=int(py[s+32]-py[s])
        if (dx,dy)==(0,-4):
            pts={(int(px[j]),int(py[j])) for j in range(s,s+32*c)}
            for name,f in Bframes:
                if pts<=trailB(f,T): return name,c
            return 'other',c
    return None,len(t)
if __name__=='__main__':
    # 確かめ: r=1、角に黒なし。T と余白をふって、B の外の帯 (0,0) にのるか
    from collections import Counter
    res=Counter()
    for Tx in range(-6,7):
        for Ty in range(-6,7):
            for mA in (0,2,4):
                for mB in (0,2,4,6):
                    T=(Tx,Ty)
                    cells,st=build([(0,0)],[(0,0)],T,mA,mB,[])
                    r=classify(cells,st,T,[('外',(0,0))])
                    res[r[0]]+=1
                    if r[0]=='外': print('のる',T,mA,mB,r)
    print(res)
