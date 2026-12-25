# 同じ種類の壁の重なり方の有限検査。
# 壁はどれも、V を両側に無限にくり返した道 W を (a, b) ずらしたもの (a は 4 で割った余り)。
# 壁 k が正しく V を歩けるのは、それより前の壁のうち W+T_k のマスに触れるもの全部の訪問回数と、
# 自分の前の訪問回数の偶奇が、どの歩でも V の曲がり方と合うとき。
# (A) 単調な場合: 新しい壁はそれまでのどの壁より外 (b が大きい)。前の壁で触れうるのは Δb = -4..-1 だけ。
#     状態 = Δb = -1..-4 それぞれの壁の a (なければ None)。625 状態の有限の遷移を全部調べる。
import itertools, sys
from collections import Counter
V='RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'
def walk(n):
    x=y=0; dx,dy=0,1; pos=[(0,0)]
    for c in V*n:
        dx,dy=(dy,-dx) if c=='R' else (-dy,dx); x+=dx; y+=dy; pos.append((x,y))
    return pos
pos=walk(80)
cnt=Counter(pos[:-1])
MID=32*40
mid=list(range(MID,MID+32))
cells=[pos[s] for s in mid]
own=[sum(1 for t in range(s) if pos[t]==pos[s])%2 for s in mid]
letters=[1 if V[s%32]=='L' else 0 for s in mid]
def vis(x,y):   # 両側無限の W の (x,y) の訪問回数 (真ん中付近で数える)
    xm=pos[MID][0]; xx=xm-((xm-x)%4)
    return cnt[(xx,y)]
def consistent(walls):
    # walls: 前の壁のずらし (da, db) のリスト (重複あり)
    for s in range(32):
        x,y=cells[s]
        par=own[s]
        for (da,db) in walls: par+=vis(x-da,y-db)
        if par%2!=letters[s]: return False
    return True
if __name__=='__main__':
    print('前の壁なしで V を歩けるか:',consistent([]))
    # (A) 単調
    opts=[None,0,1,2,3]
    states=list(itertools.product(opts,repeat=4))   # 添字 j は Δb = -(j+1)
    def walls_of(st): return [(st[j],-(j+1)) for j in range(4) if st[j] is not None]
    good=[st for st in states if consistent(walls_of(st))]
    print('単調: 前の壁の並びとして正しい状態',len(good))
    for st in good: print('  ',walls_of(st))
    # 遷移: 今の壁を (0,0) とし、次の壁を (da,db) (db>=1) に置く。次から見た前の壁は、今の状態の壁と今の壁を (-da,-db) ずらしたもの
    edges={}
    for st in good:
        for da in range(4):
            for db in range(1,6):
                nw=[((a-da)%4,b-db) for (a,b) in walls_of(st)]+[((-da)%4,-db)]
                nw=[w for w in nw if w[1]>=-4]
                ns=[None]*4
                for (a,b) in nw: ns[-b-1]=a
                ns=tuple(ns)
                if ns in good: edges.setdefault(st,[]).append(((da,db),ns))
    # 無限に続く道 = 正しい状態の中の閉路
    alive=set(good)
    changed=True
    while changed:
        changed=False
        for st in list(alive):
            if not any(ns in alive for (_,ns) in edges.get(st,[])):
                alive.discard(st); changed=True
    print('無限に続けられる状態',[walls_of(s) for s in alive])
    for st in alive:
        print('  ',walls_of(st),'→',[(d,walls_of(ns)) for (d,ns) in edges.get(st,[]) if ns in alive])
