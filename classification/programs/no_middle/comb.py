# 抽象的な道(アリではない)で、imfinn さんの「切り口の記録」の数え方が見分けられないもの。
# 毎歩、横と縦を交互に動く。各切り口 x=c の「前向きの通過」の記録(差の列)が、どの2つも違うことを確かめ、
# 距離 r に届く歩数 τ(r) を r log2 r と比べる。
import random, sys, math
def build(G, L, seed=1):
    rnd=random.Random(seed); Y=[2*rnd.randint(0,1) for _ in range(G+2)]
    x,y=0,0; path=[(0,0)]; parity=[0]   # parity: 次の動きが横(0)か縦(1)か
    def mv(dx,dy):
        nonlocal x,y; x+=dx;y+=dy; path.append((x,y))
    def horiz(dx,target):
        # 縦を1歩はさんでから横に1歩。縦は目標の行とその1つ上を行き来する
        mv(0, 1 if y<=target else -1) if True else None
        mv(dx,0)
    tgt=Y[0]
    for s in range(1,G+1):
        # 西へ L+1、行を Y[s] に変え、東へ s+1 まで
        for _ in range(L+1): horiz(-1,tgt)
        tgt=Y[s]
        while x < s: horiz(1,tgt)
    return path
def check(path):
    hist={}; cur={}; first={}; seen={}
    for i in range(len(path)-1):
        (a,b),(c,d)=path[i],path[i+1]
        assert abs(a-c)+abs(b-d)==1
        if i: assert (a==c)!=(path[i-1][0]==a)   # 横と縦が交互
        if c==a+1 and a>=0:  # 切り口 a の前向きの通過(出発点より手前の切り口は数えない)
            l=cur.get(a)
            if l is None: cur[a]=((),(a,b)); key=()
            else:
                g,p=l; key=g+((b-p[1]),); cur[a]=(key,(a,b))
            # ほかの切り口の今の記録と同じなら「衝突」
            if key in seen and seen[key]!=a and cur[seen[key]][0]==key: return ('衝突',a,seen[key],i,key[:12])
            seen[key]=a
    return None
for G in (200,1000,4000,16000):
    L=int(2*math.log2(G))+4
    p=build(G,L); bad=check(p)
    tau={}; 
    for t,(x,y) in enumerate(p):
        r=max(abs(x),abs(y))
        if r not in tau: tau[r]=t
    r=G; print('G',G,'L',L,'衝突',bad,'τ(r)',tau[r],'τ(r)/(r log2 r) %.2f'%(tau[r]/(r*math.log2(r))),flush=True)
