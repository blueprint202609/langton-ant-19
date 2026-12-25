# 実際の軌道で、V の壁が内側へ戻るか (W′ が破れるか) を調べる。
# 壁 = V を k 回以上くり返す区間。向き d (32 歩のずれ)、外向き n (進む向きの右)、位置 b = 区間のマスの n·p の最大、
# 壁に沿った範囲 [lo, hi]。同じ向きで、沿った範囲が 32 マス以上重なり、横に 12 マス以内の、前の壁と比べる。
import sys, os, json
ROOT=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../..')
sys.path.insert(0,ROOT)  # programs/ の ant.py と libsim.so を使う
import ant
from collections import Counter
def walls(cells,T,start,k=4):
    t,fin,(px,py)=ant.run(cells,T,start,pos=True)
    out=[]
    for s,c in ant.runs(t,k):
        e=s+32*c
        dx=int(px[s+32]-px[s]); dy=int(py[s+32]-py[s])
        ux,uy=dx//4,dy//4; nx,ny=uy,-ux   # 右
        al=[int(px[j])*ux+int(py[j])*uy for j in range(s,e)]
        lat=[int(px[j])*nx+int(py[j])*ny for j in range(s,e)]
        out.append(dict(s=s,d=(dx,dy),b=max(lat),lo=min(al),hi=max(al)))
    return t,out
def check(cells,T,start):
    t,W=walls(cells,T,start)
    dist=Counter(); inward=[]
    for i,w in enumerate(W):
        best=None
        for j in range(i-1,-1,-1):
            v=W[j]
            if v['d']!=w['d']: continue
            ov=min(v['hi'],w['hi'])-max(v['lo'],w['lo'])
            if ov<32 or abs(v['b']-w['b'])>12: continue
            if best is None: best=v
            if v['b']>w['b']: inward.append((w['s'],w['b'],v['s'],v['b']))
        if best is not None: dist[w['b']-best['b']]+=1
    return len(t),len(W),dist,inward
if __name__=='__main__':
    T=int(sys.argv[2]); which=sys.argv[1]
    if which=='boards':
        bs=json.load(open(ROOT+'/boards.json'))
        lo,hi=int(sys.argv[3]),int(sys.argv[4])
        tot=Counter(); bad=0
        for B in bs[lo:hi]:
            n,nw,dist,inw=check([tuple(c) for c in B['cells']],T,tuple(B['start']))
            tot.update(dist)
            if inw: bad+=1; print(B['name'],'内側へ戻る壁',len(inw),inw[:3])
        print(f"板 {lo}..{hi}: 前の壁との差の分布 {dict(sorted(tot.items()))}、内側へ戻る壁のある板 {bad}")
    else:
        B=json.load(open(which))
        cells=[tuple(c) for c in B['black']]; h=B['heading']
        n,nw,dist,inw=check(cells,T,(B['ant'][0],B['ant'][1],h))
        print(which.split('/')[-1],'歩',n,'壁',nw,'差',dict(sorted(dist.items())),'内側へ戻る',len(inw),inw[:5])
