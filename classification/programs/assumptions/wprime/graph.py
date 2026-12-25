# 窓 q の重なりのグラフ。節 = 最新の q 枚の壁の位置 (最新から見た相対位置 (a mod 4, b))。
# 辺 = 次の壁を置き、その壁が、触れる前の q 枚の跡の上で正しく V を歩けること (q 周より前の壁には触れないと仮定)。
# 再帰的な部分 (無限に続けられる節) を求め、その上の閉路の平均の速さを調べる。
import sys, itertools
from auto import cells, own, letters, vis
q=int(sys.argv[1]); D=int(sys.argv[2]); Wn=int(sys.argv[3])
def mask(da,db): return sum(((vis(x-da,y-db)%2)<<s) for s,(x,y) in enumerate(cells))
rhs=sum((((letters[s]-own[s])%2)<<s) for s in range(32))
M={(a,b):mask(a,b) for a in range(4) for b in range(-4,5)}
def touch(a,b): return M.get((a%4,b),0) if -4<=b<=4 else 0
steps=[(a,b) for a in range(4) for b in range(-D,D+1)]
# 節: q-1 個の古い壁の、最新の壁から見た相対位置 (古い順でなく新しい順)
rel=[(a,b) for a in range(4) for b in range(-Wn,Wn+1)]
def ok(prev):  # prev: 新しい壁から見た前の q 枚の相対位置
    v=0
    for (a,b) in prev: v^=touch(a,b)
    return v==rhs
nodes=list(itertools.product(rel,repeat=q-1))
succ={}
for nd in nodes:
    out=[]
    for (da,db) in steps:
        # 新しい壁は最新の壁から (da,db)。前の壁の新しい壁から見た位置
        prev=[((-da)%4,-db)]+[((a-da)%4,b-db) for (a,b) in nd]
        if any(abs(b)>Wn for (a,b) in prev[:q-1]): continue
        if any(p==(0,0) for p in prev): continue
        if ok(prev):
            out.append(((da,db),tuple(prev[:q-1])))
    succ[nd]=out
# 再帰部分: 後続も先行もある節を残す
alive=set(n for n in nodes if succ[n])
changed=True
while changed:
    changed=False
    pred=set()
    for n in alive:
        for _,m in succ[n]:
            if m in alive: pred.add(n if False else m)
    new=set(n for n in alive if n in pred and any(m in alive for _,m in succ[n]))
    if new!=alive: alive=new; changed=True
print(f"q={q} D={D} W={Wn}: 節 {len(nodes)}、無限に続く部分 {len(alive)}")
# 単純閉路を長さ L まで列挙し、平均の速さを集計
L=int(sys.argv[4]) if len(sys.argv)>4 else 6
from collections import Counter
sp=Counter(); ex={}
an=sorted(alive)
idx={n:i for i,n in enumerate(an)}
def dfs(start,cur,path,depth):
    for (d,m) in succ[cur]:
        if m not in alive: continue
        if m==start:
            cyc=path+[d]; s=sum(b for a,b in cyc); key=(len(cyc),s)
            sp[key]+=1; ex.setdefault(key,cyc)
        elif idx[m]>idx[start] and depth<L and m not in pathn:
            pathn.add(m); dfs(start,m,path+[d],depth+1); pathn.discard(m)
for st in an:
    pathn={st}; dfs(st,st,[],1)
for (l,s),c in sorted(sp.items()):
    print(f"  長さ {l} 外へ合計 {s} (平均 {s/l:.3f}) 閉路 {c} 例 {ex[(l,s)]}")
