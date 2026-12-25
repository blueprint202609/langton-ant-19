# (B) 単調とは限らない場合: 周期 p でくり返すずれ δ_1..δ_p (δa は 0..3、δb は -D..D) のすべてについて、
# 無限の過去をもつ壁の列で、どの壁も正しく V を歩けるかを調べる。b の平均の進みは 0 でないとする。
import sys, itertools
from auto import consistent
p=int(sys.argv[1]); D=int(sys.argv[2])
inc=[(a,b) for a in range(4) for b in range(-D,D+1)]
found=[]
def check(ds):
    G=sum(d[1] for d in ds)
    if G==0: return False
    # 壁 k = -K..p-1 の位置 (a は 4 で割った余り、b は整数)
    K=p*(4*D+12)//max(1,abs(G))*p+2*p+20
    T={0:(0,0)}
    for k in range(0,p): T[k+1]=((T[k][0]+ds[k%p][0])%4,T[k][1]+ds[k%p][1])
    for k in range(0,-K,-1): T[k-1]=((T[k][0]-ds[(k-1)%p][0])%4,T[k][1]-ds[(k-1)%p][1])
    for k in range(p):
        ws=[((T[j][0]-T[k][0])%4,T[j][1]-T[k][1]) for j in range(-K,k) if abs(T[j][1]-T[k][1])<=4]
        if not consistent(ws): return False
    return True
seen=set()
for ds in itertools.product(inc,repeat=p):
    # 巡回させたものは同じ
    key=min(tuple(ds[i:]+ds[:i]) for i in range(p))
    if key in seen: continue
    seen.add(key)
    if check(list(ds)): found.append(ds)
print('p=%d D=%d: 調べた列 %d、正しい列 %d'%(p,D,len(seen),len(found)))
for f in found: print('  ',f)
