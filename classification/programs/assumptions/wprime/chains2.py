# perc の出力を読み、各重ね方を (2,2) の列に分けられるか、列の本数 r、速さ 2/r と合うかを調べる。
import sys,re
from collections import Counter
cnt=Counter(); bad=[]
for line in open(sys.argv[1]):
    ds=[tuple(map(int,m)) for m in re.findall(r"\((-?\d+),(-?\d+)\)",line)]
    if not ds: continue
    p=len(ds); T={0:(0,0)}
    for k in range(0,3*p): T[k+1]=((T[k][0]+ds[k%p][0])%4,T[k][1]+ds[k%p][1])
    for k in range(0,-400,-1): T[k-1]=((T[k][0]-ds[(k-1)%p][0])%4,T[k][1]-ds[(k-1)%p][1])
    gaps=[]; ok=True
    for k in range(p):
        par=[k-j for j in range(-400,k) if ((T[j][0]-T[k][0])%4,T[j][1]-T[k][1])==(2,-2)]
        if not par: ok=False; break
        gaps.append(min(par))
    G=sum(b for a,b in ds)
    if not ok: bad.append(ds); continue
    # 列: 各壁の親は min(par) 周前。r = 周期の中で親の周差が一定なら r
    key=(tuple(sorted(Counter(gaps).items())), G/p)
    cnt[key]+=1
print("親 (相対位置 (2,-2) の一番近い前の壁) の周差の組と速さ:")
for (g,s),c in sorted(cnt.items(),key=lambda t:-t[1]): print("  ",dict(g),"速さ",s,"個数",c)
print("親のない壁を含む重ね方",len(bad),bad[:5])
