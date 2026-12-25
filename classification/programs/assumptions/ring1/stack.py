# 壁 V の重ね方の有限検査 (GF(2) の一次方程式)。
# V^∞ の壁 W (両側無限) が読む色 = (それより前の同じ種類の壁の訪問回数の偶奇) + (自分の前の訪問の偶奇)。
# 前の壁は W を (Δa mod 4, Δb) ずらしたもので、Δb が -4..4 のものだけが W のマスに触れる。
# 偶奇だけが効くので、前の壁の集まりは、ずらし (Δa, Δb) の集合 X ⊆ {0..3}×{-4..4} (36元) の GF(2) の和で決まる。
import itertools
V='RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'
def walk(n):
    x=y=0; dx,dy=0,1; pos=[(0,0)]; 
    for c in V*n:
        dx,dy=(dy,-dx) if c=='R' else (-dy,dx); x+=dx; y+=dy; pos.append((x,y))
    return pos
N=60; pos=walk(N)   # 1回のずれは (-4,0)、横の行は y=-4..0
assert pos[32]==(-4,0)
# 全体の訪問回数 (真ん中の範囲で、両側無限とみなす)
from collections import Counter
cnt=Counter(pos[:-1])
mid=range(32*25,32*26)  # 真ん中の1周期
def P(x,y):  # 両側無限の V の跡の訪問回数の偶奇。x は 4 で割った余りを真ん中に合わせて読む
    xm=pos[32*25][0]
    xx=xm-((xm-x)%4)-8   # 真ん中付近の同じ余りの列
    return cnt[(xx,y)]%2
# 自分の前の訪問の偶奇
own=[]
for s in mid:
    c=pos[s]; k=sum(1 for t in range(s) if pos[t]==c); own.append(k%2)
letters=[1 if V[s%32]=='L' else 0 for s in mid]
cells=[pos[s] for s in mid]
shifts=[(da,db) for da in range(4) for db in range(-4,5)]
# 方程式: letters[s] = own[s] + Σ_{Δ∈X} P(cell - Δ)
rows=[]
for s in range(32):
    (x,y)=cells[s]
    coef=[P(x-da,y-db) for (da,db) in shifts]
    rhs=letters[s]^own[s]
    rows.append((coef,rhs))
# GF(2) の掃き出し
import copy
M=[r[0][:]+[r[1]] for r in rows]; n=len(shifts); piv=[]; r=0
for c in range(n):
    pr=next((i for i in range(r,len(M)) if M[i][c]),None)
    if pr is None: continue
    M[r],M[pr]=M[pr],M[r]
    for i in range(len(M)):
        if i!=r and M[i][c]: M[i]=[a^b for a,b in zip(M[i],M[r])]
    piv.append(c); r+=1
incons=any(all(v==0 for v in row[:-1]) and row[-1] for row in M)
print('階数',r,'解なし' if incons else '解あり', '自由度',n-r)
free=[c for c in range(n) if c not in piv]
# 特解 (自由変数 0)
part=[0]*n
for i,c in enumerate(piv): part[c]=M[i][-1]
print('特解 X =',[shifts[c] for c in range(n) if part[c]])
print('自由な ずらし:',[shifts[c] for c in free])
# 解空間の各元で、X に入るずらしを列挙 (自由度が小さければ)
if n-r<=16:
    sols=[]
    for bits in itertools.product([0,1],repeat=len(free)):
        x=part[:]
        for b,f in zip(bits,free):
            if b:
                x[f]^=1
                for i,c in enumerate(piv):
                    if M[i][f]: x[c]^=1
        sols.append(frozenset(shifts[c] for c in range(n) if x[c]))
    print('解の数',len(sols))
    for S in sorted(sols,key=lambda S:(len(S),sorted(S)))[:20]: print(sorted(S))

# 触れるかどうか: W と W+Δ が同じマスを踏むか
cellsW=set(pos[32*10:32*50])
def touch(da,db):
    return any(((x+da),(y+db)) in cellsW for (x,y) in pos[32*20:32*30])
print('触れるずらし (|Δb|≤4):')
for db in range(-5,6):
    print(db,[da for da in range(4) if touch(da,db)])
# 解空間の中で、Δb<0 のずらしだけからなる解
idx={s:i for i,s in enumerate(shifts)}
def solve_restricted(allowed):
    # allowed の中だけで解く
    cols=[idx[s] for s in allowed]
    A=[[rows[s][0][c] for c in cols]+[rows[s][1]] for s in range(32)]
    sols=[]
    for bits in itertools.product([0,1],repeat=len(cols)):
        ok=all((sum(a*b for a,b in zip(r[:-1],bits))%2)==r[-1] for r in A)
        if ok: sols.append(sorted(allowed[i] for i,b in enumerate(bits) if b))
    return sols
neg=[s for s in shifts if s[1]<0]
print('Δb<0 だけの解:',solve_restricted(neg))
nonpos=[s for s in shifts if s[1]<=0]
print('Δb≤0 だけの解 (数):',len(solve_restricted(nonpos)))
