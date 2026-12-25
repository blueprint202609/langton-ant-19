# V の壁1枚 = 黒8マスの帯 B を (沿って2, 外へ2) だけ動かす操作、の検査。座標は (沿った位置 mod 4, 外向きの行)
import itertools
V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
D=[(0,1),(1,0),(0,-1),(-1,0)]
x=y=h=0;P=[]
for r in range(9):
    for c in V:
        P.append((x,y,c)); h=(h+(1 if c=='R' else 3))%4; x+=D[h][0]; y+=D[h][1]
N={};cnt={}
for t in range(160,192):
    a,b,c=P[t]; own=sum(1 for u in range(t) if P[u][:2]==(a,b)); k=(a%4,b); v=((c=='L')+own)%2
    assert N.get(k,v)==v; N[k]=v; cnt[k]=cnt.get(k,0)+1
assert all(v%2==1 for v in cnt.values())            # どの踏むマスも奇数回 = 色が反転
def sh(S,da,db): return frozenset(((a+da)%4,b+db) for a,b in S)
B=frozenset(k for k in N if N[k]); W=frozenset(k for k in N if not N[k])
assert W==sh(B,2,2)                                  # 白であるべきマス = 帯の行き先
print('1: wall = move the 8-cell band B by (2,2): ok, B =',sorted(B))
near=[(a,b) for a in range(4) for b in range(-6,7)]
# B に触れる帯の、互いに交わらず W を避ける集まりをすべて調べる
cand=[p for p in near if not sh(B,*p)&W and sh(B,*p)&B]
mix=0;full=0
for n in range(0,5):
    for s in itertools.combinations(cand,n):
        T=[sh(B,*p) for p in s]
        U=frozenset().union(*T) if T else frozenset()
        if len(U)!=8*n: continue
        if (0,0) in s: assert s==((0,0),); full+=1; continue
        used=B-U; made=U-B                            # 使ったはみ出しマス, 新しくできるはみ出しマス
        assert used                                   # B がほかの帯だけで埋まることはない
        assert len(made)<=len(used) and (not made or max(b for a,b in made)<max(b for a,b in used)), (s,used,made)
        mix+=1
print('2: B is never filled by other bands; every mixed case (',mix,') does not raise the number or height of leftover cells: ok')
