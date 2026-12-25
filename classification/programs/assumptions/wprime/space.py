# 1枚の壁が正しく V を歩けるための、前の壁のずらし集合 X (GF(2)) の解空間を調べる。
from auto import cells, own, letters, vis
A=[(da,db) for db in range(-4,5) for da in range(4)]
cols=[[vis(x-da,y-db)%2 for (x,y) in cells] for (da,db) in A]
rhs=[(letters[s]-own[s])%2 for s in range(32)]
n=len(A)
# 32 式: sum_j X_j cols[j][s] = rhs[s]
rows=[[cols[j][s] for j in range(n)]+[rhs[s]] for s in range(32)]
piv=[];r=0
for c in range(n):
    p=next((i for i in range(r,32) if rows[i][c]),None)
    if p is None: continue
    rows[r],rows[p]=rows[p],rows[r]
    for i in range(32):
        if i!=r and rows[i][c]: rows[i]=[a^b for a,b in zip(rows[i],rows[r])]
    piv.append(c); r+=1
assert all(rows[i][n]==0 for i in range(r,32)), "解なし"
free=[c for c in range(n) if c not in piv]
print("ずらし",n,"階数",r,"自由",len(free))
# 各座標が解空間で定数か
part=[0]*n
for i,c in enumerate(piv): part[c]=rows[i][n]
def coord_const(c):
    if c in free: return None
    i=piv.index(c)
    if any(rows[i][f] for f in free): return None
    return rows[i][n]
for c in range(n):
    v=coord_const(c)
    if v is not None: print("定数", A[c], v)
# 核 (列の和が0になる集合) の基底
print("核の基底:")
for f in free:
    vec=[0]*n; vec[f]=1
    for i,c in enumerate(piv):
        if rows[i][f]: vec[c]=1
    print("  ",[A[j] for j in range(n) if vec[j]])
print("特解:",[A[j] for j in range(n) if part[j]])
