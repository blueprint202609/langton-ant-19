# 被覆と向きの補題のための有限検査 (GF(2))。
# 壁 k の条件: 32本の一次方程式 Σ_{Δ∈X} vis(cell_s - Δ) ≡ letter_s - own_s (mod 2)。
# X は、前の壁 (触れるもの) のずらしの、偶奇で数えた集合。前の壁がずらしの部分集合 Y にしかないとき、
# 解が Y の上にあるか (右辺が Y の列の張る空間に入るか) を調べる。
from auto import cells, own, letters, vis
def solvable(Y):
    cols=[[vis(x-da,y-db)%2 for (x,y) in cells] for (da,db) in Y]
    rhs=[(letters[s]-own[s])%2 for s in range(32)]
    # 行列 [cols | rhs] の掃き出し (列ベクトルを 32 ビットの整数に)
    vecs=[sum(b<<i for i,b in enumerate(c)) for c in cols]
    r=sum(b<<i for i,b in enumerate(rhs))
    basis=[]
    for v in vecs:
        for b in basis: v=min(v,v^b)
        if v: basis.append(v); basis.sort(reverse=True)
    for b in basis: r=min(r,r^b)
    return r==0
A=[(da,db) for da in range(4) for db in range(-4,5)]
print('前の壁がどこにあってもよい:', solvable(A))
print('前の壁がすべて右(外)にある (Δb≥1): 解あり =', solvable([s for s in A if s[1]>=1]))
print('前の壁が Δb≥0 だけ: 解あり =', solvable([s for s in A if s[1]>=0]))
print('前の壁が Δb≥0 か Δb=-4 だけ: 解あり =', solvable([s for s in A if s[1]>=0 or s[1]==-4]))
print('前の壁が Δb≥0 か Δb≤-3 だけ: 解あり =', solvable([s for s in A if s[1]>=0 or s[1]<=-3]))
print('前の壁が Δb≤-1 だけ (単調): 解あり =', solvable([s for s in A if s[1]<=-1]))
for t in range(0,5):
    Y=[s for s in A if s[1]<=-t-1]
    print('前の壁が Δb ≤ %d だけ: 解あり ='%(-t-1), solvable(Y), '(ずらしの数 %d)'%len(Y))
