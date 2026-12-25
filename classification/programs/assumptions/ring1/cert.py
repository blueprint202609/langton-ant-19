# 解なしの証明書: 32歩の部分集合 y で、許すずらしの列 (各歩の vis の偶奇) との内積がどれも偶数、
# 右辺 (曲がり方 - 自分の前の訪問) との内積が奇数になるもの。
from auto import cells, own, letters, vis
A=[(da,db) for da in range(4) for db in range(-4,5)]
def solve_gf2(eqs, n):
    # eqs: (mask, val)。mask·y = val を解く
    rows=[list(e) for e in eqs]; piv=[]; r=0
    for c in range(n):
        pr=next((i for i in range(r,len(rows)) if rows[i][0]>>c&1),None)
        if pr is None: continue
        rows[r],rows[pr]=rows[pr],rows[r]
        for i in range(len(rows)):
            if i!=r and rows[i][0]>>c&1: rows[i][0]^=rows[r][0]; rows[i][1]^=rows[r][1]
        piv.append(c); r+=1
    if any(m==0 and v for m,v in rows): return None
    y=0
    for i,c in enumerate(piv):
        if rows[i][1]: y|=1<<c
    return y
def cert(Y):
    cols=[sum((vis(x-da,y-db)%2)<<i for i,(x,y) in enumerate(cells)) for (da,db) in Y]
    rhs=sum(((letters[s]-own[s])%2)<<s for s in range(32))
    y=solve_gf2([(c,0) for c in cols]+[(rhs,1)],32)
    if y is not None:
        dot=lambda a,b: bin(a&b).count('1')%2
        assert all(dot(y,c)==0 for c in cols) and dot(y,rhs)==1
    return y
if __name__=='__main__':
    for name,Y in [('Δb≥1',[s for s in A if s[1]>=1]),('Δb≤-3',[s for s in A if s[1]<=-3]),('Δb≤-2',[s for s in A if s[1]<=-2])]:
        v=cert(Y); print(name, [i for i in range(32) if v>>i&1] if v is not None else '証明書なし (解がある)')
