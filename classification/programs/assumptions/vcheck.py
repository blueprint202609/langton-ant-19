# ASSUMPTIONS.ja.md の R2a, R2c, R3 で使う V の性質を確かめる。
V='RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'
# R3: V は短い語のくり返しではない
print('V は短い語のくり返しか:', any(V==V[:d]*(32//d) for d in range(1,32) if 32%d==0))
# R2c: V を1回歩いたときの、進む向きと横の広がり
x=y=0;dx,dy=0,1;pts=[(0,0)]
for c in V:
    dx,dy=(dy,-dx) if c=='R' else (-dy,dx); x+=dx;y+=dy; pts.append((x,y))
print('1回のずれ', pts[-1], '踏む x', sorted({p[0] for p in pts}), '踏む y', sorted({p[1] for p in pts}))
# R2a: V のくり返しは、同じ回の自分の跡だけ(はじめ白)では続かない
x=y=0;dx,dy=0,1;cnt={};bad=set()
for i,c in enumerate(V*40):
    k=cnt.get((x,y),0)
    if i>=320 and ((c=='L')!=(k%2==1)): bad.add(i%32)
    cnt[(x,y)]=k+1; dx,dy=(dy,-dx) if c=='R' else (-dy,dx); x+=dx;y+=dy
print('11回目以降に食い違う、V の中の位置', sorted(bad))
