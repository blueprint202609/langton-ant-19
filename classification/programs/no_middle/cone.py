# 無限個の黒マスを許すと「中間」が作れることの検査。imfinn さんの5行タイル(TilePassage.lean, stack.js)を、幅を変えながら積む。
import sys, math
def tile(n): return [23,9]*(n+1)+[17,7,11]+[13,21]*n+[22]
def cost(n): return 8*n*n+52*n+64
def build(ns):            # ns[0]:層0(西向き), ns[i]:層2i-1(東向き)と2i(西向き)。西端は x=8 でそろえる
    S=set(); lay=[ns[0]]+[n for n in ns[1:] for _ in (0,1)]
    for i,n in enumerate(lay):
        w=4*n+6; m=tile(n)
        for x in range(w):
            for y in range(5):
                if m[x]>>y&1: S.add((8+(w-1-x if i%2 else x), 5*i+(4-y if i%2 else y)))
        if i==len(lay)-1: break
        if i%2==0: S|={(7,5*i+4),(7,5*i+5)}
        else:
            S|={(w+8,5*i+1),(w+8,5*i+8)}|{(w+9,5*i+1+j) for j in range(1,7)}
    return S,lay
def run(ns):
    S,lay=build(ns); w0=4*lay[0]+6
    x,y,d=w0+7,3,2; dx=[1,0,-1,0];dy=[0,1,0,-1]; x0,y0=x,y
    T=sum(map(cost,lay))+sum(6 if i%2==0 else 14 for i in range(len(lay)-1))
    R=0; marks=[]; nxt=[]; acc=0
    for i,n in enumerate(lay): acc+=cost(n); nxt.append(acc); acc+=6 if i%2==0 else 14
    k=0
    for t in range(1,T+1):
        b=(x,y) in S
        d=(d+(1 if b else 3))%4
        S.symmetric_difference_update([(x,y)])
        x+=dx[d];y+=dy[d]
        R=max(R,abs(x-x0),abs(y-y0))
        if t==nxt[k]:
            exp=(7,5*k+3,2) if k%2==0 else (4*lay[k]+6+8,5*k+1,0)
            assert (x,y,d)==exp,(k,(x,y,d),exp); marks.append((t,R)); k+=1
            if k==len(nxt): break
    return marks
if __name__=='__main__':
    for beta in (0,.25,.5,1,2):
        J=int({0:60,.25:45,.5:36,1:22,2:9}[beta]); ns=[1]+[max(1,round(j**beta)) for j in range(1,J)]
        if beta==0: ns=[1]*J
        m=run(ns); th=1/(2*beta+1) if beta<=1 else beta/(2*beta+1)
        a,b=m[len(m)//2],m[-1]; print('beta',beta,'層',len(m),'t',b[0],'R',b[1],'局所指数 %.3f 理論 %.3f'%(math.log(b[1]/a[1])/math.log(b[0]/a[0]),th),flush=True)
