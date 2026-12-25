# 角を何周も通す。周 n で A は枠 Af[n] の壁で来て、B の枠 Bf[n] の帯にのって出るべき。
# 帯の初めの置き方は Abands, Bbands。各周の後の盤をそのまま次の周に使う。
from corner import *
def startA(blk,f,x0):
    # A の枠 f の壁を、x≈x0 から始める。出発より前の歩の跡を反転する
    j0=-((x0-f[0])//4); t0=32*j0
    for t in range(t0-32*80,t0):
        x,y=P(t); c=(x+f[0],y+f[1])
        blk^={c}
    x,y=P(t0); return (x+f[0],y+f[1],0)
def classify2(blk,start,T,target,steps):
    t,fin,(px,py),board=ant.run(list(blk),steps,start,pos=True,board=True)
    rs=ant.runs(t,6); ok=None
    for s,c in rs:
        dx=int(px[s+32]-px[s]); dy=int(py[s+32]-py[s])
        if (dx,dy)==(0,-4):
            pts={(int(px[j]),int(py[j])) for j in range(s,s+32*c)}
            ok=('ok' if pts<=trailB(target,T,250) else 'other'),c
            break
    return ok,board
def multipass(Abands,Bbands,Af,Bf,T,mA,mB,F,npass,x0=None,steps=6000):
    blk=set()
    for x in range(T[0]+mA, T[0]+mA+700):
        for y in range(-40,10):
            if any(inA((x,y),f) for f in Abands): blk.add((x,y))
    for y in range(T[1]-mB-700, T[1]-mB+1):
        for x in range(T[0]-10,T[0]+40):
            if any(inB((x,y),f,T) for f in Bbands): blk.add((x,y))
    blk^=set(F)
    if x0 is None: x0=T[0]+mA+200
    for n in range(npass):
        st=startA(blk,Af[n],x0)
        r,board=classify2(blk,st,T,Bf[n],steps)
        if not r or r[0]!='ok': return n,r
        blk=board
    return npass,'all'
def seqs(cyc,start,n):
    out=[start]
    for i in range(n-1):
        d=cyc[i%len(cyc)]; a,b=out[-1]; out.append(((a+d[0])%4,b+d[1]))
    return out
if __name__=='__main__':
    import sys
    # r=1 の確かめ: 帯1本ずつ、角は白。8周
    from collections import Counter
    res=Counter()
    for Tx in range(-6,8):
        for Ty in range(-6,8):
            for mA in (0,2,4):
                for mB in (0,2,4,6):
                    T=(Tx,Ty); n=8
                    r=multipass([(0,0)],[(0,0)],seqs([(2,2)],(0,0),n),seqs([(2,2)],(0,0),n),T,mA,mB,[],n)
                    res[r[0]]+=1
                    if r[0]==n: print('8周通る',T,mA,mB)
    print(sorted(res.items()))
