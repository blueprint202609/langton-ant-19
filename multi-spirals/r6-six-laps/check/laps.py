# laps per generation, lap lengths, and the smallest period of the list of words.  usage: python3 laps.py N board.i32
import io,contextlib,sys
import numpy as np
src=open('prove.py').read().split("cells=np.fromfile")[0]
with contextlib.redirect_stdout(io.StringIO()): exec(src)
def passes(x,y):   # leftward crossings of the vertical split line above the horizontal one, one per lap
    m=np.flatnonzero((x[:-1]>=cx)&(x[1:]<cx)&(y[:-1]>cy)); g=[int(m[0])]; last=g[0]
    for k in map(int,m[1:]):
        if k-last>2000: g.append(k)
        last=k
    return g
a,b=passes(x0,y0),passes(x1,y1); L0,L1=len(t0),len(t1); L2=len(word(2)); print('generation',N+1,'laps',len(a),' generation',N+2,'laps',len(b)); w=word(0); print('R-L per generation',w.count('R')-w.count('L'),'(one left-hand lap = -4)')
x2,y2=path(word(2),(int(x1[-1]),int(y1[-1]),int(h1[-1])))[1:3]; c=passes(x2,y2)
la=[q-p for p,q in zip(a,a[1:]+[b[0]+L0])]; lb=[q-p for p,q in zip(b,b[1:]+[c[0]+L1])]
print('lap lengths, generation',N+1,la,'; growth to the next generation',[q-p for p,q in zip(la,lb)]); print('lap lengths carried back to generation 1',[p-N*(q-p) for p,q in zip(la,lb)])
S=[p[0] for p in parts]; n=len(S); D=S*2; print('words',n,'smallest cyclic period of the list',next(d for d in range(1,n+1) if D[d:d+n]==S))
