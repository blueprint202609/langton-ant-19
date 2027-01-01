import io,contextlib,numpy as np
src=open('prove.py').read().split("cells=np.load")[0]
with contextlib.redirect_stdout(io.StringIO()): exec(src)
w=word(0); print('turns per generation: R-L =',w.count('R')-w.count('L'),' (one left-hand lap = -4)')
def cross(n):
    global x0,y0
    if n==0: x,y=x0,y0
    else: x,y=x1,y1
    m=np.flatnonzero((x[:-1]>=cx)&(x[1:]<cx)&(y[:-1]>cy)); # leftward crossings of the vertical split line on the top side
    return [(int(t),int(y[t])) for t in m]
for n in (0,1):
    T=cross(n); g=[T[0]]; 
    for q in T[1:]:
        if q[0]-g[-1][0]>2000: g.append(q)
    print('generation',n,'top-side passes (step, height):',g)
    L=len(word(n)); t=[q[0] for q in g]; print('   lap lengths',[b-a for a,b in zip(t,t[1:]+[t[0]+L+(640 if 0 else 0)])],' height changes',[b-a for a,b in zip([q[1] for q in g],[q[1] for q in g][1:]+[g[0][1]+2])])
S=[p[0] for p in parts]; n=len(S); 
# smallest cyclic period of the list of non-wall words
D=(S*2); per=[d for d in range(1,n+1) if D[d:d+n]==S]; print('non-wall words',n,'smallest cyclic period of the list',per[0])
