from collections import Counter
from hidden import *
import bisect, known as KN
def tf_streak(t,px,py,F):
    "table-free: consecutive corners after step `last` whose exit wall lies 2 outside and 2 (mod 4) along the wall one lap earlier"
    d=K.runs(t); best=g=0; cs=[]
    for (a,k),(b,_) in zip(d,d[1:]):
        w=t[a+32*k:b]
        if not KN.name(w): cs.append(None); continue
        if len(w)>1200: cs.append(None); continue
        q=norm(disp(w)[2])
        if q==0: continue
        if q!=1: cs.append(None); continue
        # direction of the new wall
        dx,dy=int(px[b+32]-px[b]),int(py[b+32]-py[b]); cs.append((int(px[b]),int(py[b]),(dx//4,dy//4),a+32*k))
    for i in range(4,len(cs)):
        w=cs[i-4:i+1]
        if any(z is None for z in w) or bisect.bisect(F,w[0][3])!=bisect.bisect(F,w[4][3]) or w[0][2]!=w[4][2]: g=0; continue
        ux,uy=w[4][2]; X,Y=w[4][0]-w[0][0],w[4][1]-w[0][1]; along=X*ux+Y*uy; out=X*uy-Y*ux
        if g and bisect.bisect(F,cs[i-4-g][3])!=bisect.bisect(F,w[4][3]): g=0
        g=g+1 if out==2 and along%4==2 else 0; best=max(best,g)
    return best
def job(a):
    cells,start,d,ts,t1,c,extra=a
    t,f,bb=run(cells,t1,start,board=True); bb=set(bb)^{c}
    b2,p2,h2,v=back(bb,f[:2],f[2],d+extra)
    for T in (100000,400000,1500000):
        tt,_=run(b2,T,(*p2,h2))
        if highway(tt): break
    else: return None
    T=len(tt); tt,f,(px,py)=run(b2,T,(*p2,h2),pos=True); fresh=set(b2); la=-1;F=[]
    for i in range(T):
        q=(int(px[i]),int(py[i]))
        if q in fresh: fresh.discard(q); la=i; F.append(i)
    # squares written before, outside: is every black square at the moment before the wrong read inside the ring?
    return tf_streak(tt,px,py,F),d,len(b2),la,sorted(b2),(*p2,h2),c,ts,t1,extra
if __name__=='__main__':
    B={b['name']:b for b in json.load(open('boards.json'))}
    for name,T0,t0 in (('741',60000,16000),('first-116',90000,45000)):
        b=B[name]; cells=[tuple(c) for c in b['cells']]; st=tuple(b['start']); t,f,(px,py)=run(cells,T0,st,pos=True); last={};G=[]
        for i in range(T0):
            c=(int(px[i]),int(py[i]))
            if c in last and last[c]>t0: G.append((i-last[c],last[c],i,c))
            last[c]=i
        G.sort(reverse=True); G=[g for g in G if g[0]>0.5*G[0][0]]; rnd=random.Random(3); J=[(cells,st,*g,e) for g in rnd.sample(G,150) for e in (3000,)]
        with Pool(4) as p: R=[r for r in p.imap_unordered(job,J,chunksize=2) if r]
        print(name,'tests',len(J),'highway',len(R),sorted(Counter(r[0] for r in R).items()))
        for r in sorted(R,key=lambda r:-r[0])[:3]: print('  ',r[0],'gap',r[1],'black',r[2],'last fresh',r[3],'c',r[6:])
        json.dump(max(R,key=lambda r:r[0]),open('hidden3_%s.json'%name,'w'))
