from hidden3 import *
from build import close,replay,charge
from good import rand_ring
TAB=set('αβγδJNPQX')
def mk(seed):
    rnd=random.Random(seed)
    while True:
        seq=rand_ring(rnd,0)
        if not set(seq)<=TAB or charge(seq)!=(2,2) or len(seq)>7: continue
        forms=[rnd.randint(0,1) for _ in seq]; runs=close(seq,forms,rnd,4,7); b=replay(seq,runs,forms,20,8)
        if b: break
    T0=70000;b=sorted(b); t,f,(px,py)=run(b,T0,(0,0,1),pos=True); last={};G=[]
    for i in range(T0):
        c=(int(px[i]),int(py[i]))
        if c in last and last[c]>25000: G.append((i-last[c],last[c],i,c))
        last[c]=i
    G.sort(reverse=True); G=[g for g in G if g[0]>0.5*G[0][0]]
    out=[job((b,(0,0,1),*g,3000)) for g in rnd.sample(G,min(12,len(G)))]
    out=[(r[0],'/'.join(seq))+r[1:] for r in out if r]
    return out
if __name__=='__main__':
    a,n=map(int,sys.argv[1:3])
    with Pool(4) as p: R=[r for q in p.imap_unordered(mk,range(a,a+n)) for r in q]
    print(len(R),sorted(Counter(r[0] for r in R).items()))
    for r in sorted(R,key=lambda r:-r[0])[:4]: print('  ',r[0],r[1],'gap',r[2],'black',r[3])
    json.dump(max(R,key=lambda r:r[0]),open('hidden4_best.json','w'))
