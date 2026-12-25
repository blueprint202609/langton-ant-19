"""flip squares near the ant on every kind of known spiral, follow to the end, test the general law on whatever spiral comes out"""
import time
from build import *
import known
B={b['name']:b for b in json.load(open('boards.json'))}
S=[n for n in B if n.startswith(('muller','aether-B','sup-new','sup-exc','rings-45'))]+['12','15','19','97','741','first-116','first-594']
pre={}
def base(n):
    if n not in pre:
        b=B[n]; c=[tuple(q) for q in b['cells']]
        t,_=run(c,400000,tuple(b['start'])); r=recipe(t); t0=r['first_step']; pre[n]=(c,tuple(b['start']),t0,r['pos'][-1]-r['pos'][-1-r['p']])
    return pre[n]
def go(a):
    seed,sec=a; rnd=random.Random(seed); end=time.time()+sec; C=Counter(); new={}; bad=[]
    while time.time()<end:
        n=rnd.choice(S); c,st,t0,u=base(n); T0=max(2000,t0+rnd.randrange(-t0//3,u)) if rnd.random()<.8 else rnd.randrange(500,t0)
        t,f,b=run(c,T0,st,board=True); b=set(b); k=rnd.randint(1,8); d=rnd.choice((.03,.1,.3,.5)); ox,oy=f[0]+rnd.randint(-14,14),f[1]+rnd.randint(-14,14); m=0
        for x in range(-k,k+1):
            for y in range(-k,k+1):
                if x*x+y*y<=k*k and rnd.random()<d: b^={(ox+x,oy+y)}; m+=1
        if not m: continue
        o,x=outcome(b,f,2500000); C[o]+=1
        if o=='U': bad.append(('U',n,T0,sorted(b),f))
        if o=='S':
            v=known.law(x)
            if v: bad.append((v,n,T0,sorted(b),f))
            for w in known.unknown(x): new.setdefault(w,[0,n]); new[w][0]+=1
    return C,new,bad
if __name__=='__main__':
    s0,sec=int(sys.argv[1]),float(sys.argv[2])
    with Pool(4) as p: R=p.map(go,[(s0+i,sec) for i in range(4)])
    C=sum((r[0] for r in R),Counter()); print(C); new={}
    for r in R:
        for w,(k,n) in r[1].items(): new.setdefault(w,[0,n]); new[w][0]+=k
    print('law violations / undecided',sum(len(r[2]) for r in R)); 
    for r in R:
        for q in r[2][:3]: print('  ',q[:3],'black',len(q[3]))
    pickle.dump((new,[q for r in R for q in r[2]]),open('pert_%d.pkl'%s0,'wb'))
    print('new atoms',len(new)); 
    for w,(k,n) in sorted(new.items(),key=lambda z:-z[1][0])[:25]: x,y,q=disp(w); print('  ',len(w),(x,y),'turn',norm(q),'gain',w.count('R')-w.count('L'),'seen',k,'from',n)
