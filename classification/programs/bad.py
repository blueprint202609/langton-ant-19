from good import *
def prevlap(seq,runs,forms):
    F=[1-f for f in forms];R=[]
    for i,p in enumerate(seq):
        g=F[i-1] if i else 1-F[-1]
        d=T[p]['sh'][F[i]][0][1]-T[seq[i-1]]['sh'][g][1][1]; R.append(runs[i]-d//4)
    return R,F
def wrong_order(rnd,kind):
    while True:
        if kind=='side':                       # fast joint before slow one on an L-L side
            seq=rand_ring(rnd,rnd.choice((0,0,1,2))); i=rnd.randrange(len(seq)); a,b=rnd.choice([('N','J'),('P','J'),('Q','J'),('J','X'),('N','X'),('P','X'),('Q','X')])
            LLs=[i for i,p in enumerate(seq) if T[p]['turn']==1 and T[[q for q in (seq[:i][::-1]+seq[::-1]) if T[q]['turn']][0]]['turn']==1]
            i=rnd.choice(LLs); seq=seq[:i]+[a,b]+seq[i:]
        elif kind=='notch':                    # a joint of the wrong speed next to an inward corner
            seq=rand_ring(rnd,rnd.choice((1,2))); i=rnd.choice([i for i,p in enumerate(seq) if T[p]['turn']==-1])
            if rnd.random()<.5: seq=seq[:i]+[rnd.choice('JNPQ')]+seq[i:]
            else: seq=seq[:i+1]+[rnd.choice('XJ')]+seq[i+1:]
        else:                                  # two inward corners in a row
            seq=rand_ring(rnd,rnd.choice((0,1)))+[]; i=rnd.randrange(len(seq)); seq=seq[:i]+[rnd.choice(LEFT),rnd.choice(RIGHT),rnd.choice(RIGHT),rnd.choice(LEFT)]+seq[i:]
        if sum(T[p]['turn'] for p in seq)==4 and charge(seq)==(2,2) and min(growth(seq))<0: return seq
def jobw(a):
    seed,kind=a; rnd=random.Random(seed*104729+len(kind))
    for tr in range(200):
        seq=wrong_order(rnd,kind)
        for _ in range(5):
            forms=[rnd.randint(0,1) for _ in seq]; runs=close(seq,forms,rnd,8,14)
            if runs is None or max(runs)>60: continue
            k=0;R_,F=runs,forms
            while min(R_)>=0 and k<40: R_,F=nextlap(seq,R_,F); k+=1
            if k<3: continue
            b=replay(seq,runs,forms,min(k-1,26),99)
            if b is not None: o,x=outcome(b); return seq,k,o,(x if o=='S' else None),b
    return seq,0,'clash',None,None
def offs(a):
    "ring whose turning and order are right but which closes with a wrong offset eps"
    seed,_=a; rnd=random.Random(seed*15485863+1)
    while True:
        seq=rand_ring(rnd,rnd.choice((0,0,1,2))); c=charge(seq)
        e=((c[0]-2)%4,(c[1]-2)%4)
        if e!=(0,0): break
    eps=tuple(v if v<3 else -1 for v in e)
    for _ in range(20):
        forms=[rnd.randint(0,1) for _ in seq]; runs=close(seq,forms,rnd,8,14,eps=eps)
        if runs is None: return seq,eps,'noclose',None
        past=[];R_,F=runs,forms;x=y=0;ok=True
        for d in range(9):
            i0=F[0]; R_,F=prevlap(seq,R_,F); s=T[seq[0]]['sh'][F[0]][0]; 
            if min(R_)<0: ok=d>=6; break
            x-=2; y-=s[1]-0; past.append((R_,F,x,y))
        if ok and max(runs)<70: break
    else: return seq,eps,'clash',None
    # start of a lap = start of its first wall. shift of that point: first piece start shift minus wall change
    b=set()
    def path(w,x,y,h=1):
        for c in w: yield (x,y,c); h=(h+3)%4 if c=='L' else (h+1)%4; x+=STEP[h][0];y+=STEP[h][1]
    # recompute starts: start_first_piece(j-1)=start_first_piece(j)-shift
    px,py=0,4*runs[0]; F0=forms; pts=[]
    for (R_,F,_,_) in past:
        s=T[seq[0]]['sh'][F[0]][0]; px-=s[0];py-=s[1]; pts.append((R_,F,px,py-4*R_[0]))
    for R_,F,x,y in reversed(pts):
        for a_,c_,_ in path(lap(seq,R_,F),x,y): b^={(a_,c_)}
    w=lap(seq,runs,forms);q=4; col={(a_,c_):t=='R' for a_,c_,t in path(w[:32*q],0,0)}
    b={p for p in b if p not in col}|{p for p,v in col.items() if v}; seen=set(); 
    for a_,c_,t in path(w[32*q:],0,4*q):
        if (a_,c_) not in seen and ((a_,c_) in b)!=(t=='L'): b^={(a_,c_)}
        seen.add((a_,c_))
    o,x=outcome(b,(0,4*q,1)); return seq,eps,o,(x if o=='S' else None),b,(0,4*q,1)
def show(x): return 'atoms' and [[len(z) if isinstance(z,str) else -z for z in e['items']] for e in x['cl']]
if __name__=='__main__':
    N=int(sys.argv[1]); s0=int(sys.argv[2])
    for kind in ('side','notch','RR'):
        with Pool(4) as p: R=p.map(jobw,[(s,kind) for s in range(s0,s0+N)],chunksize=1)
        print(kind,Counter(r[2] for r in R),'laps survived by plan',sorted(Counter(min(r[1],20) for r in R).items()))
        for r in R:
            if r[2]=='S': print('   ',' '.join(r[0]),'->',show(r[3])); 
    with Pool(4) as p: R=p.map(offs,[(s,0) for s in range(s0,s0+3*N)],chunksize=2)
    C=Counter((r[1],r[2]) for r in R); print('offset',sorted(C.items()))
