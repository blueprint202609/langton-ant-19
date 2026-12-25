from build import *
def rand_ring(rnd,r):
    "cyclic list satisfying (1) four growing sides, no two inward corners in a row, (3) joints sorted by speed; r inward corners"
    side=['LL']*4; 
    # corner string: start from LLLL, replace r of the L by L R L ... : each R sits between two L
    cs=['L']*4
    for _ in range(r): i=rnd.randrange(len(cs)+0); 
    cs=[]
    k=[0]*4
    for _ in range(r): k[rnd.randrange(4)]+=1
    for i in range(4): cs+=['L']+['R','L']*k[i]
    seq=[];kinds=[]
    for i,c in enumerate(cs):
        prev=cs[i-1]
        vo=-1 if prev=='L' else 1; vi=1 if c=='L' else -1
        js=[rnd.choice(JT) for _ in range(rnd.choice((0,0,1,1,2)))]
        js=[j for j in js if vo<=T[j]['vin']<=vi]; js.sort(key=lambda j:T[j]['vin'])
        seq+=js; seq.append(rnd.choice(LEFT if c=='L' else RIGHT))
    return seq
def job(a):
    seed,r=a; rnd=random.Random(seed*7919+r)
    while True:
        seq=rand_ring(rnd,r)
        if charge(seq)==(2,2): break
    assert min(growth(seq))>=0
    for tr in range(6):
        forms=[rnd.randint(0,1) for _ in seq]; runs=close(seq,forms,rnd,6,12)
        if runs is None: return seq,'noclose'
        b=replay(seq,runs,forms,26,14)
        if b is not None: break
    else: return seq,'clash'
    o,x=outcome(b)
    if o=='S':
        g=sum(T[p]['gain'] for p in seq); got=sum(1 if c=='R' else -1 for e in x['cl'] for c in e['word'])*2//x['laps']
        if g!=got: o='S?gain %d %d'%(g,got)
        if x['atoms'].count(-1)!=x['laps']*r: o+=' atoms'
    return seq,o
if __name__=='__main__':
    N=int(sys.argv[1]); s0=int(sys.argv[2])
    for r in (0,1,2,3):
        with Pool(4) as p: R=p.map(job,[(s,r) for s in range(s0,s0+N)],chunksize=2)
        print('inward corners',r,Counter(o for _,o in R)); print('   pieces used',Counter(q for s,o in R if o=='S' for q in s))
        for s,o in R:
            if o not in('S','clash'): print('   ',o,' '.join(s))
