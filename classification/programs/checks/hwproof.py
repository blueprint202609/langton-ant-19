# independent finite highway proof (integers only), for the starts in ../../examples:  python3 hwproof.py a-blank far-13 ...
import json,os,sys
DX=[0,1,0,-1];DY=[1,0,-1,0]
def proof(ant,h,black,limit=6_000_000):
    B=set(map(tuple,black)); x,y=ant; tr=[];pos=[]
    onset=None; run=0
    for t in range(limit):
        b=(x,y) in B; tr.append(b); pos.append((x,y)); h=(h+(3 if b else 1))%4; B^={(x,y)}; x+=DX[h]; y+=DY[h]
        run = run+1 if t>=104 and tr[t-104]==b else 0
        if run>=104*400 : break
    else: return None
    T=t-run-104+1
    D=(pos[T+104][0]-pos[T][0],pos[T+104][1]-pos[T][1]); assert (abs(D[0]),abs(D[1]))==(2,2)
    F=pos[T:T+104]; old=set(map(tuple,black))|set(pos[:T])
    # past a coordinate a with D[a]=+-2: the period-n footprint is F+nD
    def first_clear(fp,ob):
        best=None
        for a in(0,1):
            s=D[a]//2; mn=min(s*p[a] for p in fp); mx=max(s*p[a] for p in ob); n=max(0,(mx-mn)//2+1); best=n if best is None else min(best,n)
        return best
    n0=first_clear(F,old) if old else 0; m=first_clear(F,F)
    need=n0+m+1; have=run//104+1
    return T,D,n0,m,need,have,have>=need
P=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../examples/')
for e in sys.argv[1:]:
    j=json.load(open(P+e+'.json')); print(e,len(j['black']),proof(j['ant'],j['heading'],j['black']),flush=True)
