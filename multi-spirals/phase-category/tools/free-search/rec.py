"""Turn words from the paths printed by joint33 (PATHS, PATHF): each lane is rebuilt from its boundary crossings and then read again."""
import collections
V='RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'
DX=[0,1,0,-1];DY=[1,0,-1,0]
def load(fn):
    out=[]
    for l in open(fn):
        if l.startswith('PATH'): out.append((int(l.split()[1]),[])); continue
        if not l.strip(): continue
        p=l.split('c')[0] if 'c' in l else l; f=p.split('|'); u=int(f[0]); L=[list(map(int,q.split()))[1:] for q in f[1:]]
        # layer printed at boundary u -> coordinates given in column u+... 
        col=tuple(map(int,l.split('c')[1].split())) if 'c' in l else None
        out[-1][1].append((u,L,col))
    return out
def bounds(w,x,y,h):
    """heights of the crossings of every boundary u | u+1, in time order"""
    B={}
    for c in w:
        h=(h+(1 if c=='R' else 3))%4; X=x+DX[h]; Y=y+DY[h]
        u=x-y; v=X-Y
        if v<u: B.setdefault(v,[]).append(Y)
        else: B.setdefault(u,[]).append(y)
        x,y=X,Y
    return B
def wallfit(b,seq):
    """wall lanes whose crossing sequence at boundary b equals seq: (x,y,h) starts of V*24"""
    out=[]
    for h in (0,1):
        for u0 in range(4):
            x0=u0+44; B=bounds(V*30,x0,0,h)
            bb=b
            sh=(b-0)//4*4; key=b-sh
            s2=B.get(key)
            if s2 and len(s2)==len(seq):
                d=seq[0]-s2[0]
                if [q+d for q in s2]==list(seq): out.append((x0+sh+d,d,h))
    return out
def ext(B,us):
    """extend every lane by its wall on both sides (12 columns); returns list of combos (Q per lane, start wall per lane)"""
    import itertools
    top,lo=us[0],us[-1]; al=[]
    for ln in range(len(B[top])):
        L=[]
        for r in wallfit(top,B[top][ln]):
            for l in wallfit(lo,B[lo][ln]):
                if (r[0]+r[1]+r[2])%2 or (l[0]+l[1]+l[2])%2: continue
                br=bounds(V*30,*r); bl=bounds(V*30,*l); Q={u:list(B[u][ln]) for u in us}
                for k in range(1,17): Q[top+k]=br[top+k]; Q[lo-k]=bl[lo-k]
                L.append((Q,r))
        al.append(L)
    return itertools.product(*al)
def walk(comb,us,rk=0,trail=frozenset()):
    """lanes rebuilt from the crossing sequences; every turn comes from the alternation on the rays"""
    top,lo=us[0]+16,us[-1]-16; N=[collections.Counter() for _ in comb]
    for l,(Q,r) in enumerate(comb):
        for u in range(top,lo,-1):
            A=u%2==0
            for y in Q[u]: N[l][(u,y)]+=1
            for i,Y in enumerate(Q[u-1]): N[l][(u,Y-((0 if A else 1) if i%2==0 else (1 if A else 0)))]+=1
    ray=collections.defaultdict(list)
    for l,c in enumerate(N):
        for (u,y),n in c.items():
            if n%2: return None
            ray[(u,y%2)].append((-y,l if rk==0 else -l,n//2,l))
    first={}
    for q,v in ray.items():
        v.sort(); p=1 if q in trail else 0
        for a,b,n,l in v: first[(l,q[0],-a)]=p; p+=n
    out=[]
    for l,(Q,r) in enumerate(comb):
        # follow the wall to its last crossing of top-8
        T=us[0]+8; x,y,h=r; w='';c=0;last=len(Q[T]); seen=collections.Counter()
        for t in V*30:
            seen[(x-y,y)]+=1; h=(h+(1 if t=='R' else 3))%4; X=x+DX[h];Y=y+DY[h]; k=min(x-y,X-Y); x,y=X,Y; w+=t
            if k==T:
                c+=1
                if c==last: break
        for _ in range(5000):
            u=x-y
            if u<=us[-1]-13: break
            k=(l,u,y)
            if k not in first: return None
            p=first[k]+seen[(u,y)]; seen[(u,y)]+=1; t='R' if p%2==0 else 'L'
            h=(h+(1 if t=='R' else 3))%4; x+=DX[h]; y+=DY[h]; w+=t
        else: return None
        out.append((r[0],r[1],r[2],w))
    return out
def visits(x,y,h,w):
    P=[]
    for t,c in enumerate(w):
        P.append((x,y,c)); h=(h+(1 if c=='R' else 3))%4; x+=DX[h]; y+=DY[h]
    return P,(x,y,h)
def check(lanes,trail,lo,hi,rk=0):
    R=collections.defaultdict(list)
    for l,q in enumerate(lanes):
        for t,(x,y,c) in enumerate(visits(*q)[0]):
            u=x-y
            if lo<=u<=hi: R[(u,y%2)].append((-y,l if rk==0 else -l,t,c))
    bad=[]; o=set()
    for q,v in R.items():
        v.sort(); e=('L' if q in trail else 'R')
        for z in v:
            if z[3]!=e: bad.append(q); break
            e='L' if e=='R' else 'R'
        if (len(v)+(q in trail))%2: o.add(q)
    o|={q for q in trail if q not in R}  # rays nobody reads keep their colour
    return bad,o
def build(P,rk=0,trail=frozenset()):
    B={u:L for u,L,_ in P[1]}; us=sorted(B,reverse=True)
    for comb in ext(B,us):
        w=walk(comb,us,rk,trail)
        if w is None: continue
        bad,o=check(w,trail,us[-1]-6,us[0]+10,rk)
        if not bad: return w,o
    return None,None
