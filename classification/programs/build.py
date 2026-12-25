"""build rings from any cyclic piece list, predict from the 3 conditions only, then run the bare ant and compare"""
import random,pickle,sys
from collections import Counter
from multiprocessing import Pool
from ant import *
T=pickle.load(open('table.pkl','rb'))
LEFT=[n for n in T if T[n]['turn']==1]; RIGHT=[n for n in T if T[n]['turn']==-1]; JT=[n for n in T if T[n]['turn']==0]
def charge(seq):
    x=y=r=0
    for p in seq: a,b=rot(*T[p]['d'],r); x+=a;y+=b;r+=T[p]['turn']
    return x%4,y%4
def growth(seq): return [T[p]['vin']-T[seq[i-1]]['vout'] for i,p in enumerate(seq)]      # wall before piece i, blocks per 2 laps
def lap(seq,runs,forms): return "".join(V*a+T[p]['w'][f] for p,a,f in zip(seq,runs,forms))
def nextlap(seq,runs,forms):
    R=[];n=len(seq)
    for i,p in enumerate(seq):
        g=forms[i-1] if i else 1-forms[-1]                  # the wall before piece 0 starts at the last corner of the previous lap
        d=T[p]['sh'][forms[i]][0][1]-T[seq[i-1]]['sh'][g][1][1]; assert d%4==0; R.append(runs[i]+d//4)
    return R,[1-f for f in forms]
def end(seq,runs,forms):
    x=y=0;r=0
    for p,a,f in zip(seq,runs,forms):
        dx,dy=rot(0,4*a,r);x+=dx;y+=dy;dx,dy=rot(*disp(T[p]['w'][f])[:2],r);x+=dx;y+=dy;r+=T[p]['turn']
    return x,y,r
def close(seq,forms,rnd,lo,hi,lohi_small=None,eps=(0,0)):
    n=len(seq); runs=[rnd.randint(lo,hi) for _ in seq]; G=growth(seq)
    s0=T[seq[0]]['sh'][forms[0]][0][1]                       # along-shift of first piece between lap1 and lap2 -> start of lap2 must be (2, s0 - 4*(change of first wall))
    R2,_=nextlap(seq,runs,forms); ty=s0-4*(R2[0]-runs[0])
    x,y,r=end(seq,runs,forms)
    if r!=4: return None
    dx,dy=2+eps[0]-x,ty+eps[1]-y
    if dx%4 or dy%4: return None
    dirs=[];r=0
    for i,p in enumerate(seq): dirs.append(r%4); r+=T[p]['turn']
    def add(k,m):                                         # lengthen a growing wall with direction k by m
        c=[i for i in range(n) if dirs[i]==k and G[i]>0] or [i for i in range(n) if dirs[i]==k]
        runs[rnd.choice(c)]+=m
    # dir 0 north, 1 west, 2 south, 3 east
    if dy: add(0 if dy>0 else 2,abs(dy)//4)
    if dx: add(3 if dx>0 else 1,abs(dx)//4)
    return runs
def replay(seq,runs,forms,laps,settle):
    last={};black=set();x=y=0;h=1
    for j in range(laps):
        for c in lap(seq,runs,forms):
            k=(x,y)
            if k in last:
                if last[k]==c: return None
            elif c=='L':
                if j>=settle: return None
                black.add(k)
            last[k]=c; h=(h+3)%4 if c=='L' else (h+1)%4; x+=STEP[h][0];y+=STEP[h][1]
        runs,forms=nextlap(seq,runs,forms)
        if min(runs)<0: return None
    return black
def outcome(cells,start=(0,0,1),lim=3000000):
    N=200000
    while True:
        t,_=run(cells,N,start)
        if highway(t): return 'H',t
        a=check(t)
        if a and 'bad' not in a: return 'S',a
        if N>=lim: return 'U',t
        N=min(lim,N*4)
