"""outside white, but one square inside the frame has the wrong colour and is read only several corners later"""
from junk2 import *
import json,random,sys
def gaps(cells,start,T,t0):
    t,f,(px,py)=run(cells,T,start,pos=True); a=check(t); C=[a_ for a_,_ in K.runs(t)]
    last={};best={}
    for i in range(T):
        c=(int(px[i]),int(py[i]))
        if c in last and last[c]>=t0: best[last[c]]=(i-last[c],c)
        last[c]=i
    return t,best,a
def try_flip(a):
    cells,start,ts,c,back_n=a
    # state just after step ts (the visit of c), flip c
    t,f,b=run(cells,ts+1,start,board=True); b=set(b)^{c}
    b2,p2,h2,v=back(b,f[:2],f[2],back_n)
    for T in (100000,600000,3000000):
        t,_=run(b2,T,(*p2,h2))
        if highway(t): break
        a_=check(t)
        if a_ and 'bad' not in a_: return ('S',len(b2),0,0,0,c,ts)
    else: return ('?',len(b2),0,0,0,c,ts)
    t,last,left=closings(b2,(*p2,h2),len(t))
    i=len(t)-1
    while i>=104 and t[i]==t[i-104]: i-=1
    # is everything black outside the ring white: farthest black cell vs ring at the time of S'
    return ('H',len(b2),streak(t,last),last,i-103,c,ts,back_n,sorted(b2),(*p2,h2))
if __name__=='__main__':
    B={b['name']:b for b in json.load(open('boards.json'))}
    for name,T,t0 in (('12',60000,20000),('15',40000,15000),('19',60000,20000),('741',90000,30000)):
        b=B[name]; cells=[tuple(c) for c in b['cells']]; t,g,a=gaps(cells,tuple(b['start']),T,t0)
        lap=len(t)and sum(32*e['wall']+e['len'] for e in a['cl'])/a['laps']
        big=sorted(((d,s,c) for s,(d,c) in g.items() if s<t0+6000),reverse=True)
        print(name,'lap length at end %.0f'%lap,'largest revisit gaps (steps)',[d for d,_,_ in big[:3]])
        big=[q for q in big if q[0]>5000][:4000]; random.Random(1).shuffle(big)
        with Pool(4) as p: R=p.map(try_flip,[(cells,tuple(b['start']),s,c,n) for d,s,c in big[:40] for n in (s+3000,)],chunksize=1)
        print('   ',len(R),Counter(r[0] for r in R) if 0 else {k:sum(r[0]==k for r in R) for k in 'HS?'},'streaks',sorted(r[2] for r in R if r[0]=='H'))
