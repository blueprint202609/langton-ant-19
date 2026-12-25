"""12-cell spiral plus ONE black square far away: the first T steps are the spiral's; what happens after the ring reaches it?"""
from build import *
import math
cai=[(-2,1),(1,9),(1,11),(2,-11),(2,-3),(2,0),(2,11),(3,-10),(4,10),(9,-2),(9,4),(11,-1)]
base,_,(bx,by)=run(cai,4600000,pos=True)
def job(a):
    d,s=a; rnd=random.Random(d*1000+s); k=rnd.randrange(4); u=rnd.randint(-d,d); z=[(d,u),(-d,u),(u,d),(u,-d)][k]
    i=np.nonzero((bx==z[0])&(by==z[1]))[0]; hit=int(i[0]) if len(i) else -1
    N=max(200000,int(hit*1.35)+150000)
    while True:
        t,_=run(cai+[z],N)
        if highway(t): o,x='H',t; break
        a_=check(t)
        if a_ and 'bad' not in a_: o,x='S',a_; break
        if N>12000000: o,x='U',t; break
        N=int(N*1.6)
    on=0
    if o=='H':
        t=x; i=len(t)-1
        while i>=104 and t[i]==t[i-104]: i-=1
        on=i-103
    return d,z,hit,o,on
if __name__=='__main__':
    for d,n in ((30,200),(100,200),(300,100),(500,24)):
        with Pool(2) as p: R=p.map(job,[(d,s) for s in range(n)],chunksize=4)
        C=Counter(r[3] for r in R); H=[r for r in R if r[3]=='H']; print(d,C,'hit times',min(r[2] for r in R),max(r[2] for r in R),'e.g.',H[:2],flush=True)
