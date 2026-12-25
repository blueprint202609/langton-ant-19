from junk import *
from multiprocessing import Pool
def closings(cells,start,T):
    "steps: last read of an initial black square, list of (step, ok) closings after it"
    t,f,(px,py)=run(cells,T,start,pos=True); fresh=set(cells); last=-1; vis={}
    for i in range(T):
        c=(int(px[i]),int(py[i]))
        if c in fresh:
            fresh.discard(c); last=i
    return t,last,len(fresh)
def streak(t,last):
    "longest run of consecutive correct closings (as in classify.py) in any prefix"
    best=0
    T=4000
    while T<=len(t):
        R=K.rings(t[:T],last); g=0
        for a,ex,ey,s in R:
            nm=[K.names(q) for q in s]; ok=all(map(K.ordered,nm)) and (ex,ey)==(0,0); g=g+1 if ok else 0; best=max(best,g)
        T=int(T*1.12)+1
    return best
def one(a):
    z,n=a; c=set(cai)|{z}; b,p,h,v=back(c,(0,0),0,n)
    if z not in v: return None
    k=v.index(z)+1; b,p,h,_=back(c,(0,0),0,k)
    if z in b: return None
    for T in (60000,300000,1200000):
        t,_=run(b,T,(*p,h))
        if highway(t): break
        a=check(t)
        if a and 'bad' not in a and T>=300000: return (len(b),z,k,'S',0,0,0)
    else: return (len(b),z,k,'?',0,0,0)
    t,last,left=closings(b,(*p,h),len(t)); 
    i=len(t)-1
    while i>=104 and t[i]==t[i-104]: i-=1
    return (len(b),z,k,'H',streak(t,last),last,i-103)
if __name__=='__main__':
    import sys
    lo,hi,n,m=map(int,sys.argv[1:5])
    _,_,_,vis=back(cai,(0,0),0,n); seen=set(); cand=[]
    for q in vis:
        d=max(abs(q[0]),abs(q[1]))
        if lo<=d<=hi and q not in seen: seen.add(q); cand.append(q)
    cand=cand[::max(1,len(cand)//m)]
    with Pool(4) as p: R=[r for r in p.imap_unordered(one,[(z,n) for z in cand]) if r]
    from collections import Counter
    print(len(R),Counter(r[3] for r in R)); H=[r for r in R if r[3]=='H']
    print('streaks',sorted(Counter(min(r[4],99) for r in H).items()))
    for r in sorted((r for r in H if r[4]>=5),key=lambda r:r[0])[:4]+sorted(H,key=lambda r:-r[4])[:2]: print('black',r[0],'z',r[1],'back',r[2],'correct closings',r[4],'last initial black read',r[5],'highway from',r[6])
