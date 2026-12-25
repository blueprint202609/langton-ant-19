"""ant-written squares outside the ring: start boards on which every initial black square that is ever read has been read, the ring closes correctly many times, and the walk still ends on the highway"""
from ant import *
import classify as K
cai=[(-2,1),(1,9),(1,11),(2,-11),(2,-3),(2,0),(2,11),(3,-10),(4,10),(9,-2),(9,4),(11,-1)]
def back(board,pos,h,n):
    "n inverse steps; yields visited cells"
    b=set(board);x,y=pos;out=[]
    for _ in range(n):
        x-=STEP[h][0];y-=STEP[h][1]            # square left by the last step
        if (x,y) in b: b.discard((x,y)); h=(h+3)%4    # now black -> it was white, turned right: undo
        else: b.add((x,y)); h=(h+1)%4
        out.append((x,y))
    return b,(x,y),h,out
def rings_before(cells,start,T):
    t,_=run(cells,T,start); return t
if __name__=='__main__':
    b,p,h,vis=back(cai,(0,0),0,6000)
    # check inverse
    t,f=run(b,6000,(*p,h)); assert f==(0,0,0)
    ex=max(vis,key=lambda q:abs(q[0])+abs(q[1])); print('reverse path goes to',ex)
    cand=[]; seen=set()
    for i,q in enumerate(vis):
        if max(abs(q[0]),abs(q[1]))>=60 and q not in seen: seen.add(q); cand.append(q)
    print(len(cand),'candidates'); res=[]
    for z in cand[::max(1,len(cand)//400)]:
        c=set(cai)|{z}
        # reverse with z black until z has been passed once
        b2,p2,h2,v2=back(c,(0,0),0,6000)
        if z not in v2: continue
        k=v2.index(z)+1; b2,p2,h2,_=back(c,(0,0),0,k)
        if z in b2: continue
        out=[]; r=K.classify(list(b2),1500000,out.append,(*p2,h2))
        res.append((r[0],len(b2),z,k,r[1])); 
        if r[0]=='H' and any('反例' in o for o in out): print('COUNTEREXAMPLE black',len(b2),'z',z,'highway from',r[1],out[:3]); 
        if sum(1 for q in res if q[0]=='H')>=4: break
    from collections import Counter
    print(Counter(q[0] for q in res))
