from bad import *
import known
if __name__=='__main__':
    N=int(sys.argv[1]); s0=int(sys.argv[2]); new={}
    def note(r,x):
        v=known.law(x)
        if v: print('LAW VIOLATION',v,r)
        for w in known.unknown(x): new.setdefault(w,[0,None]); new[w][0]+=1; new[w][1]=new[w][1] or ' '.join(r)
    for kind in ('side','notch','RR'):
        with Pool(4) as p: R=p.map(jobw,[(s,kind) for s in range(s0,s0+N)],chunksize=2)
        print(kind,Counter(r[2] for r in R),flush=True)
        for r in R:
            if r[2]=='S': note(r[0],r[3])
    with Pool(4) as p: R=p.map(offs,[(s,0) for s in range(s0,s0+2*N)],chunksize=2)
    print('offset',sorted(Counter((r[1],r[2]) for r in R).items()))
    for r in R:
        if r[2]=='S': note(r[0],r[3])
    print('new atoms'); 
    for w,(n,s) in sorted(new.items(),key=lambda z:len(z[0])): x,y,q=disp(w); print(len(w),(x,y),'turn',norm(q),'gain',w.count('R')-w.count('L'),'seen',n,'from',s)
    pickle.dump(new,open('new_%d.pkl'%s0,'wb'))
