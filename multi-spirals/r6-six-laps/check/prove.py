# permanence check: everything is derived from the formula read off the run and the board the ant itself has left after N generations
# usage: python3 prove.py N board.i32   (the board after N generations, every turn up to there already compared with the formula)
import numpy as np,pickle,sys
V='RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'; DX=np.array([0,1,0,-1]);DY=np.array([1,0,-1,0])
N=int(sys.argv[1]); parts=[(w,a+c*N,c) for w,a,c in pickle.load(open('parts.pkl','rb'))]; start=(2*N,2*N,0)   # generation 0 below is generation N+1 of the run
def word(n): return ''.join(w+V*(a+c*n) for w,a,c in parts)
def path(w,p):
    t=np.frombuffer(w.encode(),dtype=np.uint8)==ord('R'); h=(p[2]+np.cumsum(np.where(t,1,3)))%4
    x=p[0]+np.concatenate(([0],np.cumsum(DX[h]))); y=p[1]+np.concatenate(([0],np.cumsum(DY[h]))); return t,x,y,np.concatenate(([p[2]],h))
# index of every part (word, constant wall) in generation n
def idx(n):
    o=[];t=0
    for w,a,c in parts: o.append((t,t+len(w),t+len(w)+32*(a+c*n))); t=o[-1][2]
    return o
t0,x0,y0,h0=path(word(0),start); I0=idx(0); end0=(x0[-1],y0[-1],h0[-1]); print('generation 0: start',start,'end',tuple(map(int,end0)))
assert end0[2]==start[2]; s=(int(end0[0]-start[0]),int(end0[1]-start[1]))
t1,x1,y1,h1=path(word(1),tuple(map(int,end0))); I1=idx(1); assert (x1[-1]-x1[0],y1[-1]-y1[0])==s
# velocity of every part: constant for all n, because the growing walls add a fixed vector per generation
vel=[]; v=np.array(s)
for i,(w,a,c) in enumerate(parts):
    assert (x1[I1[i][0]]-x0[I0[i][0]],y1[I1[i][0]]-y0[I0[i][0]])==tuple(v); vel.append(tuple(int(q) for q in v))
    if c:
        k=I0[i][1]; assert a+c*0>=1; d=(x0[k+32]-x0[k],y0[k+32]-y0[k]); assert sorted(map(abs,map(int,d)))==[0,4] and h0[k+32]==h0[k]; v=v+c*np.array(d)
assert tuple(v)==s; C=sorted(set(vel)); print('velocities',{q:vel.count(q) for q in C}); assert set(C)=={(2,2),(-2,2),(-2,-2),(2,-2)}
# boxes of everything except the growing walls
box={q:[10**9,-10**9,10**9,-10**9] for q in C}
for i,(w,a,c) in enumerate(parts):
    e=I0[i][1] if c else I0[i][2]; X=x0[I0[i][0]:e+1];Y=y0[I0[i][0]:e+1]; b=box[vel[i]]
    b[0]=min(b[0],X.min());b[1]=max(b[1],X.max());b[2]=min(b[2],Y.min());b[3]=max(b[3],Y.max())
for q in C: print('  ',q,[int(z) for z in box[q]])
xl=max(box[q][1] for q in C if q[0]<0); xr=min(box[q][0] for q in C if q[0]>0); yl=max(box[q][3] for q in C if q[1]<0); yr=min(box[q][2] for q in C if q[1]>0)
print('free strips: x',int(xl),int(xr),' y',int(yl),int(yr)); assert xr-xl>40 and yr-yl>40
cx=int(xl+xr)//2; cy=int(yl+yr)//2; print('split at',cx,cy,'(zone: x>=cx or x<cx, y>=cy or y<cy)')
# growing walls: from zone to the neighbouring zone, never near the other line
grow=[]
for i,(w,a,c) in enumerate(parts):
    if not c: continue
    j=(i+1)%len(parts); va,vb=vel[i],(vel[i+1] if i+1<len(parts) else s); k0,k1=I0[i][1],I0[i][2]; d=((x0[k0+32]-x0[k0])//4,(y0[k0+32]-y0[k0])//4); X=x0[k0:k1+1];Y=y0[k0:k1+1]
    assert (vb[0]-va[0],vb[1]-va[1])==(4*d[0]*c,4*d[1]*c) and c==1
    if d[0]: assert (Y.min()>cy+20 if va[1]>0 else Y.max()<cy-20) and X.min()<cx-20 and X.max()>cx+20
    else: assert (X.min()>cx+20 if va[0]>0 else X.max()<cx-20) and Y.min()<cy-20 and Y.max()>cy+20
    grow.append((i,d))
print('growing walls',len(grow),'all cross exactly one split line with room on both sides')
cells=np.fromfile(sys.argv[2],dtype=np.int32).reshape(-1,2); tot=0; okall=True; match=0; seen_total=0; extra=0
for q in C:
    sx,sy=(1 if q[0]>0 else -1),(1 if q[1]>0 else -1); Xs=[];Ys=[];Ts=[];O=[]
    S_=[]
    def put(x,y,t,o,u=None): Xs.append(x);Ys.append(y);Ts.append(t);O.append(o);S_.append(np.zeros(len(x),dtype=np.int64) if u is None else u)
    K=20000
    Vt=np.frombuffer(V.encode(),dtype=np.uint8)==ord('R')
    for i,(w,a,c) in enumerate(parts):
        if vel[i]==q:
            b,e=I0[i][0],(I0[i][1] if c else I0[i][2]); put(x0[b:e],y0[b:e],t0[b:e],np.arange(b,e,dtype=np.int64))
            if c:                              # wall leaving the zone, extended forward
                p0=I0[i][1]; n=np.arange(K)[:,None]; d=(x0[p0+32]-x0[p0],y0[p0+32]-y0[p0])
                put((x0[p0:p0+32][None,:]+n*d[0]).ravel(),(y0[p0:p0+32][None,:]+n*d[1]).ravel(),np.tile(t0[p0:p0+32],K),np.full(32*K,p0,dtype=np.int64),np.arange(32*K))
        if c and (vel[i+1] if i+1<len(parts) else None)==q:   # wall entering the zone, extended backward
            p1=I0[i][2]; n=np.arange(1,K+1)[:,None]; d=(x0[p1]-x0[p1-32],y0[p1]-y0[p1-32])
            put((x0[p1-32:p1][None,:]-(n-1)*d[0]).ravel(),(y0[p1-32:p1][None,:]-(n-1)*d[1]).ravel(),np.tile(t0[p1-32:p1],K),np.full(32*K,p1-1,dtype=np.int64),(-32*n+np.arange(32)[None,:]).ravel())
    X=np.concatenate(Xs).astype(np.int64)*sx;Y=np.concatenate(Ys).astype(np.int64)*sy;T=np.concatenate(Ts);Od=np.concatenate(O)
    sub=np.concatenate(S_)                        # time order inside an extended wall
    U=X-Y; R=Y&1
    bx=box[q]; lo=min(sx*a-sy*b for a in bx[:2] for b in bx[2:]); hi=max(sx*a-sy*b for a in bx[:2] for b in bx[2:]); ZX,ZY=(cx if sx>0 else -(cx-1)),(cy if sy>0 else -(cy-1))
    mX,mY=max(sx*a for a in bx[:2]),max(sy*b for b in bx[2:]); lo=min(lo,ZX-mY)-40; hi=max(hi,mX-ZY)+40   # all activity, and every ray on which an earlier generation can touch the zone
    assert 4*K>hi-lo+100
    m=(U>=lo)&(U<=hi); X,Y,T,Od,sub,U,R=[z[m] for z in (X,Y,T,Od,sub,U,R)]
    od=np.lexsort((np.where(True,sub,0),Od,-Y,R,U)); U,R,Y,T,X=U[od],R[od],Y[od],T[od],X[od]
    key=U*2+R; first=np.concatenate(([True],key[1:]!=key[:-1])); g=np.cumsum(first)-1; pos=np.arange(len(key))-np.flatnonzero(first)[g]
    bad=(T!=(pos%2==0)); print(q,'rays',int(first.sum()),'steps',len(key),'conflicts',int(bad.sum()),'rays with a conflict',len(np.unique(key[bad]))); okall&=not bad.any(); tot+=int(first.sum())
    # colours at the start: a cell is black exactly when an odd number of its visits belongs to earlier generations
    st=np.flatnonzero(first); en=np.concatenate((st[1:],[len(key)])); zx,zy=(cx if sx>0 else -(cx-1)),(cy if sy>0 else -(cy-1))   # zone: x'>=zx, y'>=zy
    cx_,cy_=cells[:,0].astype(np.int64)*sx,cells[:,1].astype(np.int64)*sy; inz=(cx_>=zx)&(cy_>=zy); bu,by=cx_[inz]-cy_[inz],cy_[inz]
    # visited cells of generation >=0 in the zone: for every ray and every height, number of steps strictly above
    # work ray by ray in vector form: runs between consecutive distinct heights
    pred=[]; vis_low=np.full(len(st),0,dtype=np.int64)
    low=Y[en-1]                                   # lowest step of each ray: cells below it are never visited again
    nxt=np.concatenate((Y[1:],[0])); last=np.zeros(len(Y),bool); last[en-1]=True
    cnt=pos+1; chg=last|(nxt!=Y)                  # after this step the count of steps above is cnt, for heights < Y down to nxt
    a=np.flatnonzero(chg&(cnt%2==1)); top=Y[a]-2; bot=np.where(last[a],-10**9,nxt[a])
    bot=np.maximum(bot,np.maximum(zy,zx-U[a])); par=(bot-R[a])&1; bot=bot+par; n=np.maximum(0,(top-bot)//2+1); rep=np.repeat(np.arange(len(a)),n); off=np.arange(len(rep))-np.repeat(np.cumsum(n)-n,n); py=bot[rep]+2*off; pu=U[a][rep]; lowr=np.repeat(low[g[a]],n)
    never=py<lowr
    P=np.sort((pu+200000)*400000+py+200000); Bk=np.sort((bu+200000)*400000+by+200000)
    only_p=np.setdiff1d(P,Bk,assume_unique=True); only_b=np.setdiff1d(Bk,P,assume_unique=True); print('   black cells in the zone: board',len(Bk),'predicted',len(P),'(never visited again: %d)'%int(never.sum()),'only predicted',len(only_p),'only on the board',len(only_b))
    # a difference matters only on a cell that is visited in some generation >= 0
    ids=np.unique(key); 
    for nm,D in (('predicted only',only_p),('board only',only_b)):
        if len(D):
            du,dy=D//400000-200000,D%400000-200000; k=du*2+(dy&1); j=np.searchsorted(ids,k); ok=(j<len(ids))&(ids[np.minimum(j,len(ids)-1)]==k); vis=ok&(dy>=low[np.minimum(j,len(ids)-1)]); print('     ',nm,'visited later:',int(vis.sum())); okall&=not vis.any()
    match+=len(Bk)
print('rays checked in all',tot,'; board cells covered',match,'of',len(cells)); okall&=match==len(cells)
print('RESULT','the ant follows the formula for every generation' if okall else 'FAILED')
