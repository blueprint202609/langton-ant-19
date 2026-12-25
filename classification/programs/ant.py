import ctypes, os, re, json
import numpy as np
L=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'libsim.so'))
L.sim.restype=ctypes.c_long; L.blacks.restype=ctypes.c_long
V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
STEP=[(0,1),(1,0),(0,-1),(-1,0)]
I=ctypes.POINTER(ctypes.c_int); U=ctypes.POINTER(ctypes.c_uint8)
def run(cells,T,start=(0,0,0),pos=False,board=False):
    cells=sorted(set(cells)); n=len(cells); a=np.array(cells,dtype=np.int32).reshape(n,2) if n else np.zeros((0,2),np.int32)
    cx=a[:,0].copy(); cy=a[:,1].copy(); tr=np.zeros(T,np.uint8); px=np.zeros(T,np.int32) if pos else None; py=np.zeros(T,np.int32) if pos else None; fin=np.zeros(3,np.int32)
    p=lambda z:z.ctypes.data_as(I) if z is not None else None
    t=L.sim(p(cx),p(cy),n,*start,ctypes.c_long(T),tr.ctypes.data_as(U),p(px),p(py),p(fin))
    out=[bytes(tr[:t]).translate(TB).decode(),tuple(int(v) for v in fin)]
    if pos: out.append((px[:t],py[:t]))
    if board:
        k=L.blacks(None,None,ctypes.c_long(0)); bx=np.zeros(k,np.int32); by=np.zeros(k,np.int32); L.blacks(p(bx),p(by),ctypes.c_long(k)); out.append(set(zip(bx.tolist(),by.tolist())))
    L.clear(); return out
TB=bytes([82,76])+bytes(254)
def rot(x,y,k):
    for _ in range(k%4): x,y=-y,x
    return x,y
def disp(w):
    "start heading north; returns dx,dy,net left turns (signed integer count)"
    x=y=0;h=0;q=0
    # heading before the first turn: north. V keeps heading: check
    for c in w:
        if c=='L': h=(h+3)%4; 
        else: h=(h+1)%4
        x+=STEP[h][0]; y+=STEP[h][1]
    return x,y,(-h)%4
def disp(w):
    "V-frame: ant travels north along a wall (its heading is then east). returns dx,dy,net left quarter turns mod 4"
    x=y=0;h=1
    for c in w:
        h=(h+3)%4 if c=='L' else (h+1)%4
        x+=STEP[h][0]; y+=STEP[h][1]
    return x,y,(1-h)%4
RV=re.compile("(?:%s)+"%V)
def runs(t,k=1): return [(m.start(),(m.end()-m.start())//32) for m in re.finditer("(?:%s){%d,}"%(V,k),t)]
def highway(t):
    "standard-type tail: 104-periodic for the last 1040 steps"
    return len(t)>1200 and t[-1144:-104]==t[-1040:]
def recipe(t,k=2,maxp=400):
    """steady unit: list of (len of run, growth, gap word after it) ; runs of at least k V's. None if not steady for 3 units"""
    d=runs(t,k)[:-1]; n=len(d)
    if n<4: return None
    c=[q for _,q in d]; g=[t[d[j][0]+32*c[j]:d[j+1][0]] for j in range(n-1)]   # g[j] = word after run j
    for p in range(1,min(maxp,n//3)+1):
        j=n-2; ok=0
        while j-2*p>=0 and g[j]==g[j-p] and c[j]-c[j-p]==c[j-p]-c[j-2*p]>=0: j-=1; ok+=1
        if ok>=2*p:
            a=n-1-p; gr=[c[i]-c[i-p] for i in range(a,n-1)]
            if sum(gr)==0: continue
            return dict(p=p,start=d[a][0],first=j+1,first_step=d[j+1][0],runs=[(c[i],c[i]-c[i-p],g[i]) for i in range(a,n-1)],pos=[d[i][0] for i in range(a-p,n)])
    return None
def norm(q): return -1 if q==3 else q
def clusters(r):
    """merge gaps joined by constant runs; list from one growing run to the next: (growth of the run before, [ (word, following const run) ...])"""
    R=r['runs']; n=len(R); s=next(i for i in range(n) if R[i][1]>0); out=[]
    for i in range(n):
        c,g,w=R[(s+i)%n]
        if g>0: out.append([c,g,[w]])
        else: out[-1][2]+= [c,w]
    return out
def cword(it): return "".join(V*e if isinstance(e,int) else e for e in it)
def analyse(t):
    """table-free reading of the final regime. returns dict or None"""
    r=recipe(t)
    if not r: return None
    C=clusters(r); L=[]
    turn=0; atoms=[]
    for c,g,it in C:
        w=cword(it); x,y,q=disp(w); q=norm(q); turn+=q
        L.append(dict(wall=c,growth=g,word=w,len=len(w),dx=x,dy=y,turn=q,items=it))
    atoms=[norm(disp(w)[2]) for _,_,w in r['runs']]
    laps=turn/4
    return dict(r=r,cl=L,turn=turn,laps=laps,atoms=atoms)
def check(t):
    a=analyse(t)
    if not a: return None
    cl=a['cl']; laps=a['laps']; out=dict(a)
    if laps<=0 or laps!=int(laps): out['bad']='turn'; return out
    laps=int(laps); 
    # positions of cluster starts over the unit, exact; shift of each cluster start in its own frame after one unit
    x=y=0; r=0; pos=[]
    for e in cl:                       # wall then cluster
        dx,dy=rot(0,4*e['wall'],r); x+=dx;y+=dy; pos.append((x,y,r)); dx,dy=rot(e['dx'],e['dy'],r); x+=dx;y+=dy; r+=e['turn']
    ux,uy=x,y                          # displacement of the whole unit (frame: first wall going north) with current wall lengths
    gx=gy=0; r=0; sh=[]
    for e in cl:                       # shift of the start of cluster after one unit = unit displacement + growth of walls before it
        dx,dy=rot(0,4*e['growth'],r); gx+=dx;gy+=dy; sx,sy=rot(ux+gx,uy+gy,-r); sh.append((sx,sy)); r+=e['turn']
    for e,s in zip(cl,sh): e['shift']=s; e['speed']=s[1]/(4*laps)*2   # blocks per two laps
    out['closing']=(ux,uy); out['unit_growth']=(gx,gy)
    out['laps']=laps; return out
