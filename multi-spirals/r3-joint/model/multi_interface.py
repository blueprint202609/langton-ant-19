import json,collections,itertools,random,sys,bisect
from parity_interface import *
from module_search import kin,kout,twist
def make_system(P,Q,boxes):
 r=len(P);rb=[];ix={};keys=[]
 for i,b in enumerate(boxes):
  lx,hx,ly,hy=b;D={}
  for x in range(lx,hx+1):
   for y in range(ly,hy+1):
    k,p,z=ray((x,y));D.setdefault((k,p),[]).append(z)
  for k,zz in D.items():
   zz.sort()
   for z in zz:ix[i,*k,z]=len(keys);keys.append((i,*k,z))
  rb.append(D)
 def sx(i,k,p,t):
  Z=rb[i].get((k,p),[]);a=bisect.bisect_left(Z,t)
  return 0 if a==len(Z) else 1<<ix[i,k,p,Z[a]]
 lo=10**9;hi=-lo
 for i in range(r):
  b=boxes[i];vals=[sum(P[i])+4+x+y for x,y,j,c in VP]+[sum(Q[i])+x+y for x,y,j,c in VO]+[b[0]+b[2],b[1]+b[3]]
  lo=min(lo,min(vals)-8);hi=max(hi,max(vals)+8)
 basis={};eqs=0;samples={}
 def add(v,c):
  nonlocal eqs
  eqs+=1
  while v:
   q=v.bit_length()-1
   if q not in basis:basis[q]=(v,c);return True
   w,d=basis[q];v^=w;c^=d
  return not c
 for k in range(lo,hi+1):
  for p in (0,1):
   E=sorted(e for i in range(r) for e in uwalls(P[i],Q[i],k,p,i));samples[k,p]=E
   for j,(g,h,part,a,b,c) in enumerate(E):
    v=0
    for i in range(r):v^=sx(i,k,p,-g+(0 if (i,1)<(h,part) else 1))
    if not add(v,int(c)^(j%2)):return None
 # starting and ending cell expressions as affine functions of suffix bits.
 cell_expr=[]
 for i,b in enumerate(boxes):
  lx,hx,ly,hy=b;D=[]
  for x in range(lx,hx+1):
   for y in range(ly,hy+1):
    k,p,z=ray((x,y));v=0;c=sum((g,j,part)<(-z,i,1) for g,j,part,a,b,l in samples[k,p])%2
    for j in range(r):v^=sx(j,k,p,z+(0 if j<i else 1))
    # initial = c xor v ; final differs in the own suffix threshold.
    end=v^sx(i,k,p,z+1)^sx(i,k,p,z)
    D.append([x,y,c,str(v),str(end)])
  cell_expr.append(D)
 return dict(nvars=len(keys),rank=len(basis),eqs=eqs,basis=[(str(v),c) for v,c in basis.values()],cells=cell_expr)
def make_keys():
 Keys=set()
 for a,b in itertools.product(range(2,9),repeat=2):
  for ys in set(itertools.permutations((0,a,a+b))):
   for ph in itertools.product(range(4),repeat=2):
    y0=ys[0];Y=[y-y0 for y in ys];X=[0,*ph]
    r=[(x,y,'') for x,y in zip(X,Y)]
    if not strip([((x-y)%4,y) for x,y in zip(X,Y)]):continue
    K=kin(r);J=twist(r)
    if strip([((x-y)%4,y) for y,x in J]):Keys.add(K)
 return sorted(Keys,key=lambda k:(max(abs(y) for y,x in k),k))
def generate(sh,ns,limit):
 rng=random.Random(6317);K=make_keys();print('KEYS',len(K),flush=True);out=[];stats=collections.Counter()
 # Explore input K, identity and twist output separately. Input K valid on straight strips.
 for i in range(limit):
  if i%ns!=sh:continue
  k=K[i%min(len(K),80)];mode='id' if (i//min(len(K),80))%2==0 else 'twist'
  outkey=k if mode=='id' else twist([(x,y,'') for y,x in k])
  P=[]
  for j,(y,x) in enumerate(k):
   # choose tangential lift (mod4) to keep all corners compact, but vary geometry.
   X=x+4*rng.randint(-3,1) if j else 0;P.append((X,y))
  Q=[];qx0=-rng.randint(3,16);qy0=-rng.randint(3,16)
  for j,(y,x) in enumerate(outkey):
   qx=qx0-y
   # outgoing residue preserved while choosing displacement in -3..-12 typical.
   qy=qy0+x;target=P[j][1]-rng.randint(3,12);qy+=4*round((target-qy)/4) if j else 0
   Q.append((qx,qy))
  if any((sum(p)-sum(q))%2==0 for p,q in zip(P,Q)):stats['heading_parity']+=1;continue
  boxes=[]
  for (x,y),(u,v) in zip(P,Q):
   m=rng.choice((1,2,3));boxes.append((min(x,u)-m,max(x,u)+m,min(y,v)-m,max(y,v)+m))
  area=sum((b[1]-b[0]+1)*(b[3]-b[2]+1) for b in boxes)
  if area>700:stats['area']+=1;continue
  stats['trials']+=1
  r=make_system(P,Q,boxes)
  if r is None:stats['xor_unsat']+=1;continue
  stats['xor_sat']+=1;out.append(dict(P=P,Q=Q,boxes=boxes,kin=k,kout=outkey,mode=mode,area=area,**r));print('JOB',mode,k,outkey,area,r['nvars'],r['rank'],flush=True)
  if len(out)>=80:break
 json.dump(out,open(f'multi-{sh}.json','w'));print('FINAL',dict(stats),flush=True)
if __name__=='__main__':
 sh,ns,N=map(int,sys.argv[1:]);generate(sh,ns,N)
