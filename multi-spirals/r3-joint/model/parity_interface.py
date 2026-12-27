"""Unknown corner odd-footprint equations on the diagonal U=(-2,2).
The known turns and the two unknown-path wall arms are fixed.
No restriction on the unknown turn word is used in this interface.
"""
import collections,bisect,json,itertools,math,random,sys,time
from cornerlocal import *
from module_search import kin,kout,norm
U=(-2,2)
def ray(q):
 x,y=q;k=x+y;p=x%2;z=(p-x)//2;return k,p,z
def cell(k,p,z):return p-2*z,k-p+2*z
def uwalls(P,Q,k,par,i):
 X,Y=P;Qx,Qy=Q;x=par;y=k-par;R=[]
 for u,v,j,c in VP:
  if (y-Y-v)%2:continue
  g=(y-Y-v)//2;a=x-X+2*g-u
  if a%4 or a//4<1:continue
  R.append((g,i,0,-a//4,j,c))
 for u,v,j,c in VO:
  if (Qx+u-x)%2:continue
  g=(Qx+u-x)//2;a=Qy+2*g+v-y
  if a%4 or a//4<0:continue
  R.append((g,i,2,a//4,j,c))
 return R
def fixed_rays(known,P,Q,patch=None):
 lo,hi=bounds([r for i,r in known])
 vals=[sum(P)+4+x+y for x,y,j,c in VP]+[sum(Q)+x+y for x,y,j,c in VO]
 if patch:
  x,X,y,Y=patch;vals.extend((x+y,X+Y))
 return min(lo,min(vals)-8),max(hi,max(vals)+8)
def known_events(known,P,Q,at,k,p):
 return sorted([e for i,row in known for e in events(row,k,p,i)]+uwalls(P,Q,k,p,at))
def requirements(E,at):
 # Prescribed suffix XOR on lift indices of the unknown corner's odd footprint.
 R={}
 for j,(g,i,part,a,b,c) in enumerate(E):
  threshold=-g+(0 if (at,1)<(i,part) else 1);val=int(c)^(j%2)
  if threshold in R and R[threshold]!=val:return None
  R[threshold]=val
 return R
def build(known,P,Q,at,patch=None,allow_unbounded=False):
 lo,hi=fixed_rays(known,P,Q,patch);req=[];bg=[];rays={};odd=0;required=[]
 if patch:
  lx,hx,ly,hy=patch
  for x in range(lx,hx+1):
   for y in range(ly,hy+1):
    k,p,z=ray((x,y));rays.setdefault((k,p),[]).append(z)
 # First inspect the two far strip residues. Outside the patch no unknown turn can occur.
 order=list(range(lo,lo+8))+list(range(hi-7,hi+1))+list(range(lo+8,hi-7))
 for k in order:
  for p in (0,1):
   E=known_events(known,P,Q,at,k,p);r=requirements(E,at)
   if r is None:return dict(status='global conflict',ray=(k,p))
   if not patch:
    # No restriction on footprint. In the far rays, any finite path must be absent,
    # but this bounds only the family arms; a later enlarged patch can include near rays.
    if r:req.append((k,p,sorted(r.items())))
    continue
   Z=sorted(rays.get((k,p),[]));R={len(Z):0}
   for z,v in r.items():
    i=bisect.bisect_left(Z,z)
    if i in R and R[i]!=v:return dict(status='patch conflict',ray=(k,p),threshold=z)
    R[i]=v
   D=sorted(R.items())
   for (i,a),(j,b) in zip(D,D[1:]):
    if a^b:
     assert i<j
     odd+=1;required.append((k,p,Z[i],Z[j-1]))
    req.append((k,p,Z[i:j],a^b))
   # No constraint below the first threshold; every other interval is independent.
   for z in Z:
    c=sum((g,i,b)<(-z,at,1) for g,i,b,x,y,l in E)%2
    bg.append((*cell(k,p,z),c))
 return dict(status='feasible',odd=odd,required=required,intervals=req,bg=bg,patch=patch)
def fixed_point(w,P,Q,known,at):
 positions=walk(w);Z=set()
 for x,y,j,c in positions:
  q=(x+P[0],y+P[1]);Z.symmetric_difference_update({q})
 assert tuple(P[i]+turn(w)[i] for i in (0,1))==Q
 x0=min(x+P[0] for x,y,j,c in positions)-1;x1=max(x+P[0] for x,y,j,c in positions)+1
 y0=min(y+P[1] for x,y,j,c in positions)-1;y1=max(y+P[1] for x,y,j,c in positions)+1
 a=build(known,P,Q,at,(x0,x1,y0,y1));assert a['status']=='feasible',a
 assert all(sum(cell(k,p,z) in Z for z in zz)%2==v for k,p,zz,v in a['intervals'])
 B={(x,y) for x,y,c in a['bg'] if c}
 # Add parity of all past translated footprints within patch.
 for x,y in Z:
  for l in range(1,2000):
   q=(x+2*l,y-2*l)
   if q[0]>x1 or q[1]<y0:break
   if q[0]>=x0 and q[1]<=y1:B.symmetric_difference_update({q})
 x,y=P;d=0
 for j,c in enumerate(w):
  assert ((x,y) in B)==(c=='L'),(j,x,y,c)
  B.symmetric_difference_update({(x,y)});d=(d+1-2*(c=='L'))%4;u,v=D[d];x+=u;y+=v
 assert (x,y,d)==(*Q,3)
 return a,len(Z)
if __name__=='__main__':
 R=json.load(open('double-beam.json'))[0]
 for bi,rows in enumerate(modules(R['sequence'])[:2]):
  for at in (0,1):
   x,y,w=rows[at];u,v,h=turn(w);P=(x,y);Q=(x+u,y+v);known=[(i,z) for i,z in enumerate(rows) if i!=at]
   a,n=fixed_point(w,P,Q,known,at);print('CONTROL',bi,at,'path',len(w),'odd',n,'required',a['odd'],'intervals',len(a['intervals']),flush=True)
