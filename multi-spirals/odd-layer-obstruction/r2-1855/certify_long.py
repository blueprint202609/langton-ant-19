#!/usr/bin/env python3
"""Check a three-block affine signature by a finite folding induction.
Uses the folding test in blueprint202609/langton-ant-19/multi-spirals/r2-variants/verify_connection.py,
with arbitrary central-band widths and each axis's actual growth direction.
"""
import sys,json
V='RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'; D=((0,1),(1,0),(0,-1),(-1,0))
SEED=[(-2,1),(3,4),(4,4),(5,5),(2,7),(4,7),(5,8),(5,9),(6,9),(5,10)]
class Ant:
 def __init__(self,B):self.B=set(B);self.x=self.y=self.d=0
 def step(self):
  z=(self.x,self.y);b=z in self.B
  if b:self.B.remove(z)
  else:self.B.add(z)
  self.d=(self.d+(-1 if b else 1))%4;u,v=D[self.d];self.x+=u;self.y+=v
  return 'L' if b else 'R'
 def pose(self):return self.x,self.y,self.d

def verify(job,t,p,delta):
 extra=list(zip(job[5::2],job[6::2]))
 assert len(extra)==job[4] and len(set(extra))==len(extra)
 a=Ant(set(SEED)^set(extra))
 for _ in range(t):a.step()
 B0=a.B.copy(); pose=a.pose();w=''.join(a.step() for _ in range(400000));runs=[];i=0
 while i+32<=len(w):
  if w.startswith(V,i):
   j=i
   while w.startswith(V,j):j+=32
   runs.append((i,(j-i)//32));i=j
  else:i+=1
 assert runs[0][0]==0 and len(runs)>2*p
 seq=[]
 for j in range(p):
  i,n=runs[j];k,m=runs[j+p];g=m-n;gap=w[i+32*n:runs[j+1][0]]
  assert w[k+32*m:runs[j+p+1][0]]==gap and g>=0
  if g:seq.append((V,n,g))
  else:seq.append((V*n,1,0))
  if gap:seq.append((gap,1,0))
 assert sum(len(v)*g for v,n,g in seq)==delta
 L=runs[p][0];assert sum(len(v)*n for v,n,g in seq)==L
 assert ''.join(v*(n+g) for v,n,g in seq)==w[L:runs[2*p][0]]
 # Replay base block on actual state, collect reads and affine point labels.
 a=Ant(B0);a.x,a.y,a.d=pose;R=set();blocks=[];labels=[];dx0=dy0=0
 for v,n,g in seq:
  x,y,d=a.pose(); pts=[]
  for c in v:
   z=(a.x,a.y);pts.append(z);R.add(z);assert a.step()==c
  u,vv=a.x-x,a.y-y
  if g: assert abs(u)+abs(vv)==4 and d==a.d
  else:assert n==1
  for xx,yy in pts:labels.append((xx,yy,dx0,dy0,u if g else 0,vv if g else 0,n,g))
  for _ in range(n-1):
   for c in v:R.add((a.x,a.y));assert a.step()==c
  dx0+=g*u;dy0+=g*vv
 X,Y,dd=a.pose();X-=pose[0];Y-=pose[1];assert dd==pose[2] and abs(X)==abs(Y)==4 and dx0==dy0==0
 # A label in group m has displacement m*(X,Y) plus earlier growth contributions.
 labels=[(x,y,gx+X,gy+Y,u,v,n,g) for x,y,gx,gy,u,v,n,g in labels]
 def bands(axis):
  lo0,lo1,hi0,hi1=-100000,100000,-100000,100000
  def low(x,d):
   nonlocal lo0,lo1,hi0,hi1
   if d==-4:lo0=max(lo0,x-3)
   elif d==0:lo1=min(lo1,x-4)
   elif d==4:hi1=min(hi1,x)
   else:raise ValueError(('low slope',d))
  def high(x,d):
   nonlocal lo0,lo1,hi0,hi1
   if d==4:hi1=min(hi1,x+4)
   elif d==0:hi0=max(hi0,x+5)
   elif d==-4:lo0=max(lo0,x+1)
   else:raise ValueError(('high slope',d))
  for z in labels:
   x,d,u,n,g=z[axis],z[axis+2],z[axis+4],z[6],z[7]
   if not u:low(x,d);high(x,d)
   elif u==4:low(x,d);high(x+4*(n-1),d+4*g)
   elif u==-4:low(x-4*(n-1),d-4*g);high(x,d)
   else:raise ValueError('stride')
  # Same exact low/high test as repository. choose small finite band with width >=4.
  if lo0>lo1 or hi0>hi1:return []
  return [(l,h) for l in range(max(lo0,-1000),min(lo1,1000)+1) for h in range(max(hi0,l+4,-1000),min(hi1,1000)+1)]
 xs,ys=bands(0),bands(1)
 for l,h in xs:
  for Lb,H in ys:
   def fold(z):
    x,y=z;return (x+4 if x<l else x-4 if x>=h else x,y+4 if y<Lb else y-4 if y>=H else y)
   pre=set()
   for x,y in B0:
    for i in (-4,0,4):
     for j in (-4,0,4):
      z=x+i,y+j
      if fold(z)==(x,y):pre.add(z)
   diff=a.B^pre;safe=set();ok=True
   for z in diff:
    z=fold(z)
    while z not in safe:
     if z in R:ok=False;break
     safe.add(z);z=fold(z)
    if not ok:break
   if ok:return dict(id=job[0],start=t,pose=pose,base_length=L,delta=delta,read_count=len(R),labels=len(labels),fold=[l,h,Lb,H],diff=len(diff),safe=len(safe),certified=True,seq=seq)
 return dict(id=job[0],start=t,certified=False,band_options=[len(xs),len(ys)])

if __name__=='__main__':
 jobs={int(r.split()[0]):list(map(int,r.split())) for r in open(sys.argv[1])}
 for line in open(sys.argv[2]):
  r=line.strip().split(',');i=int(r[0]);
  if r[6]!='R1-screen':continue
  try:out=verify(jobs[i],int(r[7]),int(r[9]),int(r[8]))
  except (AssertionError,ValueError,IndexError) as e:out=dict(id=i,certified=False,error=repr(e))
  print(json.dumps(out),flush=True)
