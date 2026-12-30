"""Search legal primitive 3-layer straight walls by exchanging subpaths of
existing legal wall words. Every replacement retains each layer's displacement.
No assertion about a global corner or finite start."""
from itertools import product
from collections import defaultdict,deque
import functools,json,random,sys
D=((0,1),(1,0),(0,-1),(-1,0))
V='RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'
W=['LRLRLRRRRLRLRLLL','LRLRRRRLRLRLLLLR','LRRRRLRLRLLLLRLR','RRRLRLRLLLLRLRLR',V]+open('walls24.txt').read().split()
@functools.lru_cache(None)
def walk(w):
 x=y=d=0;p=[(x,y,d)];last={}
 for c in w:
  if (x,y) in last and last[x,y]==c:return None
  last[x,y]=c;d=(d+(1 if c=='R' else -1))%4;u,v=D[d];x+=u;y+=v;p.append((x,y,d))
 if p[-1]!=(-4,0,0):return None
 return tuple(p)
@functools.lru_cache(None)
def ev(row):
 w,X,Y=row;p=walk(w)
 if p is None:return None
 E=defaultdict(list)
 for j,c in enumerate(w):
  x,y,d=p[j];E[(y+Y)%2,(x+X-y-Y)%4].append((-(y+Y),x,j,c))
 return {k:tuple(sorted(v))for k,v in E.items()}
def legal(rows):
 E=defaultdict(list)
 for i,row in enumerate(rows):
  z=ev(row)
  if z is None:return False
  for k,a in z.items():
   E[k].extend((y,i,x,j,c)for y,x,j,c in a)
 for v in E.values():
  last='L'
  for e in sorted(v):
   if e[-1]==last:return False
   last=e[-1]
 return True
def canonical(rows):
 X,Y=rows[0][1:];return tuple((w,(x-X)%4,y-Y)for w,x,y in rows)
def splits(rows):
 return sum(legal((rows[i],)) and legal(tuple(rows[j]for j in range(3)if i!=j))for i in range(3))
def share(row,other):
 w,X,Y=row;z,U,T=other;p=walk(w);q=walk(z)
 A=defaultdict(list)
 for i,(x,y,d)in enumerate(p):A[((x+X)%4,y+Y,d)].append((i,x+X))
 by=defaultdict(list)
 for j,(x,y,d)in enumerate(q):
  for i,t in A[((x+U)%4,y+T,d)]:by[t-x-U].append((i,j))
 for v in by.values():
  for i,j in v:
   for k,l in v:
    if i<k and j<l and w[i:k]!=z[j:l]:
     a=w[:i]+z[j:l]+w[k:];b=z[:j]+w[i:k]+z[l:]
     if walk(a) is not None and walk(b) is not None:yield ((a,X,Y),(b,U,T))
def variants(rows):
 for i,j in ((0,1),(0,2),(1,2)):
  for a,b in share(rows[i],rows[j]):
   r=list(rows);r[i]=a;r[j]=b;yield canonical(r)
def seeds():
 seen=set()
 pairs=[]
 for w,z in product(W,repeat=2):
  for Y in range(-8,9):
   for X in range(4):
    if (X-Y)%2:continue
    r=((w,0,0),(z,X,Y))
    if legal(r):pairs.append(r)
 print('PAIRS',len(pairs),flush=True)
 for r in pairs:
  for Y in range(-8,9):
   for X in range(4):
    if (X-Y)%2:continue
    for j in range(3):
     a=canonical(r[:j]+((V,X,Y),)+r[j:])
     if a in seen:continue
     seen.add(a)
     if legal(a):yield a
def main():
 P=list(seeds());print('TRIPLE SEEDS',len(P),flush=True)
 seen=set(P);rng=random.Random(191)
 for depth in range(1,9):
  out=[];raw=0;ok=0
  for a in P:
   for r in variants(a):
    raw+=1
    if r in seen:continue
    seen.add(r)
    if not legal(r):continue
    ok+=1;s=splits(r)
    if s==0:
     print('PRIMITIVE',r,flush=True);json.dump(r,open('primitive.json','w'));return
    out.append((s,rng.random(),r))
  out.sort();P=[r for s,k,r in out[:10000]]
  print('DEPTH',depth,'raw',raw,'valid',ok,'states',len(seen),'beam',len(P),'best',out[0][0]if out else None,flush=True)
  if not P:break
 print('FINAL no primitive',flush=True)
if __name__=='__main__':main()
