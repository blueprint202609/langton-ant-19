"""Exchange-and-repair synthesis on periodic wall paths.
Intermediate illegal exchanges are retained in a bounded beam; every final
candidate is tested by exact original ray-sorter and local read alternation."""
import splice,functools,random,json
from collections import defaultdict
from itertools import combinations
D=splice.D
rng=random.Random(729)
@functools.lru_cache(None)
def geo(w):
 x=y=d=0;p=[(x,y,d)]
 for c in w:
  d=(d+(1 if c=='R' else -1))%4;u,v=D[d];x+=u;y+=v;p.append((x,y,d))
 assert p[-1]==(-4,0,0)
 return tuple(p)
@functools.lru_cache(None)
def cost(rows):
 E=defaultdict(list);bad=0
 for i,(w,X,Y)in enumerate(rows):
  p=geo(w);last={}
  for j,c in enumerate(w):
   x,y,d=p[j]
   bad+=last.get((x,y))==c;last[x,y]=c
   E[(y+Y)%2,(x+X-y-Y)%4].append((-(y+Y),i,x,j,c))
 for es in E.values():
  last='L'
  for e in sorted(es):
   bad+=e[-1]==last;last=e[-1]
 return bad
def rot(rows):
 for i,(w,X,Y)in enumerate(rows):
  for t,(x,y,d)in enumerate(geo(w)[:-1]):
   if t and d==0:
    rr=list(rows);rr[i]=(w[t:]+w[:t],X+x,Y+y);yield splice.canonical(rr)
def match(row,other):
 w,X,Y=row;z,U,T=other;A=defaultdict(list)
 for i,(x,y,d)in enumerate(geo(w)):A[((x+X)%4,y+Y,d)].append((i,x+X))
 by=defaultdict(list)
 for j,(x,y,d)in enumerate(geo(z)):
  for i,t in A[((x+U)%4,y+T,d)]:by[t-x-U].append((i,j))
 return by
def swaps(rows):
 for i,j in combinations(range(3),2):
  w,X,Y=rows[i];z,U,T=rows[j]
  for v in match(rows[i],rows[j]).values():
   for a,b in v:
    for c,d in v:
     if a<c and b<d and w[a:c]!=z[b:d]:
      rr=list(rows);rr[i]=(w[:a]+z[b:d]+w[c:],X,Y);rr[j]=(z[:b]+w[a:c]+z[d:],U,T)
      yield splice.canonical(rr)
def main():
 seeds=list(splice.seeds());print('SEEDS',len(seeds),flush=True)
 seen=set();states=[]
 for r in seeds:
  if r in seen:continue
  seen.add(r);states.append(r)
  for a in rot(r):
   if a not in seen:
    seen.add(a)
    if cost(a)<=1:states.append(a)
 rng.shuffle(states);P=states[:5000]
 print('ROTATED',len(states),flush=True)
 for depth in range(1,8):
  C=[];legal=0;new=0;raw=0;best=999
  for a in P:
   for r in swaps(a):
    raw+=1
    if r in seen:continue
    seen.add(r);new+=1
    v=cost(r);best=min(best,v)
    if v==0:
     assert splice.legal(r);legal+=1;s=splice.splits(r)
     if s==0:print('PRIMITIVE',r,flush=True);json.dump(r,open('primitive-beam.json','w'));return
     score=s
    elif v<=4:score=3+v
    else:continue
    C.append((score,rng.random(),r))
  C.sort();P=[r for _,_,r in C[:6000]]
  print('DEPTH',depth,'raw',raw,'new',new,'legal',legal,'best',best,'beam',len(P),flush=True)
  if not P:break
 print('FINAL no primitive',flush=True)
if __name__=='__main__':main()
