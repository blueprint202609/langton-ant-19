import sys,json,itertools,collections,functools
from pathlib import Path
from corners_mixed import walk,strip,WALLS
from obstruction import gaps
P=[walk(w)[0] for w in WALLS]
# outgoing layer i at generation g, incoming next layer at same g (or g+1 at wrap).
# No corner reads can occur between these two stages.
@functools.lru_cache(None)
def cross(wo,wi,X,Y):
 # outgoing origin=(0,0), incoming origin=(X,Y)
 A=P[wo];B=P[wi];xx={-y for x,y,c in A};yy={Y+y for x,y,c in B}
 for x in xx:
  for y in yy:
   out=[((u-y)//4,j,c) for j,(u,v,c) in enumerate(A) if -v==x and (u-y)%4==0 and u>=y]
   inc=[(-(x-X-u)//4,j,c) for j,(u,v,c) in enumerate(B) if Y+v==y and (x-X-u)%4==0 and x-X-u>=4]
   if out and inc and max(out)[-1]==min(inc)[-1]:return False
 return True
I=[(a,b,Y,(h+Y)%4) for a,b in itertools.product(range(4),repeat=2) for Y in range(-8,9) for h in range(4) if strip(WALLS[a],WALLS[b],Y,h)]
print('interfaces',I)
for i,l in enumerate(Path(__file__).with_name('cases.txt').read_text().splitlines()):
 X,Y,w,z,a,b,c,d=l.split();X=int(X);Y=int(Y);_,(x,y,_)=walk(w);_,(u,v,_)=walk(z)
 ok=cross(WALLS.index(c),WALLS.index(b),X-x,Y-y) and cross(WALLS.index(d),WALLS.index(a),-2-X-u,2-Y-v)
 assert not ok,(i,l)
print('six previous cases independently rejected')
N=int(sys.argv[1]) if len(sys.argv)>1 else 9
P0=[(x,y) for x in range(-N,N+1) for y in range(-N,N+1) if abs(x)+abs(y)<=N and (x+y)%2]
st=collections.Counter();hits=[]
for a,b,Y,Xmod in I:
 for c,d,Z,Hmod in I:
  for X in range(-20,21):
   if X%4!=Xmod:continue
   for x,y in P0:
    u=x-X-Z
    if abs(u)>N:continue
    for v in range(-N,N+1):
     if abs(u)+abs(v)>N or (u+v)%2!=1 or (Y+v-y)%4!=Hmod:continue
     st['geometries']+=1
     if not cross(c,b,X-x,Y-y):st['cross01']+=1;continue
     if not cross(d,a,-2-X-u,2-Y-v):st['cross10']+=1;continue
     st['pass']+=1
     hits.append((abs(x)+abs(y)+abs(u)+abs(v),X,Y,x,y,u,v,a,b,c,d))
hits.sort();print('stats',dict(st),'cache',cross.cache_info());print('min',hits[:20]);Path(__file__).with_name('geometry.json').write_text(json.dumps(hits))
