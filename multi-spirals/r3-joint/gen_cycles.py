import random,sys,json,itertools,collections
from pathlib import Path
import gzip
sys.path.insert(0,str(Path(__file__).resolve().parent/'model'))
from multi_interface import make_keys,make_system
from cornerlocal import rot
from module_search import kin,kout,twist
rng=random.Random(62918);D=(-2,2)
# All starts at a given corner must have same checkerboard parity (each lap has even length).
P0=[k for k in make_keys() if all((x+y)%2==0 for y,x in k)]
P0.sort(key=lambda k:(max(y for y,x in k)-min(y for y,x in k),k))
P0=P0[:36]
def geom(Kin,Kout):
 P=[(0,0)]+[(x+4*rng.choice((-1,0,1)),y) for y,x in Kin[1:]]
 # baseline displacement, nonidentity relative outgoing offsets
 dx=-rng.randint(3,8);dy=-rng.randint(3,8)
 if (dx+dy)%2==0:dy-=1
 Q=[(dx,dy)]+[(dx-y,dy+x+4*rng.choice((-1,0,1))) for y,x in Kout[1:]]
 return P,Q
def gsize(P,Q,margin):
 return [(min(x,u)-margin,max(x,u)+margin,min(y,v)-margin,max(y,v)+margin) for (x,y),(u,v) in zip(P,Q)]
def absolute(Ps,Qs):
 # First-lap absolute displacement minus four fixed corners must be a multiple of 4.
 x,y=Ps[0][1]
 sx,sy=map(sum,zip(*(rot(*Q[0],-i) for i,Q in enumerate(Qs))))
 return (x-sx)%4,(y-sy)%4
A=[];S=collections.Counter()
for t in range(5000):
 a=rng.choice(P0)
 K=[a,a,a,a] if t%3==0 else [a]+[rng.choice(P0) for _ in range(3)]
 K.append(twist([(x,y,'') for y,x in a]))
 ps=[];qs=[]
 for i in range(4):
  P,Q=geom(K[i],K[i+1]);ps.append(P);qs.append(Q)
 # Adjust last corner's baseline translation to force absolute first-lap closure mod4.
 x,y=absolute(ps,qs)
 u,v=rot(x if x<2 else x-4,y if y<2 else y-4,3)
 qs[3]=[(x+u,y+v) for x,y in qs[3]]
 if absolute(ps,qs)!=(0,0):raise AssertionError('absolute closure')
 # Check all relative interface and endpoint parity constraints.
 if any((sum(p)-sum(q))%2==0 for P,Q in zip(ps,qs) for p,q in zip(P,Q)):
  S['end_parity']+=1;continue
 boxes=[gsize(P,Q,1 if t%2==0 else 2) for P,Q in zip(ps,qs)]
 areas=[sum((b-a+1)*(d-c+1) for a,b,c,d in B) for B in boxes]
 if max(areas)>700:continue
 # All four corners must pass joint XOR feasibility; don't send incompatible cycles to SAT.
 S['geometry_cycles']+=1
 r=[make_system(P,Q,B) for P,Q,B in zip(ps,qs,boxes)]
 if any(x is None for x in r):S['xor_fail']+=1;continue
 S['xor_pass']+=1
 if any(any(not(b[0]<=p[0]<=b[1] and b[2]<=p[1]<=b[3]) for p in (a,c)) for B,P,Q in zip(boxes,ps,qs) for b,a,c in zip(B,P,Q)):raise AssertionError
 for i,(P,Q,B,area) in enumerate(zip(ps,qs,boxes,areas)):
  A.append(dict(cycle=t,side=i,P=P,Q=Q,boxes=B,area=area,kin=K[i],kout=K[i+1],rank=r[i]['rank'],nvars=r[i]['nvars']))
 if len(A)>=400:break
A.sort(key=lambda r:(r['area'],r['nvars']-r['rank']))
json.dump(A,open('geometries.json','w'))
print('keys',len(P0),'stats',dict(S),'cases',len(A),flush=True)
