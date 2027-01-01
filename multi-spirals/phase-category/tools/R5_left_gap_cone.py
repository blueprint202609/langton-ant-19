"""Sufficient, unbounded lane-diagonal translation cone preserving ALL
ray orderings, not only colors. Same-tail slopes outside finite variable
interval. Shifts are even integers (generation units)."""
import json,collections,itertools
from pathlib import Path
V=json.load(open('outer-swap-with-three-followers.json'))['V']
H={'W':0,'N':1,'E':2,'S':3};D=[(0,1),(1,0),(0,-1),(-1,0)]
def walk(p,w):
 x,y,h=p;A=[]
 for t,c in enumerate(w):
  A.append((x-y,y,t,int(c=='L')))
  h=(h+(1 if c=='R' else -1))%4;dx,dy=D[h];x+=dx;y+=dy
 return A,(x,y,h)
def analyze(lanes):
 fixed=collections.defaultdict(list);data=[];all_u=[]
 for j,z in enumerate(lanes):
  p=(z['x'],z['y'],H[z['heading']]);q=(*z['exit'][:2],H[z['exit'][2]])
  W,e=walk(p,z['word']);assert e==q
  A,a=walk(p,V);B,b=walk(q,V);assert (a[0]-p[0])-(a[1]-p[1])==(b[0]-q[0])-(b[1]-q[1])==-4
  data.append((A,B,a[1]-p[1],b[1]-q[1],len(W)))
  for u,y,t,c in W:fixed[u,y%2].append((-y,j,t,c))
  all_u.extend(u for u,y,t,c in W+A+B)
 lo,hi=min(all_u),max(all_u)
 n=len(lanes);upper={(a,b):10**15 for a in range(n)for b in range(n)if a!=b}
 order_counts=collections.Counter()
 for u in range(lo-4,hi+5):
  for p in (0,1):
   rec=list(fixed[u,p])
   for j,(A,B,da,db,L) in enumerate(data):
    for side,rays,dy in ((-1,A,da),(1,B,db)):
     for v,y,t,c in rays:
      if (v-u)%4:continue
      k=(v-u)//4
      if side==-1 and k>=0 or side==1 and k<0:continue
      Y=y+k*dy
      if Y%2==p:rec.append((-Y,j,t+32*k+(L if side==1 else 0),c))
   rec.sort();assert all(r[3]==i%2 for i,r in enumerate(rec))
   for a,b in itertools.combinations(rec,2):
    ya,i,_,_=a;yb,j,_,_=b
    if i==j:continue
    # original a before b, after diagonal shifts -ya+2*s_i >= -yb+2*s_j.
    # equality allowed iff earlier lane has smaller lane index.
    bound=(yb-ya-(i>j))//2
    upper[i,j]=min(upper[i,j],bound);order_counts[i,j]+=1
 return upper,order_counts
if __name__=='__main__':
 L=json.load(open('R5-left-corner-to-left-corner.json'))['lanes']
 U,C=analyze(L)
 print('bounds s_j-s_i <= bound')
 for i in range(5):
  print(i+1,[None if i==j or U[i,j]>10**12 else U[i,j]for j in range(5)])
 print('order pair counts',dict(C))
 g0=[L[i]['x']-L[i+1]['x']for i in range(4)];g1=[L[i]['exit'][1]-L[i+1]['exit'][1]for i in range(4)]
 B=dict(entry_gaps=g0,exit_gaps=g1,delta=[b-a for a,b in zip(g0,g1)],constraints=[dict(i=i+1,j=j+1,upper=v)for (i,j),v in U.items()if v<10**12],order_counts={f'{i+1}->{j+1}':v for (i,j),v in C.items()})
 Path('R5-left-gap-cone.json').write_text(json.dumps(B,indent=2))
