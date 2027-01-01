"""Independent closure verifier: no multiset splice implementation used.
Rebuild the entire concatenated word and both semi-infinite V tails,
then test all retired rays. Verify all arrows from a supplied finite
overapproximation of the reachable states. If the set is closed and no
terminal state exists, there is no legal finite word in this language.
"""
import collections,json,itertools,time
from verify_module import V
from pathlib import Path
C=json.load(open('R5-detour-transducer-catalog-newS.json'))
M={tuple(r)for r in json.load(open('R5-user-white-detour-three.json'))[0]['output']}
CERT=json.load(open('R5-frontier-catalog-cert.json'))
P={i:z['lane']['word']for i,z in enumerate(C)if z['lane']['heading']=='W'}
assert V in P.values()
L=max(u for u,r in M);U=min(u for u,r in M);SKY=L+3;GROUND=U-4
# Independent walk convention: x,y coordinates, direction vector directly;
# use integer cross product instead of heading modular updates.
def trace(w,x=0,y=0,dx=0,dy=1):
 E=[]
 for t,c in enumerate(w):
  E.append((x-y,y,t,c=='L'))
  dx,dy=(-dy,dx)if c=='L'else(dy,-dx)
  x+=dx;y+=dy
 assert (dx,dy)==(0,1)
 return E,x,y
V0,vx,vy=trace(V);assert (vx,vy)==(-4,0)
for i,w in P.items():
 A,x,y=trace(w);B,_,_=trace(V,x,y);du=x-y
 assert du%2==0 and du<=-2
 assert all(du-3<=u<=4 for u,_,_,_ in A+V0+B)
def row_from_json(x):return tuple(tuple(tuple(e)for e in r)for r in x)
sky={(z['r'],z['p'],row_from_json(z['H']))for z in CERT['sky']}
window={(z['u'],z['p'],row_from_json(z['H']))for z in CERT['window']}
ground={(z['r'],z['p'],row_from_json(z['H']))for z in CERT['ground']}
assert len(sky)==len(CERT['sky']) and len(window)==len(CERT['window']) and not ground

# Direct full word reconstruction, without using a precomputed local
# profile, prefix-state transition, or middle-range filter.
def direct(w):
 A,x,y=trace(w);du=x-y;dy=y;N=len(w)
 E=collections.defaultdict(list)
 for u,r,t,c in A:E[u].append((r,t,int(c)))
 pre=collections.defaultdict(list);post=collections.defaultdict(list)
 for u,r,t,c in V0:
  pre[u%4].append((u,r,t,int(c)))
  # shifted final V block
  post[(u+du)%4].append((u+du,r+dy,t+N,int(c)))
 I=set();hole=set();bad=False;front=[]
 for u in range(du-3,5):
  F=E[u].copy()
  for q,r,t,c in pre[u%4]:
   k=(q-u)//4
   if k<0:F.append((r,t+32*k,c))
  for q,r,t,c in post[u%4]:
   k=(q-u)//4
   if k>=0:F.append((r,t+32*k,c))
  if u<=du+4:
   front.append(tuple(sorted((r-dy,t-N,c)for r,t,c in F)))
   continue
  for p in (0,1):
   W=[c for r,t,c in sorted(F,key=lambda e:(-e[0],e[1]))if r%2==p]
   if not W:hole.add((u,p));continue
   if any(a==b for a,b in zip(W,W[1:])):bad=True
   if W[0]:I.add((u,p))
 assert len(front)==8
 return du,dy,tuple(front),I,hole,bad

def match(info,u,p,mem):
 du,dy,H,I,J,bad=info
 if bad:return False
 d=u-du;t=p^(dy&1)
 need={(x+d,r^t)for x,r in I};holes={(x+d,r^t)for x,r in J}
 high={a for a in mem if a[0]>u+4}
 return need<=high<=need|holes

def phase_valid(info,u,p):
 du,dy,*_=info
 d=u-du;t=p^(dy&1)
 return d%2==0 and t==((d%4)//2)

def terminal(info,u,p):
 if not match(info,u,p,M) or any(x<u-3 for x,r in M):return False
 for i,H in enumerate(info[2]):
  x=u+i-3
  for r in (0,1):
   W=[c for y,t,c in sorted(H,key=lambda e:(-e[0],e[1]))if (y+p)%2==r]
   if any(c!=(int((x,r)in M)^(j&1))for j,c in enumerate(W)):return False
 return True
I=direct('');assert I[0:2]==(0,0)
for r,p in [(0,0),(2,1)]:assert (r,p,I[2]) in sky
for u in range(L-4,SKY+1):
 if u%2==0:assert (u,(u%4)//2,I[2])in window
sky_arrows=window_arrows=entry_arrows=0;scans=0
for z in CERT['sky']:
 r,p=z['r'],z['p'];w=''.join(P[j]for j in z['path']);f=direct(w)
 assert f[2]==row_from_json(z['H']) and phase_valid(f,r,p) and match(f,r,p,set())
 for j,v in P.items():
  g=direct(w+v);scans+=1
  dest_u=r+g[0]-f[0];dest_p=(p+g[1]-f[1])%2
  H=g[2]
  # arbitrary translations by four of the old and new ports, provided
  # the old port was in the white sky. Test actual entry into window.
  if match(g,dest_u,dest_p,set()):
   assert (dest_u%4,dest_p,H)in sky
   sky_arrows+=1
  du=g[0]-f[0]
  for uu in range(SKY+1+du,SKY+1):
   if uu%4!=dest_u%4:continue
   assert uu-du>SKY
   if match(g,uu,dest_p,M):
    assert (uu,dest_p,H) in window
    entry_arrows+=1
 print('sky states checked',scans//len(P),'arrows',sky_arrows,'entries',entry_arrows,flush=True)
for i,z in enumerate(CERT['window']):
 u,p=z['u'],z['p'];w=''.join(P[j]for j in z['path']);f=direct(w)
 assert f[2]==row_from_json(z['H']) and phase_valid(f,u,p) and match(f,u,p,M)
 assert not terminal(f,u,p)
 for j,v in P.items():
  g=direct(w+v);scans+=1
  dest_u=u+g[0]-f[0];dest_p=(p+g[1]-f[1])%2
  if not match(g,dest_u,dest_p,M):continue
  assert dest_u>=GROUND,('ground reachable',i,j)
  assert (dest_u,dest_p,g[2])in window
  window_arrows+=1
 if i%10==9:print('window states checked',i+1,'arrows',window_arrows,flush=True)
print('COMPLETE',len(sky),len(window),'direct full histories',scans,'sky arrows',sky_arrows,'sky-to-window',entry_arrows,'window arrows',window_arrows,'terminal 0',flush=True)
Path('R5-frontier-independent-result.json').write_text(json.dumps(dict(sky=len(sky),window=len(window),direct_histories=scans,sky_arrows=sky_arrows,entry_arrows=entry_arrows,window_arrows=window_arrows,terminals=0,passed=True),indent=2))
