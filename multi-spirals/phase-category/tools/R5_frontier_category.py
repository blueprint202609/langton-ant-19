"""Exact eight-column transfer category for the finite W catalogue.
State = full event histories in [cur_u-3,cur_u+4], relative to the port.
M is a finite set of black rays. All earlier/higher rays are irrevocably
validated. All later/lower rays are pure outgoing infinite V until edited.
White sky/ground quotient by translations 4 along u (and even y).
A requested state cap is only a computation cap, not a proof of absence.
"""
from verify_module import *
import json,sys,collections,time
from pathlib import Path
CAT=json.load(open('R5-detour-transducer-catalog-newS.json'))
M=set(map(tuple,json.load(open('R5-user-white-detour-three.json'))[0]['output']))
L=max(u for u,r in M);U=min(u for u,r in M)
V0,_=walk((0,0,0),V)
def tail_all(u):
 return tuple(sorted((y,t+32*((v-u)//4),c)for v,y,t,c,*_ in V0 if (v-u)%4==0))
FULL={u:tail_all(u)for u in range(-200,5)}
def intrinsic_events(l):
 p,A,q=data(l);E,_=walk(p,V);F,_=walk(q,V);du=q[0]-q[1];dy=q[1]
 assert du<=-2 and du%2==0 and all(du-3<=e[0]<=4 for e in A+E+F)
 H=collections.defaultdict(list)
 for u,y,t,c,*_ in A:H[u].append((y,t,c))
 for u in range(du-3,5):
  for v,y,t,c,*_ in E:
   n=(v-u)//4
   if (v-u)%4==0 and n<0:H[u].append((y,t+32*n,c))
  for v,y,t,c,*_ in F:
   n=(v-u)//4
   if (v-u)%4==0 and n>=0:H[u].append((y,t+len(A)+32*n,c))
 return du,dy,{u:tuple(sorted(H[u]))for u in range(du-3,5)}

def valid_events(H,colors,par=0):
 for r in (0,1):
  v=[c for y,t,c in sorted(H,key=lambda e:(-e[0],e[1]))if (y+par)%2==r]
  if any(c!=(((colors>>r)&1)^ (k%2))for k,c in enumerate(v)):return False
 return True
# A column read mask: possibilities for initial color pair.
def accepts(H):
 return sum(1<<c for c in range(4) if valid_events(H,c))
def mask(U,par):
 return int((U,par)in M)+2*int((U,par^1)in M)
def color(U,par,rel):
 return 0 if U is None else mask(U+rel,par)
# Every state has the same 8 columns. Store actual histories rather than
# their color quotient. Equal states give identical future behavior.
initial=tuple(FULL[u]for u in range(-3,5))
P=[]
for i,z in enumerate(CAT):
 l=z['lane']
 if l['heading']!='W':continue
 du,dy,H=intrinsic_events(l)
 # B-H mid difference on old active rays; all other rays old pure.
 delta={}
 for u in range(-3,5):
  a=collections.Counter(H.get(u,FULL[u]));a.subtract(FULL[u])
  delta[u]=a
 mid=[(u,accepts(H[u]))for u in range(du+5,-3)]
 post=tuple(tuple(sorted((y-dy,t-l['steps'],c)for y,t,c in H[du+u]))for u in range(-3,5))
 P.append(dict(idx=i,du=du,dy=dy,n=l['steps'],word=l['word'],H=H,delta=delta,mid=mid,end=post))
print('profiles',len(P),'white-mid candidates',sum(all(a&1 for u,a in z['mid'])for z in P),flush=True)
# For a fixed position & parity, filter the middle rays first.
cache={}
def candidates(u,p):
 key=(u,p)
 if key not in cache:
  cache[key]=[z for z in P if all(A>>(color(u,p,r))&1 for r,A in z['mid'])]
 return cache[key]

def step(old,z,u,p):
 du,dy,n=z['du'],z['dy'],z['n'];new=[]
 # Only 8 columns need an exact multiset update; middle is already checked.
 for j,r in enumerate(range(-3,5)):
  a=collections.Counter(old[j]);a.update(z['delta'][r])
  if any(v<0 for v in a.values()):raise AssertionError('negative history')
  H=tuple(sorted(a.elements()))
  if r>du+4:
   if not valid_events(H,color(u,p,r)):return None
  else:new.append((r-du,tuple(sorted((y-dy,t-n,c)for y,t,c in H))))
 R=list(z['end'])
 for r,H in new:R[r+3]=H
 return tuple(R)
def can_stop(H,u,p):
 if u is not None and any(x<u-3 for x,r in M):return False
 return all(valid_events(a,color(u,p,r)) for r,a in zip(range(-3,5),H))

# check exact splicing with random words and independent template history.
def controls():
 import random
 rng=random.Random(12);tested=0
 for _ in range(100):
  seq=rng.choices(P,k=5);w='';cur=(0,0,0);H=initial
  for z in seq:
   w+=z['word'];q=walk((0,0,0),w)[1]
   # Ignore retirement here: obtain the new history directly.
   R=list(z['end'])
   for j,r in enumerate(range(-3,5)):
    if r>z['du']+4:continue
    a=collections.Counter(H[j]);a.update(z['delta'][r]);assert all(c>=0 for c in a.values())
    R[r-z['du']+3]=tuple(sorted((y-z['dy'],t-z['n'],c)for y,t,c in a.elements()))
   H=tuple(R)
   Z=dict(x=0,y=0,heading='W',word=w,steps=len(w),exit=[*q[:2],'W'])
   du,dy,HH=intrinsic_events_long(Z)
   direct=tuple(tuple(sorted((y-dy,t-len(w),c)for y,t,c in HH[du+r]))for r in range(-3,5))
   assert H==direct
   tested+=1
 print('frontier splice control prefixes',tested,flush=True)
def intrinsic_events_long(l):
 p,A,q=data(l);E,_=walk(p,V);F,_=walk(q,V);du=q[0]-q[1];dy=q[1]
 T=templates(l,0);out={}
 for u in range(du-3,du+5):
  r=u%4;m=(u-r)//4
  out[u]=tuple(sorted((a[4]+a[5]*m,a[6]+a[7]*m,a[8])for a in T if a[0]==r and a[2]<=m<=a[3]))
 return du,dy,out
controls()
# Sky closure: port u > L+3. Its frontier may overlap input only when
# u-3 <= L; choose u>L+3. All edits in a step whose destination is still
# in the sky can be evaluated with white input. Sky transitions are
# invariant under u+4 and y+2. Every source residue represents all
# sufficiently high such positions, since starting position is arbitrary.
# Use exact quotient by u residue and y parity. Store representative path.
SKY=L+3
GROUND=U-4
# choose strict sky > SKY; strict ground < GROUND.
cap=int(sys.argv[1])if len(sys.argv)>1 else 20000
S=collections.deque();seen={};paths={}
# initial start, phase 0/3 by u residue ↔ y parity.
for r,p in [(0,0),(2,1)]:
 key=(r,p,initial);seen[key]=();S.append(key)
sky_complete=True;edges=0
while S:
 r,p,H=S.popleft();path=seen[(r,p,H)]
 for z in candidates(None,p):
  HH=step(H,z,None,p)
  if HH is None:continue
  key=((r+z['du'])%4,(p+z['dy'])%2,HH)
  edges+=1
  if key not in seen:
   seen[key]=path+(z['idx'],);S.append(key)
   if len(seen)>cap:sky_complete=False;S.clear();break
print('white sky',len(seen),'edges',edges,'closed',sky_complete,flush=True)
# Actual window search. Use explicit u values, including jumps from the
# abstract sky by one piece. The current state must include the actual
# u and y parity. Retain one word witness and initial port for each state.
# Store path via initial u and profile sequence; position of sky prefix
# reconstructed by subtracting the sum of du.
D={z['idx']:z for z in P}
def start_for(u,path):return u-sum(D[j]['du']for j in path)
Q=collections.defaultdict(dict)
for r,p,H in seen:
 path=seen[(r,p,H)]
 for z in P:
  # from sky to finite window. Upper/low positions determined by du.
  for newu in range(SKY+1+z['du'],SKY+1):
   if newu%4!=(r+z['du'])%4:continue
   oldu=newu-z['du']
   if oldu<=SKY:continue
   if z not in candidates(oldu,p):continue
   HH=step(H,z,oldu,p)
   if HH is None:continue
   K=( (p+z['dy'])%2,HH)
   Q[newu].setdefault(K,path+(z['idx'],))
# adjacent initial starts can be < sky, but all black must be to left of
# initial+4. The pure V before the core is legal only on white.
for u in range(L-4,SKY+1):
 if u%2:continue
 p=(u%4)//2
 Q[u].setdefault((p,initial),())
print('initial window states',sum(map(len,Q.values())),flush=True)
G=collections.deque();Gseen={};states=0;limit=False;found=None;win_cert=[]
for u in range(SKY,GROUND-1,-1):
 for (p,H),path in list(Q.pop(u,{}).items()):
  states+=1
  win_cert.append(dict(u=u,p=p,path=path,H=H))
  if can_stop(H,u,p):found=(u,p,path);break
  for z in candidates(u,p):
   HH=step(H,z,u,p)
   if HH is None:continue
   v=u+z['du'];q=(p+z['dy'])%2
   pp=path+(z['idx'],)
   if v<GROUND:
    if (v%4,q,HH)not in Gseen:Gseen[(v%4,q,HH)]=(v,pp);G.append((v%4,q,HH))
   else:Q[v].setdefault((q,HH),pp)
  if states>cap:limit=True;break
 if found or limit:break
 print('column',u,'states',states,'pending',sum(map(len,Q.values())),'ground',len(Gseen),flush=True)
while not found and not limit and G:
 r,p,H=G.popleft();u,path=Gseen[(r,p,H)]
 if can_stop(H,None,p):found=(u,p,path);break
 for z in candidates(None,p):
  HH=step(H,z,None,p)
  if HH is None:continue
  v=u+z['du'];q=(p+z['dy'])%2;key=(v%4,q,HH)
  if key not in Gseen:
   Gseen[key]=(v,path+(z['idx'],));G.append(key)
   if len(Gseen)>cap:limit=True;break
print('window states',states,'ground',len(Gseen),'closed',not limit,'found',bool(found),flush=True)
if found:
 u,p,path=found;w=''.join(D[j]['word']for j in path);s=start_for(u,path)
 t=p^((sum(D[j]['dy']for j in path))%2)
 q=walk((s+t,t,0),w)[1]
 lane=dict(x=s+t,y=t,heading='W',word=w,steps=len(w),exit=[*q[:2],'W'])
 bad,O,n,rd,wide=eval_history(templates(lane,0),M)
 print('witness',path,len(w),'errors',len(bad),'wide',len(wide),flush=True)
 assert not bad and not wide
 Path('R5-frontier-catalog-witness.json').write_text(json.dumps(dict(lane=lane,input=sorted(M),output=sorted(O),path=path,checks=n,reads=rd),indent=2))
Path('R5-frontier-catalog-result.json').write_text(json.dumps(dict(sky=len(seen),sky_complete=sky_complete,finite_states=states,ground=len(Gseen),complete=sky_complete and not limit,found=bool(found)),indent=2))

Path('R5-frontier-catalog-cert.json').write_text(json.dumps(dict(sky=[dict(r=r,p=p,H=H,path=path)for(r,p,H),path in seen.items()],window=win_cert,ground=[dict(r=r,p=p,H=H,position=u,path=path)for(r,p,H),(u,path)in Gseen.items()]),indent=2))
