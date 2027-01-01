"""Exact two-object angular frontier of V and BA cut types.

State (mode, y%2, past history in virtual columns -3..4).
Physical u = virtual u + 2*mode.  A: 0->1, zero virtual progress;
B: 1->0, four columns.  Original words at 0, reverse complements at 1.
Retirement is proven by the checked support bounds of every generator.
Same-cell moments are compressed in the six-element partial bijection
monoid, retaining actual y ordering between different cells.
"""
from verify_module import *
import json,collections,functools,itertools,time,os
from pathlib import Path
C=json.load(open(os.environ.get('R5_CATALOG','R5-frontier-catalog-inverse752.json')))
A,B=V[:18],V[18:]
J=lambda w:w[::-1].translate(str.maketrans('RL','LR'))
assert J(V)==B+A
LO=int(os.getenv("FRONTIER_LO","-3"));HI=int(os.getenv("FRONTIER_HI","4"));assert HI%4==0 and LO<=-3 and HI>=4
class DeadHistory(Exception):pass
def canon(R):
 Q=[]
 for y,G in itertools.groupby(sorted(R,key=lambda e:e[0]),key=lambda e:e[0]):
  c=[b for _,b in G]
  if any(a==b for a,b in zip(c,c[1:])):raise DeadHistory
  Q.append((y,c[0]))
  if len(c)%2==0:Q.append((y,1-c[0]))
 return tuple(Q)
def label(H,p):
 # Sort y DESC; at the same y preserve chronological order.
 H=canon(H);allowed=15;delta=0
 for r in (0,1):
  L=[c for y,c in sorted(H,key=lambda e:-e[0])if (y+p)%2==r]
  if any(a==b for a,b in zip(L,L[1:])):return 0,0
  if L:allowed&=sum(1<<x for x in range(4)if ((x>>r)&1)==L[0])
  if len(L)%2:delta|=1<<r
 return allowed,delta
# Pure tuple memoisation of the exact history operations.
_canon_raw=canon
@functools.lru_cache(200000)
def _canon_cached(R):return _canon_raw(R)
def canon(R):return _canon_cached(tuple(R))
_label_raw=label
@functools.lru_cache(200000)
def _label_cached(H,p):return _label_raw(H,p)
def label(H,p):return _label_cached(tuple(H),p)
def vhalf(u,after):
 R=[]
 for v,y,t,c,*_ in walk((0,0,0),V)[0]:
  if (v-u)%4==0:
   k=(v-u)//4
   if (k>=0)==after:R.append((t+32*k,y,c))
 return tuple((y,c)for t,y,c in sorted(R))
initial=tuple(canon(vhalf(u,False))for u in range(LO,HI+1))
future0=tuple(vhalf(u,True)for u in range(LO,HI+1))
P=[];idP={}
def gen(w,mode,to,origin):
 E,q=walk((2*mode,0,0),w)
 du=q[0]-q[1]-2*to;dy=q[1]
 assert q[2]==0 and du<=0 and du%2==0
 assert all(du+LO<=u<=HI for u,*_ in E),(mode,to,len(w),du,min(u for u,*_ in E),max(u for u,*_ in E))
 C=collections.defaultdict(list)
 for u,y,t,c,*_ in E:C[u].append((y,c))
 try:Q={u:canon(H)for u,H in C.items()}
 except DeadHistory:return None
 # Retired columns strictly below old frontier have no earlier visits.
 mid={p:tuple(label(Q.get(u,()),p)for u in range(LO-1,du+HI,-1))for p in (0,1)}
 if any(a==0 for a,b in mid[0]):return None
 post={r:tuple((y-dy,c)for y,c in Q.get(r,()))for r in range(du+LO,min(LO,du+HI+1))}
 z=dict(idx=len(P),word=w,mode=mode,to=to,du=du,dy=dy,C=Q,mid=mid,post=post,origin=origin)
 P.append(z);idP[z['idx']]=z;return z
# Retain all valid words in both cut objects, including words that are
# not individually legal with V tails. For the reversed cut there is no
# forced V tail at intermediate words.
import hashlib,pickle
cache_key=hashlib.sha256(Path(os.environ.get('R5_CATALOG','R5-frontier-catalog-inverse752.json')).read_bytes()+(b'phase-frontier-v1' if (LO,HI)==(-3,4) else f'phase-frontier-v2-{LO}-{HI}'.encode())).hexdigest()[:16]
cache_path=Path('R5-shifted-phase-profiles-'+cache_key+'.pickle')
if cache_path.is_file():
 P,normal,reverse,a,b=pickle.loads(cache_path.read_bytes())
 idP={z['idx']:z for z in P}
 print('PROFILE CACHE',len(P),flush=True)
else:
 normal=[];reverse=[]
 for i,z in enumerate(C):
  l=z['lane']
  if l['heading']!='W':continue
  w=l['word'];x=gen(w,0,0,i);y=gen(J(w),1,1,i)
  if x:normal.append(x)
  if y:reverse.append(y)
  if i%100==0:print('PROFILE',i,len(P),flush=True)
 a=gen(A,0,1,'A');b=gen(B,1,0,'B')
 assert a and b and a['du']==0 and b['du']==-4
 reverse.append(b)
 cache_path.write_bytes(pickle.dumps((P,normal,reverse,a,b),protocol=5))
GEN=(normal,reverse)
if os.getenv('R5_MIN_GENERATORS'):
 K=json.load(open(os.environ['R5_MIN_GENERATORS']))
 allowed={(z['frm'],z['to'],z['word'])for z in K['arrows']}
 full={(z['mode'],z['to'],z['word'])for z in P}
 for rec in K['factors']:
  z=rec['arrow'];key=(z['frm'],z['to'],z['word'])
  if key in full:
   assert all((K['arrows'][i]['frm'],K['arrows'][i]['to'],K['arrows'][i]['word'])in full for i in rec['factorization']),('invalid factor',key)
 GEN=tuple([z for z in L if (z['mode'],z['to'],z['word'])in allowed]for L in GEN)
 print('MIN GENERATOR FILTER',list(map(len,GEN)),flush=True)
print('PHASE GEN',len(normal),len(reverse)-1,'bridges',a['idx'],b['idx'],'frontier',LO,HI,flush=True)
def transfer(p,H,z):
 du,dy,C=z['du'],z['dy'],z['C']
 try:
  lab=tuple(label(H[r-LO]+C.get(r,()),p)for r in range(HI,max(LO-1,du+HI),-1))+z['mid'][p]
  if any(A==0 for A,d in lab):return None
  assert len(lab)==-du
  HH=tuple(z['post'][r]if r<LO else tuple((y-dy,c)for y,c in canon(H[r-LO]+C.get(r,())))for r in range(du+LO,du+HI+1))
  return lab,(p+dy)%2,HH
 except DeadHistory:return None
N=[('B',)]+[('E',p)for p in range(4)];ids={x:i for i,x in enumerate(N)}
def intern(x):
 if x not in ids:ids[x]=len(N);N.append(x)
 return ids[x]
def active(p,H,mode=0):return intern(('A',mode,p,H))
def tail(L,end):return intern(('T',L,end))if L else end
@functools.lru_cache(None)
def blocks(node):
 _,mode,p,H=N[node];out=[]
 for z in GEN[mode]:
  T=transfer(p,H,z)
  if T is None:continue
  lab,pp,HH=T
  assert lab
  out.append((lab,active(pp,HH,z['to']),(z['idx'],)))
 if mode==0:
  T=transfer(p,H,a)
  if T is not None:
   lab,pp,HH=T;assert not lab
   j=active(pp,HH,1)
   for L,k,acts in blocks(j):out.append((L,k,(a['idx'],)+acts))
 return tuple(out)
@functools.lru_cache(None)
def ending(node):
 _,mode,p,H=N[node]
 if mode!=0:return ((0,0),)*(HI-LO+1)
 try:return tuple(label(row+v,p)for row,v in zip(reversed(H),reversed(future0)))
 except DeadHistory:return ((0,0),)*(HI-LO+1)
def phased(r,p):return 2*(r//2)+p
PHASES=[({0},{0,1,2,3}),({2},{0,1,2,3}),({0,3},{0,1,2,3}),({1,2},{0,1,2,3}),({0,3},{0,1,2,3})]
@functools.lru_cache(None)
def moves(kind,node,r,c):
 n=N[node];out={}
 def add(j,cc,acts):out.setdefault((j,cc),acts)
 def consume(lab,final,acts):
  A,d=lab[0]
  if (A>>c)&1:add(tail(lab[1:],final),c^d,acts)
 if n[0]=='E':
  if c==0:add(node,0,())
 elif n[0]=='T':
  _,lab,end=n;consume(lab,end,())
 elif n[0]=='B':
  if c==0:add(0,0,())
  if r%2==0:
   for p in (0,1):
    if phased(r,p) in PHASES[kind][0]:
     for j,cc,act in moves(kind,active(p,initial),r,c):add(j,cc,(('start',p),)+act)
 else:
  _,mode,p,H=n;assert r%2==0
  for lab,j,ks in blocks(node):consume(lab,j,tuple(('word',k)for k in ks))
  if mode==0 and phased(r,p)in PHASES[kind][1]:
   lab=ending(node)
   if all(A for A,d in lab):consume(lab,1+phased(r,p),(('end',phased(r,p)),))
 return tuple((j,cc,a)for (j,cc),a in out.items())
