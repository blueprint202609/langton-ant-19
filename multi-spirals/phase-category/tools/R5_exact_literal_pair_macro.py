"""Reconstruct a real W/W word between fixed finite ray masks,
allowing a relative translation of output by 4k. Both white exterior
regions are unbounded, represented by literal automata with white loops.
Uses exact typed macro transitions. Resource limits return UNKNOWN."""
from R5_shifted_phase_frontier_wide import *
from pathlib import Path
import sys
IN=set(map(int,os.getenv('PIN','0123')));OUT=set(map(int,os.getenv('POUT','0123')))
CAP=int(os.getenv('CAP','300000'))
A,B=[set(map(tuple,z))for z in json.load(open(sys.argv[1]))]
def literal(M):
 assert M
 hi=max(u for u,r in M);lo=min(u for u,r in M)
 L=[int((u,0)in M)+2*int((u,1)in M)for u in range(hi,lo-1,-1)]
 assert L[0]and L[-1]
 return hi,L
HA,LA=literal(A);HB,LB=literal(B)
def step(L,H,i,r,c):
 n=len(L)
 if i==-1:
  if c==0:return -1
  return 1 if r==H%4 and c==L[0]else None
 if i==n:return n if c==0 else None
 return i+1 if L[i]==c else None
@functools.lru_cache(None)
def mac(s):
 j,r=s;n=N[j];out={}
 def add(t,L,act):
  if L and all(A for A,d in L):out.setdefault((t,L),act)
 if n[0]=='B':
  add((0,(r-1)%4),((1,0),),())
  if r%2==0:
   for p in range(2):
    if phased(r,p) in IN:
     for t,L,acts in mac((active(p,initial),r)):add(t,L,(('start',p),)+acts)
 elif n[0]=='E':add((j,(r-1)%4),((1,0),),())
 else:
  _,mode,p,H=n
  for labs,k,act in blocks(j):add((k,(r-len(labs))%4),labs,tuple(('word',v)for v in act))
  if mode==0 and phased(r,p)in OUT:
   L=ending(j);add((1+phased(r,p),(r-len(L))%4),L,(('end',phased(r,p)),))
 return tuple((t,L,acts)for(t,L),acts in out.items())
@functools.lru_cache(200000)
def consume(r,a,b,L):
 D={(a,b):()}
 for h,(allow,d) in enumerate(L):
  E={}
  for (i,j),cs in D.items():
   for c in range(4):
    if not(allow>>c&1):continue
    k=step(LA,HA,i,(r-h)%4,c);l=step(LB,HB,j,(r-h)%4,c^d)
    if k is not None and l is not None:E.setdefault((k,l),cs+((c,c^d),))
  D=E
  if not D:break
 return tuple(D.items())
roots=[((0,r),-1,-1)for r in range(4)];Q=collections.deque(roots);prev={s:None for s in roots};found=None;scans=0
while Q:
 s=Q.popleft();(j,r),a,b=s;scans+=1
 if 1<=j<=4 and a==len(LA)and b==len(LB):found=s;break
 for t,L,acts in mac((j,r)):
  for (i,k),cs in consume(r,a,b,L):
   q=(t,i,k)
   if q not in prev:prev[q]=(s,acts,cs);Q.append(q)
 if scans%100==0:print('PAIR',scans,len(prev),len(Q),flush=True)
 if len(prev)>CAP:break
print('RESULT', 'accepted' if found else 'empty' if not Q else 'unknown',len(prev),flush=True)
if not found:sys.exit(1)
path=[];s=found
while prev[s]is not None:s,acts,cs=prev[s];path.append((acts,cs))
u=s[0][1];rec=dict(words=[],start=None,y=None);M=set();O=set()
for acts,cs in path[::-1]:
 for a in acts:
  if a[0]=='start':rec['start']=u-HI;rec['y']=a[1]
  if a[0]=='word':rec['words'].append(a[1])
 for c,d in cs:
  for r in range(2):
   if c>>r&1:M.add((u,r))
   if d>>r&1:O.add((u,r))
  u-=1
D=HA-max(u for u,r in M);assert D%4==0
w=''.join(idP[i]['word']for i in rec['words']);p=rec['y'];x=rec['start']+p+D
q=walk((x,p,0),w)[1]
l=dict(x=x,y=p,heading='W',steps=len(w),word=w,exit=[*q[:2],'W'])
assert {(u+D,r)for u,r in M}==A
O={(u+D,r)for u,r in O};shiftout=max(u for u,r in O)-HB;assert shiftout%4==0 and O=={(u+shiftout,r)for u,r in B}
bad,OO,_,_,wide=eval_history(templates(l,0),A);assert not bad and not wide and OO==O
Path(os.getenv('OUT','R5-literal-pair-result.json')).write_text(json.dumps(dict(lane=l,output=sorted(O),output_translation=shiftout,words=rec['words'],states=len(prev)),indent=1))
print('REPLAY',len(w),len(O),'shift',shiftout,flush=True)
