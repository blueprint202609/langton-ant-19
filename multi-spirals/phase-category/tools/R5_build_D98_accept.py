"""Full no-window regular languages of the two-object frontier.
Input-projected fifth and white-input first output. Both arbitrary
concatenation and arbitrary white spacing; no fixed spatial window.
"""
from R5_shifted_phase_frontier_wide import *
import sys
from R5_fifth_global_accept_check import accepts,read
def build(pin,pout,projection,fn):
 @functools.lru_cache(None)
 def macro(s):
  j,r=s;n=N[j];out=[]
  if n[0]=='B':
   out.append(((0,(r-1)%4),(1,)))
   if r%2==0:
    for p in (0,1):
     if phased(r,p)in pin:out.extend(macro((active(p,initial),r)))
  elif n[0]=='E':out.append(((j,(r-1)%4),(1,)))
  else:
   _,mode,p,H=n
   for labs,k,acts in blocks(j):
    if projection=='whiteout':
     if not all(A&1 for A,b in labs):continue
     L=tuple(1<<b for A,b in labs)
    else:L=tuple(A for A,b in labs)
    out.append(((k,(r-len(L))%4),L))
   if mode==0 and phased(r,p)in pout:
    labs=ending(j)
    if projection=='whiteout':
     L=tuple(1<<b for A,b in labs)if all(A&1 for A,b in labs)else ()
    else:L=tuple(A for A,b in labs)if all(A for A,b in labs)else ()
    if L:out.append(((1+phased(r,p),(r-len(L))%4),L))
  return tuple(set(out))
 roots=[(0,r)for r in range(4)];Q=collections.deque(roots);seen=set(roots);E={};rev=collections.defaultdict(set);t0=time.time()
 while Q:
  s=Q.popleft();L=macro(s);E[s]=L
  for t,label0 in L:
   rev[t].add(s)
   if t not in seen:seen.add(t);Q.append(t)
  if len(E)%100==0:print('PHASE MACRO',projection,len(E),len(seen),'queue',len(Q),'seconds',round(time.time()-t0),flush=True)
  if len(seen)>100000:raise RuntimeError('macro cap; no closure')
 good={s for s in seen if N[s[0]][0]=='E'and N[s[0]][1]in pout};Q=collections.deque(good)
 while Q:
  s=Q.popleft()
  for t in rev[s]:
   if t not in good:good.add(t);Q.append(t)
 assert all(r in good for r in roots)
 print('COMPLETE',projection,'macro',len(seen),'good',len(good),'arcs',sum(len(E[s])for s in seen),flush=True)
 G=[];R=[];mapping={}
 def intern0(x,r):
  if x in mapping:return mapping[x]
  i=len(G);mapping[x]=i;G.append([set()for _ in range(4)]);R.append(r);return i
 ids0={s:intern0(('M',s),s[1])for s in sorted(good)}
 def tail0(L,t):
  if not L:return t
  x=('T',L,t);r=(R[t]+len(L))%4
  if x in mapping:return mapping[x]
  i=intern0(x,r);j=tail0(L[1:],t)
  for c in range(4):
   if L[0]>>c&1:G[i][c].add(j)
  return i
 for s,i in ids0.items():
  for t,L in E[s]:
   if t not in ids0:continue
   j=tail0(L[1:],ids0[t])
   for c in range(4):
    if L[0]>>c&1:G[i][c].add(j)
 sky={ids0[s]for s in roots};Q=collections.deque(sky)
 while Q:
  i=Q.popleft()
  for j in G[i][0]:
   if j not in sky:sky.add(j);Q.append(j)
 sky=[set(i for i in sky if R[i]==r)for r in range(4)];rev0=collections.defaultdict(list)
 for i,L in enumerate(G):
  for j in L[0]:rev0[j].append(i)
  assert all(R[j]==(R[i]-1)%4 for S in L for j in S)
 finish_by_phase={}
 for ph in pout:
  F={i for s,i in ids0.items()if N[s[0]][0]=='E' and N[s[0]][1]==ph};Q=collections.deque(F)
  while Q:
   i=Q.popleft()
   for j in rev0[i]:
    if j not in F:F.add(j);Q.append(j)
  finish_by_phase[ph]=F
 finish=set().union(*finish_by_phase.values())
 Path(fn+'.finish.json').write_text(json.dumps({p:sorted(F)for p,F in finish_by_phase.items()}))
 with open(fn,'w')as f:
  f.write(f'GLOBAL {len(G)}\n')
  for S in sky:f.write(' '.join(map(str,[len(S)]+sorted(S)))+'\n')
  f.write(' '.join(map(str,[len(finish)]+sorted(finish)))+'\n')
  for i,L in enumerate(G):
   f.write(str(R[i])+'\n')
   for S in L:f.write(' '.join(map(str,[len(S)]+sorted(S)))+'\n')
 res=dict(macros=len(seen),coaccessible=len(good),raw=len(G),sky=list(map(len,sky)),white_finish=len(finish),arcs=sum(len(S)for L in G for S in L),complete=True,phase=[sorted(pin),sorted(pout)])
 Path(fn+'.json').write_text(json.dumps(res,indent=2));print('GLOBAL',projection,res,flush=True)
 return sky,finish,G

build({0,1,2,3},{0,1,2,3},'input','R5-D98-allphase-accept.txt')
