import json,collections,itertools,sys,glob,time
from cornerlocal import *
from module_search import kin,kout,twist,norm
INF=10**9
def solve_rows(rows,allsol=False):
 r=len(rows)
 lo,hi=bounds(rows);clauses=set()
 for k in range(lo,hi+1):
  for par in range(2):
   E=[events(row,k,par,i) for i,row in enumerate(rows)]
   for i,Es in enumerate(E):
    Es.sort()
    for j,e in enumerate(Es):
     g=e[0];t=int(e[-1])^(j%2);L=set()
     for f,Fs in enumerate(E):
      if f==i:continue
      for a in Fs:
       z=a[0]-g+(0 if f<i else 1)
       if f<i:lit=(f,i,1-z);t^=1
       else:lit=(i,f,z)
       if lit in L:L.remove(lit)
       else:L.add(lit)
     if not L:
      if t:return [],len(clauses),'constant'
     else:clauses.add((t,tuple(sorted(L))))
 pairs=list(itertools.combinations(range(r),2));ix={p:i for i,p in enumerate(pairs)}
 cut=[collections.defaultdict(int) for p in pairs];target=0
 for i,(t,L) in enumerate(sorted(clauses)):
  v=1<<i
  if t:target^=v
  for a,b,z in L:cut[ix[a,b]][z]^=v
 profiles=[]
 for C in cut:
  D=collections.defaultdict(list);v=0;last=-INF
  for z in sorted(C):
   if z>last:D[v].append((last,z-1))
   v^=C[z];last=z
  D[v].append((last,INF));profiles.append(D)
 out=[]
 def pick(lo,hi):return min(max(0,lo),hi)
 def emit(shift):
  B=norm([(x-2*shift[i],y+2*shift[i],w) for i,(x,y,w) in enumerate(rows)])
  assert check(B),(shift,check(B,True)[:3])
  out.append(dict(rows=B,shifts=shift,key=kin(B)))
 if r==2:
  for lo,hi in profiles[0].get(target,[]):emit([0,pick(lo,hi)])
 else:
  assert r==3
  P,Q,R=profiles
  for a,AI in P.items():
   for b,BI in Q.items():
    CI=R.get(a^b^target,[])
    if not CI:continue
    for al,ah in AI:
     for bl,bh in BI:
      for cl,ch in CI:
       lo=max(cl,bl-ah);hi=min(ch,bh-al)
       if lo>hi:continue
       c=pick(lo,hi);d1=pick(max(al,bl-c),min(ah,bh-c));d2=d1+c
       emit([0,d1,d2])
       if not allsol:return out,len(clauses),'sat'
 return out,len(clauses),'sat' if out else 'unsat'
