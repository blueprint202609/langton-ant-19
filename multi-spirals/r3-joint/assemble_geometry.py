#!/usr/bin/env python3
import json,collections
def rot(x,y,h):
 for _ in range(h%4):x,y=y,-x
 return x,y
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def mul(a,n):return a[0]*n,a[1]*n
def divvec(a,v):
 if v[0]:
  assert a[1]==0 and a[0]%v[0]==0
  return a[0]//v[0]
 assert a[0]==0 and a[1]%v[1]==0
 return a[1]//v[1]
def assemble(R):
 R=sorted(R,key=lambda r:r['side']);assert len(R)==4
 P=[[rot(*p,-s) for p in r['P']] for s,r in enumerate(R)]
 Q=[[rot(*q,-s) for q in r['Q']] for s,r in enumerate(R)]
 V=[rot(-4,0,-s-1) for s in range(4)];U=(-2,2)
 q=[[sub(u,A[0]) for u in A] for A in Q]
 d=[[0]*4 for _ in range(3)]
 for i in range(1,3):
  for s in range(4):
   target=P[s+1][i] if s<3 else sub(P[0][i+1] if i<2 else U,P[0][1])
   d[i][s]=divvec(sub(target,q[s][i]),V[s])
 # first lap absolute displacement
 a=[max(0,-d[1][s],-d[2][s]) for s in range(4)]
 T=P[0][1]
 for s in range(4):T=sub(T,add(Q[s][0],mul(V[s],a[s])))
 for k in range(2):
  assert T[k]%4==0
  if T[k]:
   j=next(j for j in range(4) if V[j][k]*T[k]>0);a[j]+=abs(T[k])//4
 C=[[a[s]+d[i][s] for s in range(4)] for i in range(3)]
 assert min(sum(C,[]))>=0
 # Independently reconstruct every start/end for all 3 laps.
 B0=[];p=(0,0)
 for s in range(4):
  B0.append(p);p=add(p,add(Q[s][0],mul(V[s],C[0][s])))
 assert p==P[0][1]
 p=(0,0)
 for i in range(3):
  for s in range(4):
   assert p==add(B0[s],P[s][i])
   end=add(B0[s],Q[s][i]);p=add(end,mul(V[s],C[i][s]))
 assert p==U
 return dict(cycle=R[0]['cycle'],counts=C,base_points=B0,relative_starts=P,relative_ends=Q)
if __name__=='__main__':
 G=collections.defaultdict(list)
 for r in json.load(open('geometries.json')):G[r['cycle']].append(r)
 A=[assemble(R) for R in G.values()]
 json.dump(A,open('assembled-cycles.json','w'))
 print('PASS',len(A),'cycles with nonnegative integral wall counts and exact group displacement (-2,+2)')
