"""Exact integer HNF cycle-lattice duals + finite pose potentials.
No finite turn-word cutoff. The Lean checker verifies each potential certificate;
the HNF completeness calculation is an independent integer computation."""
from hnf import matrix
from sympy.matrices.normalforms import hermite_normal_form
import sympy as S
from collections import deque,Counter
from math import lcm,gcd
import json,sys
D=[(0,1),(1,0),(0,-1),(-1,0)]
def certs(s):
 M=matrix(s);H=hermite_normal_form(M);A=H.inv();out=[]
 for row in A.tolist():
  m=lcm(*(int(x.q)for x in row));w=[int(x*m)%m for x in row]
  if m==1:continue
  assert all(sum(w[i]*int(M[i,j])for i in range(M.rows))%m==0 for j in range(M.cols))
  P={(0,0,0):0};Q=deque(P)
  while Q:
   a,h,d=Q.popleft()
   for z in (1,-1):
    e=(d+z)%4;dx,dy=D[e];p=((a+dy)%2,(h+dx-dy)%s,e)
    v=(P[(a,h,d)]+w[a*s+h]*z+w[-2]*dx+w[-1]*dy)%m
    if p in P:assert P[p]==v
    else:P[p]=v;Q.append(p)
  assert len(P)==4*s
  out.append(dict(modulus=m,weights=w,potential=[P.get((a,h,d),0)for a in range(2)for h in range(s)for d in range(4)]))
 return out
def census(s,cs):
 mods=[x['modulus']for x in cs];w=[x['weights']for x in cs]
 dp={(tuple(0 for _ in mods),0):1}
 for j in range(2*s):
  nq=dict(dp)
  for (r,k),v in dp.items():
   p=(tuple((a+q[j])%m for a,q,m in zip(r,w,mods)),k+1)
   nq[p]=nq.get(p,0)+v
  dp=nq
 ans=[]
 for r in (1,2):
  target=tuple(q[-2]*s*r % m for q,m in zip(w,mods))
  ans.append({k:v for (a,k),v in sorted(dp.items()) if a==target})
 return ans
if __name__=='__main__':
 hi=int(sys.argv[1])if len(sys.argv)>1 else 16
 data={}
 for s in range(2,hi+1,2):
  cs=certs(s);ans=census(s,cs);data[s]=dict(certs=cs,census=ans)
  print('stride',s,'mods',[x['modulus']for x in cs],'odd',ans[0],'even',ans[1],flush=True)
 with open('certificate-data.json','w')as f:json.dump(data,f,indent=2)
