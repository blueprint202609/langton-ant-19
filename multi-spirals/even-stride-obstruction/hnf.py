# Reuse graph construction without huge Smith transformation.
import sympy as S
from sympy.matrices.normalforms import hermite_normal_form,smith_normal_form
from collections import deque
D=[(0,1),(1,0),(0,-1),(-1,0)]
def matrix(s):
 V=[(a,h,d)for a in range(2)for h in range(s)for d in range(4)if(h+d)%2==0]
 E=[]
 for u in V:
  a,h,d=u
  for sg in(1,-1):
   e=(d+sg)%4;dx,dy=D[e];v=( (a+dy)%2,(h+dx-dy)%s,e)
   z=[0]*(2*s+2);z[a*s+h]=sg;z[-2]=dx;z[-1]=dy;E.append((u,v,S.Matrix(z)))
 P={V[0]:S.zeros(2*s+2,1)};q=deque([V[0]])
 while q:
  u=q.popleft()
  for uu,v,z in E:
   if u==uu and v not in P:P[v]=P[u]+z;q.append(v)
 return S.Matrix.hstack(*(P[u]+z-P[v]for u,v,z in E))
if __name__=='__main__':
 for s in range(2,42,2):
  M=matrix(s);H=hermite_normal_form(M);N=smith_normal_form(H,domain=S.ZZ)
  print(s,'index',abs(H.det()),'invariants',[abs(int(N[i,i]))for i in range(N.rows)if abs(int(N[i,i]))>1])
  if s in(2,4,6,8):
   print('hnf',H.tolist())
