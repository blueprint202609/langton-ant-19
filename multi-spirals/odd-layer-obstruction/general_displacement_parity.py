"""Check the mod-four charge law on every geometry-only path <=20 turns
ending (-2,0,N), not requiring valid cell reads. Proof in README.parity.ja.md."""
from collections import Counter
D=((0,1),(1,0),(0,-1),(-1,0));counts=Counter()
def rec(x,y,d,n,q):
 if d==0 and x%2==0 and y%2==0:
  assert (q[0]-q[2]-x-y)%4==0 and (q[1]-q[3]-x-y)%4==0,(n,x,y,q)
  counts[n]+=1
 if n==16:return
 i=2*(y%2)+(x-y)%2
 for c in (0,1):
  e=(d+1-2*c)%4;u,v=D[e];q[i]+=1-2*c
  rec(x+u,y+v,e,n+1,q);q[i]-=1-2*c
rec(0,0,0,0,[0]*4)
print("general even displacement geometry paths",sum(counts.values()),sorted(counts.items()))
