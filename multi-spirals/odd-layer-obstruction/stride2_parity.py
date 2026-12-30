"""Check the mod-four charge law on every geometry-only path <=20 turns
ending (-2,0,N), not requiring valid cell reads. Proof in README.parity.ja.md."""
from collections import Counter
D=((0,1),(1,0),(0,-1),(-1,0));counts=Counter()
def rec(x,y,d,n,q):
 if (x,y,d)==(-2,0,0):
  assert (q[0]-q[2])%4==2 and (q[1]-q[3])%4==2,(n,q)
  counts[n]+=1
 if n==20 or abs(x+2)+abs(y)>20-n:return
 i=2*(y%2)+(x-y)%2
 for c in (0,1):
  e=(d+1-2*c)%4;u,v=D[e];q[i]+=1-2*c
  rec(x+u,y+v,e,n+1,q);q[i]-=1-2*c
rec(0,0,0,0,[0]*4)
print('geometry-only paths',sum(counts.values()),sorted(counts.items()))
# Algebraic parity identities for arbitrary shifts and odd r.
for a in range(-20,21):
 for b in range(-20,21):
  if (a-b)%4==2:
   assert (b-a)%4==2
for r in range(1,100,2):
 assert 2*r%4 not in (0,1,3)
print('shift and odd-count checks PASS')
