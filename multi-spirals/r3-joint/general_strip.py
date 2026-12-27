#!/usr/bin/env python3
"""Exhaust height-gap representatives for arbitrary group shift s and r layers."""
from itertools import product,permutations
from collections import Counter
V='RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR';D=((0,1),(1,0),(0,-1),(-1,0))
x=y=d=0;P=[]
for j,c in enumerate(V):
 P.append((x,y,j,c=='L'));d=(d+1-2*(c=='L'))%4;u,v=D[d];x+=u;y+=v
assert (x,y,d)==(-4,0,0)
def strip(rows,s):
 E={}
 for i,(a,Y) in enumerate(rows):
  for x,y,j,c in P:E.setdefault(((Y+y)%s,(a+x-y)%4),[]).append((-Y-y,i,x,j,c))
 for vals in E.values():
  vals.sort()
  if any(v[-1]!=(j%2==1) for j,v in enumerate(vals)):return False
 return True
def search(s,r):
 total=0;good=Counter();example=None
 # For each gap >4, preserve the residue modulo s and the fact it exceeds 4.
 # Its effect on order of all lift times and on residue membership is unchanged.
 for gaps in product(range(s+5),repeat=r-1):
  ys=[0]
  for gap in gaps:ys.append(ys[-1]+gap)
  for Y in set(permutations(ys)):
   for A in product(range(4),repeat=r-1):
    rows=list(zip((0,)+A,Y));total+=1
    if strip(rows,s):
     good[gaps]+=1
     if example is None:example=rows
 return total,sum(good.values()),dict(good),example
if __name__=='__main__':
 for s in (2,4,6,8):
  t,n,g,e=search(s,3)
  print('s',s,'r',3,'classes',t,'accept',n,'gap-types',len(g),'min-diameter',min(map(sum,g),default=None),'example',e)
  if s==6:
   print('strip6 accepted gaps',sorted(g.items()))
