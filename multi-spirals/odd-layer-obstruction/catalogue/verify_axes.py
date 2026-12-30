"""Independent geometry validation uses spatial enumeration, not solver's time-slot enumeration."""
import random,sys,collections
from corners_mixed import walk,WALLS
from pathlib import Path
N=17
def classify(g):
 _,X,Y,x,y,u,v,ia,ib,oa,ob=g
 E=collections.defaultdict(list)
 rows=[(0,0,x,y,ia,oa),(X,Y,u,v,ib,ob)]
 possible=collections.defaultdict(list)
 for i,(X,Y,ex,ey,inc,out) in enumerate(rows):
  for k in range(-80,81):
   for p in range(2):
    for j,(x,y,c) in enumerate(walk(WALLS[inc])[0]):
     z=k-p-Y-y
     if z%2:continue
     n=z//2;t=p-X+2*n-x
     if t%4==0 and t>=4:E[k,p].append((n,i,0,-t//4,j,c))
    for j,(x,y,c) in enumerate(walk(WALLS[out])[0]):
     x,y=-y,x;z=X+ex+x-p
     if z%2:continue
     n=z//2;t=Y+ey+2*n+y-(k-p)
     if t%4==0 and t>=0:E[k,p].append((n,i,2,t//4,j,c))
  for x in range(-N,N+1):
   for y in range(-N,N+1):
    if abs(x)+abs(x-ex)>(N+1)//2 or abs(y)+abs(y-ey)>(N-1)//2:continue
    a,b=x+X,y+Y;p=a%2
    possible[a+b,p].append(((a//2,i,1,0,0,0),(x,y)))
 G=[]
 for ray,ev in E.items():
  for a,b in zip([(-100000,0,0,0,0,1)]+sorted(ev),sorted(ev)):
   if a[-1]!=b[-1]:continue
   g=[[],[]]
   for p,xy in possible[ray]:
    if a<p<b:g[p[1]].append(xy)
   if not any(g):return False
   G.append(g)
 if len(G)>2*N:return False
 for i,(_,_,ex,ey,_,_) in enumerate(rows):
  if abs(ex)>(N+1)//2 or abs(ey)>(N-1)//2:return False
  if sum(bool(g[i]) and not g[1-i] for g in G)>N:return False
 # Pure Boolean implication propagation, separate from SCC implementation.
 A=[set() for _ in range(2*len(G))]
 for j,g in enumerate(G):
  for k in (0,1):
   if not g[k]:A[2*j+k].add(2*j+1-k)
 for j,g in enumerate(G):
  for k in range(j):
   for l,(_,_,ex,ey,_,_) in enumerate(rows):
    if not g[l] or not G[k][l]:continue
    def possible_order(p,q):
     return abs(p[0])+abs(p[0]-q[0])+abs(q[0]-ex)<=(N+1)//2 and abs(p[1])+abs(p[1]-q[1])+abs(q[1]-ey)<=(N-1)//2
    if not any(possible_order(p,q) or possible_order(q,p) for p in g[l] for q in G[k][l]):
     A[2*j+l].add(2*k+1-l);A[2*k+l].add(2*j+1-l)
 def reach(x):
  s={x};q=[x]
  while q:
   for y in A[q.pop()]-s:s.add(y);q.append(y)
  return s
 return not any(2*i+1 in reach(2*i) and 2*i in reach(2*i+1) for i in range(len(G)))
if __name__=='__main__':
 allg=[tuple(map(int,l.split())) for l in open('geometry.txt')]
 good={tuple(map(int,l.split()))for l in open('axis16-17.txt')}
 choices=random.Random(29).sample(allg,500)
 for i,g in enumerate(choices):
  a=classify(g);b=g in good;assert a==b,(i,g,a,b)
 print('Independent 500 cases all agree',sum(g in good for g in choices),'pass')
