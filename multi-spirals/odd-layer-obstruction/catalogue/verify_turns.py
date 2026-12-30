"""Independent geometry validation uses spatial enumeration, not solver's time-slot enumeration."""
import random,sys,collections
from corners_mixed import walk,WALLS
from pathlib import Path
N=17
from collections import deque
# BFS from (0,0,N) in pose graph, then rotate distances as required.
D=((0,1),(1,0),(0,-1),(-1,0))
dd={(0,0,0):0};todo=deque([(0,0,0)])
while todo:
 x,y,d=todo.popleft();k=dd[x,y,d]
 if k==N:continue
 for c in (0,1):
  e=(d+1-2*c)%4;u,v=D[e];p=(x+u,y+v,e)
  if p not in dd:dd[p]=k+1;todo.append(p)
def dist(p,q):
 X,Y=q[0]-p[0],q[1]-p[1]
 for _ in range(p[2]):X,Y=-Y,X
 return dd.get((X,Y,(q[2]-p[2])%4),10000)
def way(x,y,c,ex,ey):
 for d in range(4):
  e=(d+1-2*c)%4;u,v=D[e];a=(x,y,d);b=(x+u,y+v,e)
  p=dist((0,0,0),a);q=dist(b,(ex,ey,3))
  if p+1+q<=N:yield a,b,p,q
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
    if a<p<b:
     i=p[1];ex,ey=rows[i][2:4]
     g[i].extend(way(*xy,1-a[-1],ex,ey))
   if not any(g):return False
   G.append(g)
 if len(G)>2*N:return False
 for i,(_,_,ex,ey,_,_) in enumerate(rows):
  if dist((0,0,0),(ex,ey,3))>N:return False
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
     return p[2]+1+dist(p[1],q[0])+1+q[3]<=N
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
 good={tuple(map(int,l.split()))for l in open('turn16-17.txt')}
 choices=random.Random(29).sample(allg,500)
 for i,g in enumerate(choices):
  a=classify(g);b=g in good;assert a==b,(i,g,a,b)
 print('Independent 500 cases all agree',sum(g in good for g in choices),'pass')
