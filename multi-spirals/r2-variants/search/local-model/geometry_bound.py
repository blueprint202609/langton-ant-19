import sys,json,collections
from pathlib import Path
D=((0,1),(1,0),(0,-1),(-1,0))
# Reuse identical elementary radius-bound lemma from previous independent verification.
def rotate(x,y,h):
 for _ in range(h%4):x,y=y,-x
 return x,y
def replay(b,p,h,n):
 for t in range(n):
  l=p in b;b.symmetric_difference_update({p});h=(h+1-2*l)%4;dx,dy=D[h];p=p[0]+dx,p[1]+dy
 return b,p,h
def geometry(h,seq):
 x=y=0;d=h;ux=uy=0;cells=[];L=G=0
 for w,a,b in seq:
  if not b:w=w*a;a=1
  X,Y=x,y;hd=d;seen={}
  for c in w:
   p=x,y;l=c=='L'
   if p in seen:
    assert l!=seen[p]
   seen[p]=l
   d=(d+1-2*l)%4;dx,dy=D[d];x+=dx;y+=dy
  dx=x-X;dy=y-Y
  if b:assert d==hd and (dx or dy)
  for i,j in seen:cells.append((i,j,ux,uy,dx if b else 0,dy if b else 0,a,b))
  x+=(a-1)*dx;y+=(a-1)*dy;ux+=b*dx;uy+=b*dy;L+=len(w)*a;G+=len(w)*b
 assert ux==uy==0 and d==h and G>0
 tx,ty=x,y
 cells=[(x,y,u+tx,v+ty,dx,dy,a,b) for x,y,u,v,dx,dy,a,b in cells]
 return cells,L,G,(tx,ty)
def bound(h,B,seq):
 cells,L,G,shift=geometry(h,seq);s=max(map(abs,shift));assert s in (2,4)
 ends=[]
 for x,y,tx,ty,ux,uy,a,b in cells:
  assert all(v in {-s,0,s} for v in (tx,ty,tx+b*ux,ty+b*uy))
  if b:assert (abs(ux)==4 and uy==0 and abs(ty)==s) or (abs(uy)==4 and ux==0 and abs(tx)==s)
  else:assert max(abs(tx),abs(ty))==s
  ends.extend([(x,y),(x+(a-1)*ux,y+(a-1)*uy)])
 cx,cy=[(min(v)+max(v))//2 for v in zip(*ends)]
 r=lambda pts:max((max(abs(x-cx),abs(y-cy)) for x,y in pts),default=0)
 d,k=r(ends),r(B);p=4//s;lag=2*d//s;B0=2*d+s*lag
 M=max(lag+p,(d+k)//s+1+p,2*(B0+16)//s+1)
 return dict(L=L,G=G,shift=shift,M=M,center=[cx,cy],R=max(k,d+s*M),turns=M*L+M*(M-1)//2*G)

