import sys;sys.set_int_max_str_digits(0)
from multi_interface import *
D0=((0,1),(1,0),(0,-1),(-1,0))
R=json.load(open('double-beam.json'))[0]
for j,rows in enumerate(modules(R['sequence'])[1:2]):
 P=[];Q=[];boxes=[];Z=[]
 for x,y,w in rows:
  a,b,_=turn(w);P.append((x,y));Q.append((x+a,y+b))
  pts=[(x+u,y+v) for u,v,i,c in walk(w)]+[P[-1],Q[-1]]
  boxes.append((min(q[0] for q in pts)-1,max(q[0] for q in pts)+1,min(q[1] for q in pts)-1,max(q[1] for q in pts)+1))
  F=set()
  for u,v,i,c in walk(w):F.symmetric_difference_update({(x+u,y+v)})
  Z.append(F)
 r=make_system(P,Q,boxes);assert r
 mask=0;n=0
 for i,b in enumerate(boxes):
  lx,hx,ly,hy=b;D={}
  for x in range(lx,hx+1):
   for y in range(ly,hy+1):
    k,p,z=ray((x,y));D.setdefault((k,p),[]).append(z)
  for (k,p),zz in D.items():
   zz.sort();v=0;vals={}
   for z in zz[::-1]:v^=int(cell(k,p,z) in Z[i]);vals[z]=v
   for z in zz:
    if vals[z]:mask|=1<<n
    n+=1
 assert n==r['nvars']
 assert all((int(v)&mask).bit_count()%2==c for v,c in r['basis'])
 for i,(x,y,w) in enumerate(rows):
  B={(u,v) for u,v,c,a,b in r['cells'][i] if c^((int(a)&mask).bit_count()%2)}
  E={(u,v) for u,v,c,a,b in r['cells'][i] if c^((int(b)&mask).bit_count()%2)}
  p=(x,y);d=0
  for c in w:
   assert (p in B)==(c=='L');B.symmetric_difference_update({p});d=(d+1-2*(c=='L'))%4;dx,dy=D0[d];p=p[0]+dx,p[1]+dy
  assert B==E and p==Q[i] and d==3
 print('CONTROL',j,r['nvars'],r['rank'],'PASS')
