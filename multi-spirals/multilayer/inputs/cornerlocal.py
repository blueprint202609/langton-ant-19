import json,collections,functools
from compensate import V,turn
from strip import walk,strip
D=((0,1),(1,0),(0,-1),(-1,0))
def rot(x,y,d):
 for _ in range(d%4):x,y=y,-x
 return x,y
@functools.lru_cache(maxsize=10000)
def fixed_index(w):
 C=collections.defaultdict(list)
 for u,v,j,c in walk(w):C[(u+v,u%2)].append((u,v,j,c))
 return C
@functools.lru_cache(maxsize=10000)
def wturn(w):return turn(w)
VP=walk(V);VO=[(*rot(x,y,3),j,c) for x,y,j,c in VP]
@functools.lru_cache(maxsize=1000000)
def profile(w,k,par):
 # canonical corner at (0,0), U=(-2,2), q0=(par,k-par)
 x=par;y=k-par;qx,qy,hd=wturn(w);assert hd==3
 E=[]
 for u,v,j,c in VP:
  if (y-v)%2:continue
  g=(y-v)//2;a=x+2*g-u
  if a%4 or a//4<1:continue
  E.append((g,0,-a//4,j,c))
 for u,v,j,c in fixed_index(w).get((k,par),()):
  g=(u-x)//2;E.append((g,1,0,j,c))
 for u,v,j,c in VO:
  if (qx+u-x)%2:continue
  g=(qx+u-x)//2;a=qy+2*g+v-y
  if a%4 or a//4<0:continue
  E.append((g,2,a//4,j,c))
 return tuple(sorted(E))
def events(row,k,par,i):
 x,y,w=row;kk=k-x-y;pp=(par-x)%2;m=(pp-(par-x))//2
 return [(g+m,i,b,j,c,v) for g,b,j,c,v in profile(w,kk,pp)]
def bounds(rows):
 lo=10**9;hi=-lo
 for x,y,w in rows:
  Q=[];q,z,_=wturn(w);xs=x+y
  vals=[xs+k for k,p in fixed_index(w)]+[xs+4+a+b for a,b,_,c in VP]+[xs+q+z+a+b for a,b,_,c in VO]
  lo=min(lo,min(vals));hi=max(hi,max(vals))
 return lo-8,hi+8
def check(rows,detail=False):
 lo,hi=bounds(rows)
 for k in range(lo,hi+1):
  for par in range(2):
   E=sorted(e for i,r in enumerate(rows) for e in events(r,k,par,i))
   if E and (E[0][-1] or any(a[-1]==b[-1] for a,b in zip(E,E[1:]))):
    return (False,k,par,E) if detail else False
 return (True,) if detail else True
def modules(seq):
 x=y=h=0;M=collections.defaultdict(list)
 for w,a,b in seq:
  u,v,dd=turn(w)
  if not b and dd==3 and a==1:
   X,Y=rot(x,y,-h);M[h].append((X,Y,w))
  u,v=rot(u,v,h);x+=a*u;y+=a*v;h=(h+dd)%4
 return [[(x-r[0][0],y-r[0][1],w) for x,y,w in r] for r in M.values()]
if __name__=='__main__':
 R=json.load(open('double-beam.json'))[0]
 for j,rows in enumerate(modules(R['sequence'])):
  print('double',j,[(x,y,len(w),turn(w)) for x,y,w in rows],check(rows,True)[:3],flush=True)
  if not check(rows):print(check(rows,True)[3][:12])
  print('in strip',strip([((x-y)%4,y) for x,y,w in rows]))
  print('out strip',strip([(((-y1)-x1)%4,x1) for x,y,w in rows for dx,dy,h in [turn(w)] for x1,y1 in [(x+dx,y+dy)]]))
