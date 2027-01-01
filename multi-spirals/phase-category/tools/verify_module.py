"""Independent symbolic all-integer ray replay in user NE frame.
Input W/N names are tangential directions, ant headings N/E.
No finite tail cutoff assumption."""
import json,itertools,collections
from pathlib import Path
X=json.load(open('outer-swap-with-three-followers.json'));V=X['V']
D=((0,1),(1,0),(0,-1),(-1,0));H={'W':0,'N':1,'E':2,'S':3}
def walk(p,w):
 x,y,h=p;A=[]
 for t,c in enumerate(w):
  A.append((x-y,y,t,int(c=='L'),x,y,h))
  h=(h+(3 if c=='L'else 1))%4;dx,dy=D[h];x+=dx;y+=dy
 return A,(x,y,h)
def data(z,shift=0):
 p=(z['x']+shift,z['y']+shift,H[z['heading']]);A,q=walk(p,z['word'])
 assert len(A)==z['steps'] and q==(z['exit'][0]+shift,z['exit'][1]+shift,H[z['exit'][2]]),(z,p,q)
 assert (p[0]+p[1]+p[2])%2==0 and(q[0]+q[1]+q[2])%2==0
 return p,A,q
INF=10**15
# Template record: (u residue, y parity, m_min,m_max, y0,y_slope,t0,t_slope,c,lane)
def templates(z,j,shift=0):
 p,A,q=data(z,shift);T=[]
 for side,P in ((-1,p),(1,q)):
  E,e=walk(P,V);dx=e[0]-P[0];dy=e[1]-P[1]
  assert dx-dy==-4 and e[2]==P[2] and dy in (0,4)
  for u,y,t,c,*_ in E:
   r=u%4;v=(u-r)//4; # n=v-m
   low,high=(v+1,INF)if side==-1 else(-INF,v)
   yc=y+dy*v;tc=t+32*v+(len(A)if side==1 else 0)
   T.append((r,y%2,low,high,yc,-dy,tc,-32,c,j))
 for u,y,t,c,*_ in A:
  r=u%4;m=(u-r)//4
  T.append((r,y%2,m,m,y,0,t,0,c,j))
 return T
def bounds(T):
 G=collections.defaultdict(list)
 for z in T:G[z[0],z[1]].append(z)
 return G
def points(A):
 C=set()
 for z in A:
  if z[2]>-INF:C.update((z[2]-1,z[2],z[2]+1))
  if z[3]<INF:C.update((z[3]-1,z[3],z[3]+1))
 for a,b in itertools.combinations(A,2):
  if max(a[2],b[2])>min(a[3],b[3]):continue
  if a[5]!=b[5]:
   q=(b[4]-a[4])//(a[5]-b[5]);C.update((q-1,q,q+1,q+2))
  elif a[4]==b[4] and a[9]==b[9] and a[7]!=b[7]:
   q=(b[6]-a[6])//(a[7]-b[7]);C.update((q-1,q,q+1,q+2))
 if not C:C={0}
 # Every singleton or affine-order/domain interval has representative.
 L=sorted(C);S=set(L);S.add(L[0]-1);S.add(L[-1]+1)
 for x,y in zip(L,L[1:]):
  if y-x>1:S.add((x+y)//2)
 return sorted(S),L[0],L[-1]
def eval_history(T,initial=()):
 initial=set(map(tuple,initial));G=bounds(T);out=set();bad=[];checked=0;reads=0;wide=[]
 for r,p in sorted(G.keys()|{(u%4,p)for u,p in initial}):
  A=G[r,p];P,lo,hi=points(A)
  P=sorted(set(P)|{(u-r)//4 for u,pp in initial if pp==p and u%4==r})
  # include neighbors of initial marks
  P=sorted(set(P)|{m+d for m in P for d in (-1,1)})
  for m in P:
   u=r+4*m;Q=sorted((-(z[4]+z[5]*m),z[9],z[6]+z[7]*m,z[8])for z in A if z[2]<=m<=z[3])
   color=int((u,p)in initial)
   for i,(_,j,t,c)in enumerate(Q):
    if c!=color:bad.append((u,p,i,j,t,c,color))
    color^=1
   checked+=1;reads+=len(Q)
   if color:out.add((u,p))
   if color and (m<lo or m>hi):wide.append((u,p))
  # All odd residual runs need expansion if non-singleton. Here finite
  # support small; replay every integer m between extreme breakpoints.
  mlo=min(P);mhi=max(P)
  if mhi-mlo>100000:raise ValueError('wide residual support')
  exact=set()
  for m in range(mlo,mhi+1):
   u=r+4*m;Q=[z for z in A if z[2]<=m<=z[3]]
   if (len(Q)+int((u,p)in initial))%2:exact.add((u,p))
  out={v for v in out if v[0]%4!=r or v[1]!=p}|exact
 return bad,out,checked,reads,wide
def separate(prev,new):
 # shift new down by even diagonal to guarantee all old ranks precede it.
 # For each overlapping affine ray-domain, min y difference occurs at
 # finite endpoint unless slope implies impossible unbounded separation.
 req=0
 for a in prev:
  for b in new:
   if a[:2]!=b[:2]:continue
   lo=max(a[2],b[2]);hi=min(a[3],b[3]);
   if lo>hi:continue
   slope=b[5]-a[5];const=b[4]-a[4]
   if slope>0:
    assert hi<INF,'unbounded upper separation'
    req=max(req,const+slope*hi+1)
   elif slope<0:
    assert lo>-INF,'unbounded lower separation'
    req=max(req,const+slope*lo+1)
   else:req=max(req,const+1)
 return -2*((req+1)//2)
def main():
 swap=sum((templates(z,j)for j,z in enumerate(X['swap'])),[])
 bad,trail,n,reads,wide=eval_history(swap);print('SWAP',len(bad),len(trail),n,reads,'wide',len(wide));assert not bad and not wide and trail==set(map(tuple,X['trail_after_swap']))
 results=[]
 for i,F in enumerate(X['followers']):
  prev=swap.copy();out=[]
  for j,z in enumerate(F['lanes'],2):
   T=templates(z,j);shift=separate(prev,T);T=templates(z,j,shift)
   bad1,trail1,n1,r1,wide1=eval_history(T,trail)
   assert not bad1 and not wide1,(i,j,bad1[:3],wide1)
   prev+=T
   out.append(dict(z,shift=shift,physical_heading=H[z['heading']],entry=[z['x']+shift,z['y']+shift,H[z['heading']]],physical_exit=[z['exit'][0]+shift,z['exit'][1]+shift,H[z['exit'][2]]],individual_checks=n1,individual_reads=r1))
   trail=trail1
  bad,T,n,reads,wide=eval_history(prev);assert not bad and not wide and T==trail==set(map(tuple,F['trail_out'])),(i,bad[:5],wide,T,trail,F['trail_out'])
  print('GROUP',i,'steps',[z['steps']for z in X['swap']+F['lanes']],'shifts',[z['shift']for z in out],'residual',len(T),'reps',n,'reads',reads,flush=True)
  results.append(dict(index=i,swap=X['swap'],followers=out,trail=sorted(T),reps=n,reads=reads))
  trail=set(map(tuple,X['trail_after_swap']))
 Path('verified-modules.json').write_text(json.dumps(results,indent=2))
if __name__=='__main__':main()
