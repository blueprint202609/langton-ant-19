import sys,itertools,json,collections
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / 'local-model'))
from module_search import *
D=json.load(open('param-switch.json'))
for hit in D['hits']:
 if hit['Y']!=-9:continue
 (x0,y0,wA),(x1,y1,wB)=hit['rows']
 ID=F+T*13
 dx,dy,_=turn(ID);ux,uy,_=turn(O)
 Y=hit['out'][1][0];X=dx-ux-Y
 rows2=[(0,0,ID),(X,Y,O)]
 assert strips(rows2) and check(rows2) and kin(rows2)==kout(rows2)==tuple(map(tuple,hit['out']))
 C=[wA]+[ID]*3+[wB]+[O]*3
 R=[(x1,y1)]+[(X,Y)]*3
 r=[rot(x,y,-j) for j,(x,y) in enumerate(R)]+[(-2,2)]
 c=[rot(*turn(w)[:2],-j) for j,w in enumerate(C)]
 v=[rot(-4,0,-j-1) for j in range(8)]
 # displacement between same orientation starts; difference second vs first for first 3.
 diff=[]
 for j in range(4):
  # r[j+1]-r[j] difference of block displacement, except j=3 where r4=group displacement-r0
  target=r[j+1] if j<3 else (r[-1][0]-r[0][0],r[-1][1]-r[0][1])
  a,b=[target[i]-r[j][i]-(c[j+4][i]-c[j][i]) for i in range(2)]
  vx,vy=v[j]
  if vx:assert b==0 and a%vx==0;diff.append(a//vx)
  else:assert a==0 and b%vy==0;diff.append(b//vy)
 # first lap displacement r0
 Fd=tuple(r[0][i]-sum(a[i] for a in c[:4]) for i in range(2))
 print('C',c,'strides',v,'target',Fd,'diff',diff,'r',r)
 # Minimum counts satisfying a>=1 and a+diff>=1, then first-lap displacement.
 # Opposite side counts are signed pairs; can shift both by n independently.
 S=[max(1,1-d) for d in diff]
 E=[Fd[i]-sum(a*b[i] for a,b in zip(S,v)) for i in range(2)]
 for i in range(2):
  e=E[i];vs=[j for j in range(4) if v[j][i]*e>0]
  if e: assert len(vs)==1 and e%4==0;S[vs[0]]+=abs(e)//4
 S+= [S[j]+diff[j] for j in range(4)]
 print('MIN COUNTS',S,'corner lengths',list(map(len,C)),flush=True)
 # Independently verify exact positions.
 def seq(counts):
  A=[]
  for w,n in zip(C,counts):A.extend([[w,1,0],[V,n,1]])
  return A
 x=y=h=0;P=[]
 for w,n in zip(C,S):
  P.append((x,y));u,t,dd=turn(w);u,t=rot(u,t,h);x+=u;y+=t;h=(h+dd)%4
  u,t=rot(-4,0,h);x+=n*u;y+=n*t
 assert (x,y,h)==(-2,2,0)
 assert [tuple(P[j+4][i]-P[j][i] for i in range(2)) for j in range(4)]==r[:4]
 json.dump(dict(corners=C,counts=S,sequence=seq(S),known_geometry=hit,identity=rows2,points=P),open('new-geometry.json','w'))
 print('POINTS',P,flush=True)
