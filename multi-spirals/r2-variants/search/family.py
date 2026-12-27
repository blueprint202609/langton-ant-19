import sys,itertools,json,collections,os
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / 'local-model'))
from module_search import *
from compensate import synth
for m in range(1,5):
 a,b,c,d=33+5*m,9-2*m,10+2*m,2;Y=-7-2*m
 wA=O+V*a+J+F+T*b;wB=F+T*c+K+V*d+O
 dx,dy,_=turn(wA);du,dv,_=turn(wB);X=Y-2+dx-du
 rows=[(0,0,wA),(X,Y,wB)]
 assert strips(rows) and check(rows) and kout(rows)==twist(rows)
 hit=dict(a=a,b=b,c=c,d=d,X=X,Y=Y,key=kin(rows),out=kout(rows),lengths=[len(wA),len(wB)],rows=rows)
 ID=F+T*13
 dx,dy,_=turn(ID);ux,uy,_=turn(O)
 Y=hit['out'][1][0];X=dx-ux-Y;rows2=[(0,0,ID),(X,Y,O)]
 assert strips(rows2) and check(rows2) and kin(rows2)==kout(rows2)==hit['out']
 C=[wA]+[ID]*3+[wB]+[O]*3
 R=[(hit['X'],hit['Y'])]+[(X,Y)]*3
 r=[rot(x,y,-j) for j,(x,y) in enumerate(R)]+[(-2,2)]
 c=[rot(*turn(w)[:2],-j) for j,w in enumerate(C)]
 v=[rot(-4,0,-j-1) for j in range(8)]
 diff=[]
 for j in range(4):
  target=r[j+1] if j<3 else (r[-1][0]-r[0][0],r[-1][1]-r[0][1])
  aa,bb=[target[i]-r[j][i]-(c[j+4][i]-c[j][i]) for i in range(2)]
  vx,vy=v[j]
  if vx:assert bb==0 and aa%vx==0;diff.append(aa//vx)
  else:assert aa==0 and bb%vy==0;diff.append(bb//vy)
 Fd=tuple(r[0][i]-sum(aa[i] for aa in c[:4]) for i in range(2))
 S=[max(1,1-dd) for dd in diff]
 E=[Fd[i]-sum(aa*bb[i] for aa,bb in zip(S,v)) for i in range(2)]
 for i in range(2):
  e=E[i];vs=[j for j in range(4) if v[j][i]*e>0]
  if e: assert len(vs)==1 and e%4==0;S[vs[0]]+=abs(e)//4
 S += [S[j]+diff[j] for j in range(4)]
 seq=[z for w,n in zip(C,S) for z in [[w,1,0],[V,n,1]]]
 x=y=h=0;P=[]
 for w,n in zip(C,S):
  P.append((x,y));u,t,dd=turn(w);u,t=rot(u,t,h);x+=u;y+=t;h=(h+dd)%4
  u,t=rot(-4,0,h);x+=n*u;y+=n*t
 assert (x,y,h)==(-2,2,0)
 assert [tuple(P[j+4][i]-P[j][i] for i in range(2)) for j in range(4)]==r[:4]
 p=f'family-{m}';os.makedirs(p,exist_ok=True)
 json.dump(dict(corners=C,counts=S,sequence=seq,known_geometry=hit,identity=rows2,points=P),open(p+'/new-geometry.json','w'))
 B=synth(seq,64)
 if B is None: print(m,'NO BOARD',flush=True);continue
 with open(p+'/new-board.txt','w') as f:
  for x,y in B:f.write(f'{x} {y}\n')
 print(m,'BLACK',len(B),'COUNTS',S,'KEY',kin(rows),'OUT',kout(rows),'N',sum(len(w)*aa for w,aa,bb in seq),flush=True)
