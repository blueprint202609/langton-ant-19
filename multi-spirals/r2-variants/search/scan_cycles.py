import sys,itertools,json,collections,os,functools,time
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / 'local-model'))
from module_search import *
from compensate import synth
@functools.lru_cache(None)
def idrow(Y,k):
 a=F+T*k;dx,dy,_=turn(a);du,dv,_=turn(O);Yout=Y+13-k;X=dx-du-Yout
 rows=[(0,0,a),(X,Y,O)]
 if not strips(rows) or not check(rows):return None
 return rows
def assemble(M,ks,minimum=0):
 a,b,c,d=33+5*M,9-2*M,10+2*M,2;Y=-7-2*M
 wA=O+V*a+J+F+T*b;wB=F+T*c+K+V*d+O
 dx,dy,_=turn(wA);du,dv,_=turn(wB);X=Y-2+dx-du
 rows=[(0,0,wA),(X,Y,wB)]
 assert strips(rows) and check(rows) and kout(rows)==twist(rows)
 start=Y2=kout(rows)[1][0];modules2=[rows]
 for k in ks:
  rr=idrow(Y2,k)
  if rr is None:return None
  assert kin(rr)==kout(modules2[-1])
  modules2.append(rr);Y2=kout(rr)[1][0]
 if kout(modules2[-1]) != twist(rows):return None
 C=[r[0][2] for r in modules2]+[r[1][2] for r in modules2]
 R=[(r[1][0],r[1][1]) for r in modules2]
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
 S=[max(minimum,minimum-dd) for dd in diff]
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
 return dict(corners=C,counts=S,sequence=seq,modules=modules2,points=P,m=M,k=ks,interfaces=[(kin(rr),kout(rr)) for rr in modules2],minimum=minimum)
def save(r,B,folder):
 os.makedirs(folder,exist_ok=True);json.dump(r,open(folder+'/new-geometry.json','w'))
 with open(folder+'/new-board.txt','w') as f:
  for x,y in B:f.write(f'{x} {y}\n')
if __name__=='__main__':
 m=int(sys.argv[1]);t=time.monotonic();stats=collections.Counter();results=[];best=10**9
 for a,b in itertools.product(range(1,40,2),repeat=2):
  c=39-a-b
  if c<1:continue
  if a==b==c==13:continue # exclude previous geometry
  n=0
  try:r=assemble(m,(a,b,c),n)
  except AssertionError:stats['geometry_fail']+=1;continue
  if r is None:stats['local_fail']+=1;continue
  stats['local_sat']+=1
  # Verify finite trace, screen initial support. 20 pairs enough for many boards; full 64 for shortlisted.
  B=synth(r['sequence'],20)
  if B is None:stats['trace_fail']+=1;continue
  stats['finite_sat']+=1
  num=len(B);r['black20']=num;results.append(r)
  if num<best:
   B=synth(r['sequence'],64)
   if B is None:continue
   if len(B)<best:
    best=len(B);r['black64']=best
    name=f'cycle-best-m{m}'
    save(r,B,name);print('BEST',m,(a,b,c),best,r['counts'],r['interfaces'],flush=True)
 print('FINAL',m,stats,'time',time.monotonic()-t,'BEST',best,flush=True)
 json.dump(sorted(results,key=lambda r:r['black20']),open(f'cycle-m{m}.json','w'))
