"""Finite constructive certificate for four N->W compound corners.
Rotates/positions them, checks seams and every actual quadrant read, builds
initial black board, replays complete laps. All generation statement uses
exact finite ray checks + pure V tails and separation, not sample replay.
Only valid for four compound corners (one growth group per quadrant).
"""
import json,argparse
from pathlib import Path
from R5_module_port_closure import *
from R5_quadrant_seed import audit
from R5_left_gap_cone import walk,V,H,D as STEP
def local_points(z):
 p=(z['x'],z['y'],H[z['heading']]);W,q=walk(p,z['word']);assert q==(*z['exit'][:2],H[z['exit'][2]])
 yield p[:2];yield q[:2]
 for u,y,t,c in W:yield (u+y,y)
 # +/- one full V cycle at each port in its tangent direction.
 for a in (p,q):
  B,b=walk(a,V);dx,dy=b[0]-a[0],b[1]-a[1]
  for u,y,t,c in B:
   yield (u+y,y);yield (u+y-dx,y-dy)
def world_bounds(mods,R,S):
 B=[]
 for j,M in enumerate(mods):
  pts=[add(rot(x,R[j]['rotation']),S['translations'][j])for z in M['lanes']for x in local_points(z)]
  B.append(tuple((min(p[i]for p in pts),max(p[i]for p in pts))for i in (0,1)))
 return B
def quadrant_split(B):
 # NE,NW,SW,SE order. East uses x>=sx, north y>=sy.
 x0=max(B[j][0][1]for j in (1,2))+1;x1=min(B[j][0][0]for j in (0,3))
 y0=max(B[j][1][1]for j in (2,3))+1;y1=min(B[j][1][0]for j in (0,1))
 if x0>x1 or y0>y1:return None
 return ((x0+x1)//2,(y0+y1)//2)
def local_translate(T,k,c):
 C=tuple(2*x-1 for x in c);z=add(rot(sub(mul(2,T),C),-k),(1,1));assert all(x%2==0 for x in z)
 return tuple(x//2 for x in z)
def world_seed(p,k,c):
 C=tuple(2*x-1 for x in c);z=add(rot(sub(mul(2,p),(1,1)),k),C);assert all(x%2==0 for x in z)
 return tuple(x//2 for x in z)
def initial_epochs(R,slips,order):
 r=len(R[0]['perm']);E=[[None]*r for j in R];i=order[0][0]-1;n=0
 initial=i
 for lap in range(r):
  for j,A in enumerate(R):
   assert E[j][i] is None;E[j][i]=(n,n,n)
   if lap==0 and j==0:E[j][i]=(n+1,n,n)
   i=A['perm'][i];n+=slips[j][i]
 assert i==initial and n==1 and all(e is not None for L in E for e in L)
 return E
def build(mods,slips,margin=100):
 assert len(mods)==4
 assert all(all(z['heading']=='N'and z['exit'][2]=='W'for z in m['lanes'])for m in mods)
 R=rotations(mods,d='N');assert [x['rotation']for x in R]==[0,1,2,3]
 # same corner growth direction, 4 cells extra per connector per epoch
 for _ in range(20):
  S=solve_fixed(R,slips,margin)
  c=quadrant_split(world_bounds(mods,R,S))
  if c is not None:break
  margin*=2
 else:raise AssertionError('no separated quadrants; margin limit')
 assert S['growth']==[1]*4 and len(S['chronologies'])==1
 O=S['chronologies'][0];E=initial_epochs(R,slips,O);black=set();stats=[]
 for j,M in enumerate(mods):
  L=M['lanes'];Q=[L[i-1]for i in O[j]];ep=[E[j][i-1]for i in O[j]]
  t=local_translate(S['translations'][j],j,c)
  assert all(x+t[0]>=1 and y+t[1]>=1 for z in Q for x,y in local_points(z))
  a=audit(Q,ep,t)
  if a['status']!='pass':raise ValueError(('initial boundary obstruction',j,{k:v for k,v in a.items() if k!='seed'}))
  B={world_seed(p,j,c)for p in a.pop('seed')};assert not B&black;black|=B
  stats.append(a)
 return R,S,c,E,black,stats
def replay(mods,slips,R,S,black,groups):
 r=len(R[0]['perm']);i=S['chronologies'][0][0][0]-1;n=0
 a=R[0]['start'][i];p=add(a,S['translations'][0]);x,y=p;h=H[R[0]['di']]
 start=(x,y,h);B=set(black);steps=0;records=[]
 def run(w):
  nonlocal x,y,h,steps
  for t in w:
   cell=(x,y);c=cell in B;assert c==(t=='L'),('replay mismatch',steps,cell,t)
   if c:B.remove(cell)
   else:B.add(cell)
   h=(h+(-1 if c else 1))%4;dx,dy=STEP[h];x+=dx;y+=dy;steps+=1
 for group in range(groups):
  before=steps
  for lap in range(r):
   for j,A in enumerate(R):
    expected=add(add(A['start'][i],S['translations'][j]),mul(n,A['G']))
    assert (x,y)==expected and h==H[A['di']]
    run(mods[j]['lanes'][i]['word']);i=A['perm'][i]
    assert (x,y)==add(add(A['end'][i],S['translations'][j]),mul(n,A['G']))and h==H[A['do']]
    count=S['wall_periods'][j][i]+n*S['growth'][j];assert count>=0
    run(V*count);n+=slips[j][i]
  d=steps-before;records.append(d)
  if group:assert records[-1]-records[-2]==128*r
  assert (x,y,h)==(start[0]+2*(group+1),start[1]+2*(group+1),start[2])
 return dict(lanes=r,group_growth=128*r,groups=groups,steps=steps,group_lengths=records,initial_pose=start,final_pose=[x,y,h],final_black=len(B))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('input');p.add_argument('--margin',type=int,default=100);p.add_argument('--groups',type=int,default=4);p.add_argument('--out',default='R5-four-quadrant-certificate.json');a=p.parse_args()
 data=json.load(open(a.input));M=[json.load(open(o))if isinstance(o,str)else o for o in data['modules']];slips=data['slips']
 R,S,c,E,B,stats=build(M,slips,a.margin);P=replay(M,slips,R,S,B,a.groups)
 out=dict(modules=M,slips=slips,closure=S,split=c,epoch_minima=E,quadrant_stats=stats,initial_black=sorted(B),replay=P)
 Path(a.out).write_text(json.dumps(out));print('initial black',len(B),'quadrant split',c,'group replay',P)
