import sys,itertools,json,collections,os,functools,time,heapq
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / 'local-model'))
from module_search import *
from compensate import synth
from scan_cycles import save
st=time.monotonic();Em=json.load(open('general-switch.json'))['hits'];Ei=json.load(open('id-edges.json'))['hits']
# exact local time rotation, exchanging both layers and advancing old first by U;
# both geometry and ordered ray check repeated.
def shifted(rows):
 return norm([rows[1],(rows[0][0]-2,rows[0][1]+2,rows[0][2])])
edges={}
for e in Em+Ei:
 rows=tuple(map(tuple,e['rows']))
 for r in [rows,tuple(shifted(rows))]:
  if r in edges:continue
  assert strips(r) and check(r)
  edges[r]=dict(rows=r,k=kin(r),o=kout(r),size=sum(len(w) for x,y,w in r),switch=(kin(r)[1][0]*kout(r)[1][0]<0))
E=list(edges.values());adj=collections.defaultdict(list)
for i,e in enumerate(E):adj[e['k']].append(i)
print('edges',len(E),'vertices',len(adj),'switch',sum(e['switch'] for e in E),flush=True)
def geometry(ids):
 mods=[E[i]['rows'] for i in ids]
 C=[r[0][2] for r in mods]+[r[1][2] for r in mods]
 R=[(r[1][0],r[1][1]) for r in mods]
 r=[rot(x,y,-j) for j,(x,y) in enumerate(R)]+[(-2,2)]
 c=[rot(*turn(w)[:2],-j) for j,w in enumerate(C)]
 v=[rot(-4,0,-j-1) for j in range(8)]
 diff=[]
 for j in range(4):
  target=r[j+1] if j<3 else (r[-1][0]-r[0][0],r[-1][1]-r[0][1])
  aa,bb=[target[i]-r[j][i]-(c[j+4][i]-c[j][i]) for i in range(2)]
  vx,vy=v[j]
  if vx:
   if bb!=0 or aa%vx!=0:return None
   diff.append(aa//vx)
  else:
   if aa!=0 or bb%vy!=0:return None
   diff.append(bb//vy)
 Fd=tuple(r[0][i]-sum(aa[i] for aa in c[:4]) for i in range(2))
 S=[max(0,-dd) for dd in diff];E0=[Fd[i]-sum(aa*bb[i] for aa,bb in zip(S,v)) for i in range(2)]
 for i in range(2):
  e=E0[i];vs=[j for j in range(4) if v[j][i]*e>0]
  if e:
   if len(vs)!=1 or e%4!=0:return None
   S[vs[0]]+=abs(e)//4
 S += [S[j]+diff[j] for j in range(4)]
 seq=[z for w,n in zip(C,S) for z in [[w,1,0],[V,n,1]]]
 x=y=h=0;P=[]
 for w,n in zip(C,S):
  P.append((x,y));u,t,dd=turn(w);u,t=rot(u,t,h);x+=u;y+=t;h=(h+dd)%4;u,t=rot(-4,0,h);x+=n*u;y+=n*t
 assert (x,y,h)==(-2,2,0)
 assert [tuple(P[j+4][i]-P[j][i] for i in range(2)) for j in range(4)]==r[:4]
 return dict(corners=C,counts=S,sequence=seq,modules=mods,points=P,interfaces=[(E[i]['k'],E[i]['o']) for i in ids],ids=ids,nswitch=sum(E[i]['switch'] for i in ids))
# Start at negative->positive switch, eliminate cyclic duplicates by choosing first known transition.
# Use index for final edge matching target.
adj2=collections.defaultdict(list)
for i,e in enumerate(E):adj2[e['k'],e['o']].append(i)
H={1:[],3:[]};stats=collections.Counter();serial=0
for i,e in enumerate(E):
 if not e['switch'] or e['k'][1][0]>0:continue
 target=twist(list(e['rows']))
 for j in adj[e['o']]:
  for k in adj[E[j]['o']]:
   for l in adj2[E[k]['o'],target]:
    ids=(i,j,k,l);stats['cycles']+=1
    ns=sum(E[a]['switch'] for a in ids);stats[f'switch{ns}']+=1
    if ns not in H:continue
    r=geometry(ids)
    if r is None:stats['nonintegral']+=1;continue
    length=sum(len(w)*a for w,a,b in r['sequence'])
    # Keep 100 shortest two-lap words for each category, plus compact corners.
    HQ=H[ns];serial+=1
    item=(-length,serial,ids)
    if len(HQ)<100:heapq.heappush(HQ,item)
    elif item>HQ[0]:heapq.heapreplace(HQ,item)
 print('switch',i,e['k'],e['o'],'stats',dict(stats),flush=True)
print('graph final',stats,'time',time.monotonic()-st,flush=True)
for ns,HQ in H.items():
 best=10**9
 for negL,z,ids in sorted(HQ,reverse=True):
  r=geometry(ids);B=synth(r['sequence'],32)
  if B is None:stats[f'finitefail{ns}']+=1;continue
  stats[f'finitepass{ns}']+=1
  if len(B)<best:
   B=synth(r['sequence'],64)
   if B and len(B)<best:
    best=len(B);save(r,B,f'graph-best-{ns}');print('BEST',ns,'black',best,'L',-negL,'ids',ids,'count',r['counts'],'interfaces',r['interfaces'],flush=True)
print('FINAL',stats,'time',time.monotonic()-st,flush=True)
