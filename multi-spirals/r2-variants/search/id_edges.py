import sys,collections,itertools,json,time
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / 'local-model'))
from module_search import *
from charges import charge
from compensate import footprint
stats=collections.Counter();hits=[];st=time.monotonic()
# Extend known two-layer corner by arbitrary transverse and tangential shift;
# allow distinct O variants formed by deleting/adding short closed detours in known catalog.
W=[]
for k in range(0,41):
 w=F+T*k
 if footprint(w) is not None:W.append((k,w))
# O displacement may not change, but catalogue offers detours and distinct variants.
# First exact parameter family F+T^k and O.
for flipped in (False,True):
 for k,w in W:
  a,b=(O,w) if flipped else (w,O)
  dx,dy,_=turn(a);du,dv,_=turn(b)
  A={(x,y):v for x,y,v in charge(a,0)};bad=[(x,y,v) for (x,y),v in A.items() if v not in (0,1)]
  B=[{(x,y):v for x,y,v in charge(b,p)} for p in (0,1)]
  for Y in itertools.chain(range(-45,-1),range(2,46)):
   for Yout in itertools.chain(range(-45,-1),range(2,46)):
    X=dx-du-Yout
    rows=[(0,0,a),(X,Y,b)]
    if not strips(rows):continue
    stats['trials']+=1
    p=(X+du-dx)%2
    delta=X+Y+du-dx
    Q=B[p]
    if any(val+Q.get((x-delta,y),0) not in (0,1) for x,y,val in bad):continue
    if any(val+A.get((x+delta,y),0) not in (0,1) for (x,y),val in Q.items()):continue
    stats['charge']+=1
    if not check(rows):continue
    stats['sat']+=1
    r=dict(k=k,flipped=flipped,kin=kin(rows),kout=kout(rows),rows=rows,lengths=(len(a),len(b)))
    hits.append(r)
    if kin(rows)!=kout(rows):print('NONID',k,flipped,kin(rows),kout(rows),flush=True)
  if k%10==0:print('PROG',flipped,k,stats,time.monotonic()-st,flush=True)
 json.dump(dict(stats=stats,hits=hits),open('id-edges.json','w'))
print('FINAL',stats,time.monotonic()-st,flush=True)
