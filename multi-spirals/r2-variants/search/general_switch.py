import sys,os,json,collections,itertools,time,functools
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / 'local-model'))
from charges import charge
from cornerlocal import *
from module_search import *
from compensate import footprint
st=time.monotonic();R=60
AB=[];BB=[]
for a,b in itertools.product(range(55),range(21)):
 w=O+V*a+J+F+T*b
 if footprint(w) is not None:AB.append((a,b,w))
for c,d in itertools.product(range(21),range(9)):
 w=F+T*c+K+V*d+O
 if footprint(w) is not None:BB.append((c,d,w))
print('indiv feasible',len(AB),len(BB),'time',time.monotonic()-st,flush=True)
A=[];B=[[],[]]
for a,b,w in AB:A.append((a,b,w,{(k,p):v for k,p,v in charge(w,0)},wturn(w)[:2]))
for c,d,w in BB:
 for p in (0,1):B[p].append((c,d,w,{(k,h):v for k,h,v in charge(w,p)},wturn(w)[:2]))
print('charge computed',time.monotonic()-st,flush=True)
# Bitset charge index by parity of relative placement.
N=len(BB);ALL=(1<<N)-1;I=[collections.defaultdict(int) for p in (0,1)]
for p in (0,1):
 for i,(c,d,w,q,D0) in enumerate(B[p]):
  for (k,h),v in q.items():I[p][k,h,v]|=1<<i
@functools.lru_cache(None)
def mask(p,k,h,v):
 vals=(-v,1-v)
 if 0 in vals:
  return (ALL ^ sum(I[p].get((k,h,z),0) for z in range(-6,7) if z!=0 and z not in vals))
 return I[p].get((k,h,vals[0]),0)|I[p].get((k,h,vals[1]),0)
stats=collections.Counter();hits=[]
for delta in range(-R,-3):
 for p in (0,1):
  for a,b,w,Aq,(dx,dy) in A:
   stats['profile_trials']+=N
   bits=ALL
   for (k,h),val in Aq.items():
    if val==1:continue
    bits &= mask(p,k-delta,h,val)
    if not bits:break
   if not bits:continue
   for (k,h),val in Aq.items():
    if val==1:
     bits &= mask(p,k-delta,h,val)
     if not bits:break
   while bits:
    bit=bits&-bits;bits^=bit;i=bit.bit_length()-1
    c,d,v,Bq,(dx2,dy2)=B[p][i]
    if any(val+Aq.get((k+delta,h),0) not in (0,1) for (k,h),val in Bq.items()):continue
    stats['charge']+=1
    # Y_input - Y_output = delta, X=dx-dx2-Yout, p=Yout mod2.
    for Yout in range(2,-delta-1):
     if Yout%2!=p:continue
     Y=Yout+delta;X=dx-dx2-Yout
     rows=[(0,0,w),(X,Y,v)]
     stats['geometry']+=1
     if not strips(rows):continue
     stats['strip']+=1
     if not check(rows):continue
     stats['local_sat']+=1
     hit=dict(a=a,b=b,c=c,d=d,X=X,Y=Y,Yout=Yout,key=kin(rows),out=kout(rows),lengths=[len(w),len(v)],rows=rows)
     hits.append(hit);print('HIT',a,b,c,d,X,Y,Yout,kin(rows),kout(rows),'twist',kout(rows)==twist(rows),flush=True)
 print('DELTA',delta,dict(stats),'time',time.monotonic()-st,flush=True)
 json.dump(dict(stats=stats,hits=hits),open('general-switch.json','w'))
print('FINAL',stats,flush=True)
