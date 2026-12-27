import sys,os,json,collections,itertools,time,functools
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parent / 'local-model'))
from charges import charge
from cornerlocal import *
from module_search import *
from compensate import footprint
st=time.monotonic()
# Directly generate known switch word families with free segment repetitions.
# Geometry a∈[0,40], b,c∈[0,16], d∈[0,12]; no fixed strip spacing except small bound.
ranges=list(itertools.product(range(41),range(17)))
AB=[];BB=[]
for a,b in ranges:
 w=O+V*a+J+F+T*b
 if footprint(w) is not None:
  AB.append((a,b,w))
for c,d in itertools.product(range(17),range(13)):
 w=F+T*c+K+V*d+O
 if footprint(w) is not None:
  BB.append((c,d,w))
print('indiv feasible',len(AB),len(BB),'time',time.monotonic()-st,flush=True)
A=[];B=[[],[]]
for a,b,w in AB:A.append((a,b,w,{(k,p):v for k,p,v in charge(w,0)},wturn(w)[:2]))
for c,d,w in BB:
 for p in (0,1):B[p].append((c,d,w,{(k,h):v for k,h,v in charge(w,p)},wturn(w)[:2]))
print('charge computed',time.monotonic()-st,flush=True)
stats=collections.Counter();hits=[]
for Y in range(-45,48):
 if abs(Y)<2 or abs(2-Y)<2:continue
 p=Y%2;delta=2*Y-2
 for a,b,w,Aq,(dx,dy) in A:
  bad=[(k,h,v) for (k,h),v in Aq.items() if v not in (0,1)]
  for c,d,v,Bq,(dx2,dy2) in B[p]:
   if (dy2-dy+dx-dx2+2*Y)%4:continue
   stats['trials']+=1
   if any(val+Bq.get((k-delta,h),0) not in (0,1) for k,h,val in bad):continue
   if any(val+Aq.get((k+delta,h),0) not in (0,1) for (k,h),val in Bq.items()):continue
   if any(val==1 and Bq.get((k-delta,h),0)>0 for (k,h),val in Aq.items()):continue
   stats['charge']+=1
   X=Y-2+dx-dx2;rows=[(0,0,w),(X,Y,v)]
   if not strips(rows):continue
   stats['strip']+=1
   if not check(rows):continue
   stats['local_sat']+=1
   hit=dict(a=a,b=b,c=c,d=d,X=X,Y=Y,key=kin(rows),out=kout(rows),lengths=[len(w),len(v)],rows=rows)
   hits.append(hit);print('HIT',a,b,c,d,X,Y,kin(rows),len(w),len(v),flush=True)
 print('Y',Y,dict(stats),'time',time.monotonic()-st,flush=True)
 json.dump(dict(stats=stats,hits=hits),open('param-switch.json','w'))
print('FINAL',stats,flush=True)
