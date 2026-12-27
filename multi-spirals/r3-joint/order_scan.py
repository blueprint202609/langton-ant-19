import json,sys,collections,random,time
from pathlib import Path
import gzip
sys.path.insert(0,str(Path(__file__).resolve().parent/'model'))
from general_order import solve_rows
from cornerlocal import wturn,check
from module_search import strips,kin,kout
P=json.load(gzip.open('pool.json.gz','rt'));C=json.load(gzip.open('joint-candidates.json.gz','rt'))
# Deduplicate exact placements up to a common diagonal shift and parity; orders tried in two cyclic classes.
seen=set();A=[]
for r in C:
 a=[(r['i'],0,0),(r['j'],r['d'],r['e']),(r['k'],r['dd'],r['ee'])]
 b=[]
 for _,d,e in a:
  b.append(tuple(sorted((i,k-d,p^e) for i,k,p in a)))
 key=min(b)
 if key not in seen:seen.add(key);A.append(r)
A.sort(key=lambda r:(-r['nbad'],sum(len(P[r[k]]['word']) for k in ['i','j','k'])))
sh,ns=map(int,sys.argv[1:]);S=collections.Counter();hits=[];st=time.monotonic()
for j,r in enumerate(A):
 if j%ns!=sh:continue
 rows=[]
 for i,delta,ep in [(r['i'],0,0),(r['j'],r['d'],r['e']),(r['k'],r['dd'],r['ee'])]:
  w=P[i]['word'];dx,dy,hd=wturn(w)
  rows.append((-dx+ep,delta-ep,w))
 for order in [(0,1,2),(0,2,1)]:
  B=[rows[i] for i in order]
  out,n,why=solve_rows(B,False)
  S['orders']+=1;S[why]+=1
  for x in out:
   assert check(x['rows'])
   if not strips(x['rows']):S['strip_fail']+=1;continue
   hit=dict(candidate=r,order=order,**x,kout=kout(x['rows']));hits.append(hit);print('HIT',j,order,kin(x['rows']),kout(x['rows']),flush=True)
 S['triples']+=1
 if S['triples']%25==0:print('PROG',j,dict(S),'sec',time.monotonic()-st,flush=True)
 json.dump(hits,open(f'order-hits-{sh}.json','w'))
print('DONE',len(A),dict(S),'hits',len(hits),'sec',time.monotonic()-st,flush=True)
