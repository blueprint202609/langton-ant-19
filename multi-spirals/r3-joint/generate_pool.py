import json,sys,collections,itertools,random
from pathlib import Path
import gzip
sys.path.insert(0,str(Path(__file__).resolve().parent/'model'))
from charges import charge
from cornerlocal import wturn
from compensate import footprint
P=json.load(open('charge-profiles.json'))
unit=[r for r in P if r['words'][0][1]==0 and all(abs(v)<=1 for k,p,v in r['charge'])]
# Diverse shortest profiles plus profiles with greater negative charge.
rng=random.Random(3921)
groups=collections.defaultdict(list)
for r in unit:
 n=sum(v<0 for k,p,v in r['charge']);pos=sum(v>0 for k,p,v in r['charge'])
 groups[(min(n,15),pos//10)].append(r)
A=[]
for x,rs in sorted(groups.items()):
 rs.sort(key=lambda r:r['length']);A.extend(rs[:4]+rng.sample(rs,min(5,len(rs))))
A=list({r['id']:r for r in A}.values())
W=dict(l.split() for l in open('double-words.txt') if l.strip());V,O,F,T,J,K=(W[k] for k in 'VOFTJK')
# Include long switch words derived from the newly discovered r=2 family.
S=[O]+[F+T*i for i in range(0,23)]
S += [O+V*a+J+F+T*b for a,b in itertools.product(range(0,55,2),range(0,18,2))]
S += [F+T*c+K+V*d+O for c,d in itertools.product(range(0,24,2),range(0,9,2))]
S += [O+V*(33+5*m)+J+F+T*(9-2*m) for m in range(5)]
S += [F+T*(10+2*m)+K+V*2+O for m in range(5)]
rows=[dict(id=str(r['id']),word=r['words'][0][0],charge=r['charge']) for r in A]
seen={r['word'] for r in rows}
for w in S:
 if w in seen or footprint(w) is None:continue
 q=charge(w,0)
 if not all(abs(v)<=1 for k,p,v in q):continue
 seen.add(w);rows.append(dict(id='S'+str(len(rows)),word=w,charge=q))
json.dump(rows,gzip.open('pool.json.gz','wt'))
print('pool',len(rows),'base',len(A),'special',len(rows)-len(A))
print('negative',collections.Counter(sum(v<0 for k,p,v in r['charge']) for r in rows))
