import json,collections
from fractions import Fraction
P=[p for p in json.load(open('charge-profiles.json')) if p['lam']==1];D=json.load(open('charge-lp.json'));R={(k,p):Fraction(v) for k,p,v in D['dual']}
for d in (1000,10000,100000,1000000):
 w={k:round(v*d) for k,v in R.items()}
 m=min(sum(w.get((k,p),0)*c for k,p,c in a['charge']) for a in P);B=sum(max(0,v) for v in w.values())
 print(d,'min',m,'upper',B,'floor',B//m if m>0 else None)
 if m>0 and B<10*m:
  json.dump(dict(den=d,weights=[(*k,v) for k,v in sorted(w.items()) if v],minimum=m,upper=B,max_layers=B//m,catalog=len(P)),open('charge-dual-integer.json','w'));break
# verify lambda3 parity swap for each word
A=json.load(open('charge-profiles.json'));W={tuple(r['words'][0]):(r['lam'],tuple(map(tuple,r['charge']))) for r in A}
for (w,p),(lam,Q) in W.items():
 m,R=W[w,1-p];assert m==(lam+2)%4;assert tuple(sorted((k,1-e,c) for k,e,c in Q))==R
print('lambda parity equivalence',len(W),'PASS')
