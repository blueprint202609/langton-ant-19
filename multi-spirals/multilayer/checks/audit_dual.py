#!/usr/bin/env python3
"""Independent integer-only verification of the rational relaxation certificate."""
import json, sys
from pathlib import Path
d=Path(sys.argv[1])
P=json.loads((d/'charge-profiles.json').read_text())
D=json.loads((d/'charge-dual-integer.json').read_text())
W={(k,p):w for k,p,w in D['weights']}
assert len(W)==len(D['weights'])==74
assert all(isinstance(w,int) for w in W.values())
C=[r for r in P if r['lam']==1]
assert len(P)==11186 and len(C)==5593
def score(r):
    Q={(k,p):v for k,p,v in r['charge']}
    assert len(Q)==len(r['charge'])
    return sum(v*W.get(k,0) for k,v in Q.items())
m=min(map(score,C)); B=sum(max(0,v) for v in W.values())
assert (m,B,B//m)==(998,9674,9)
R={}
for r in P:
    for word,p in r['words']:
        R[word,p]=(r['lam'],sorted(tuple(t) for t in r['charge']))
for (word,p),(lam,Q) in R.items():
    lam2,Q2=R[word,1-p]
    assert lam2==(lam+2)%4
    assert Q2==sorted((k,1-q,v) for k,q,v in Q)
print("integer certificate:",len(W),"weights;",len(C),"lambda-1 catalogue profiles")
print("minimum per profile =",m,"; capacity =",B,"; layer bound =",B//m)
print("parity swapped records checked:",len(R))
