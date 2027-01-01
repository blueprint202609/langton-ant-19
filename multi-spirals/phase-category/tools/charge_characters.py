#!/usr/bin/env python3
"""Verify four mod-4 ray characters as pose-potential differences.
Coordinates are the NE frame used by verify_module. The supplied basis
was originally computed in the old fold frame; the coordinate change below
is explicit. Tests exhaust all 128 posture-compatible residues, both turns.
"""
from pathlib import Path
import json,itertools
P=Path(__file__).resolve().parent.parent/'data'/'r5-residual-charge-basis.json'
if not P.exists(): P=Path('r5-residual-charge-basis.json')
J=json.load(open(P));W=J['weights'];Phi={tuple(p):tuple(v) for p,v in J['potential']}
D=((0,1),(1,0),(0,-1),(-1,0))
def pot(p):
    x,y,h=p
    return Phi[((y-1)%8,(-x+y-1)%8,(h-1)%4)]
def weight(u,r):return tuple(w[2*((-u-1)%8)+(1-r)] for w in W)
def dot(Q):
    return tuple(sum(k*weight(u,r)[i] for (u,r),k in Q.items())%4 for i in range(4))
def add(a,b):return tuple((x+y)%4 for x,y in zip(a,b))
if __name__=='__main__':
    count=0
    for x,y,h in itertools.product(range(8),range(8),range(4)):
        if (x+y+h)%2:continue
        for s in (1,-1):
            H=(h+s)%4;dx,dy=D[H];q=(x+dx,y+dy,H)
            assert tuple((b-a)%4 for a,b in zip(pot((x,y,h)),pot(q)))==tuple(s*w%4 for w in weight(x-y,y%2))
            count+=1
    G={(0,0,0,0)}
    for u,r in itertools.product(range(8),range(2)):
        w=weight(u,r);G={add(v,tuple(k*x%4 for x in w)) for v in G for k in range(4)}
    assert len(G)==256
    print('local turn identities',count,'image group order',len(G),'PASS')
