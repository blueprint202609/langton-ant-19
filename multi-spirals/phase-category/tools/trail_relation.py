#!/usr/bin/env python3
"""Finite letter-to-letter transducer relations over ray-pair masks (0..3).
Transitions carry input/output masks. Composition synchronizes a shared mask.
The exact product does not enumerate accepted words or presume that a
physical turn-word is uniquely determined by its trail. Endpoints and
phase tags are states, not discarded metadata.
"""
from collections import defaultdict,deque
import argparse,json

def index(R):
    G=defaultdict(list)
    for a,x,y,b in R['arcs']:
        assert x in range(4) and y in range(4)
        G[a].append((x,y,b))
    return G

def product(R,S,cap=None):
    A,B=index(R),index(S); roots={(a,b) for a in R['start'] for b in S['start']}
    F,G=set(R['finish']),set(S['finish'])
    Q=deque(sorted(roots));seen=set(roots);arcs=set()
    while Q:
        a,b=Q.popleft()
        for x,y,c in A[a]:
            for yy,z,d in B[b]:
                if y!=yy:continue
                t=(c,d);arcs.add(((a,b),x,z,t))
                if t not in seen:seen.add(t);Q.append(t)
                if cap is not None and len(seen)>cap:return {'status':'unknown','states':len(seen)}
    C={s:i for i,s in enumerate(sorted(seen))}
    return dict(status='complete',start=sorted(C[s] for s in roots),finish=sorted(C[s] for s in seen if s[0] in F and s[1] in G),arcs=sorted([C[a],x,y,C[b]] for a,x,y,b in arcs),states=len(C))

def image_accept(R,A,B):
    # Check membership of a fixed input/output pair, exact even with nondeterminism.
    if len(A)!=len(B):return False
    S=set(R['start']);G=index(R)
    for x,y in zip(A,B):S={j for i in S for u,v,j in G[i] if u==x and v==y}
    return bool(S & set(R['finish']))

def projection(R,inputs):
    G=index(R); S=set(R['start'])
    for x in inputs:S={j for i in S for a,b,j in G[i] if a==x}
    return bool(S & set(R['finish']))
def tests():
    # A physically abstract algebraic example; not a claimed ant segment.
    R={'start':[0],'finish':[2],'arcs':[[0,0,1,1],[1,0,2,2]]}
    S={'start':[0],'finish':[2],'arcs':[[0,1,3,1],[1,2,0,2]]}
    P=product(R,S);assert image_accept(P,[0,0],[3,0]);assert not image_accept(P,[0,0],[0,3])
    assert projection(P,[0,0]); assert not projection(P,[0,1])
    print('synchronous relation product PASS')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('R',nargs='?');p.add_argument('S',nargs='?');p.add_argument('--cap',type=int);a=p.parse_args()
    if a.R and a.S:print(json.dumps(product(json.load(open(a.R)),json.load(open(a.S)),a.cap),indent=2))
    else:tests()
