#!/usr/bin/env python3
"""Reference quotient: rank and affine phase labels of typed directed edges.
The caller supplies realizable edges or explicitly speculative edges. A closed
path here is only a candidate until integer geometry and read histories lift it.
All phases are encoded as 2*(u/2 mod 2)+(y mod 2) for even u=x-y.
"""
from collections import deque, defaultdict
from itertools import permutations
import argparse,json

def ident(r): return tuple(range(r))
def perm_comp(p,q): return tuple(q[i] for i in p)
def cycle(p):
    if set(p)!=set(range(len(p))): return False
    k=0; seen=set()
    while k not in seen: seen.add(k); k=p[k]
    return k==0 and len(seen)==len(p)
def act(t,x): return x ^ (2 if t and x&1 else 0)
def affine_comp(f,g):
    t,v=f; s,w=g
    return (t^s,act(s,v)^w)
def affine_run(f,x): return act(f[0],x)^f[1]
def swap(r,i):
    p=list(range(r));p[i],p[i+1]=p[i+1],p[i];return tuple(p)
def search(spec,bound=8,cap=1000000):
    r=spec['r']; start=spec['start']; goal=spec.get('rotation',4)
    assert r>1 and bound>=abs(goal)
    edges=defaultdict(list)
    for e in spec['edges']:
        p=tuple(e['perm']); assert set(p)==set(range(r))
        t,v=e.get('affine',[0,0]);assert t in (0,1) and 0<=v<4
        edges[e['source']].append(e)
    root=(start,ident(r),(0,0),0)
    q=deque([root]); pred={root:None}
    while q:
        s=q.popleft(); a,p,f,w=s
        if a==start and w==goal and f==(0,0) and cycle(p):
            seq=[]
            while pred[s] is not None:
                s,e=pred[s];seq.append(e)
            return dict(status='accepted',edges=seq[::-1],states=len(pred),scope={'rotation_bound':bound})
        for e in edges[a]:
            w2=w+e.get('rotation',0)
            if not -bound<=w2<=bound: continue
            t=(e['target'],perm_comp(p,tuple(e['perm'])),affine_comp(f,tuple(e.get('affine',[0,0]))),w2)
            if t not in pred: pred[t]=(s,e);q.append(t)
            if len(pred)>cap:return dict(status='unknown',states=len(pred),scope={'rotation_bound':bound})
    return dict(status='empty',states=len(pred),scope={'rotation_bound':bound})

def tests():
    for r in range(2,8):
        for js in permutations(range(r-1)):
            p=ident(r)
            for j in js:p=perm_comp(p,swap(r,j))
            assert cycle(p)
    for t in (0,1):
      for s in (0,1):
       for v in range(4):
        for w in range(4):
         for x in range(4):
          f=(t,v);g=(s,w); assert affine_run(affine_comp(f,g),x)==affine_run(g,affine_run(f,x))
    # A purely rank-level illustration of R5's real published sequence.
    r=5;p=ident(r)
    for j in (0,2,1,3):p=perm_comp(p,swap(r,j))
    assert cycle(p)
    print('rank tree (adjacent swaps) r=2..7; affine composition; R5 permutation',p,'PASS')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('graph',nargs='?');p.add_argument('--rotation-bound',type=int,default=8);p.add_argument('--cap',type=int,default=1000000);a=p.parse_args()
    if a.graph:print(json.dumps(search(json.load(open(a.graph)),a.rotation_bound,a.cap),indent=2))
    else:tests()
