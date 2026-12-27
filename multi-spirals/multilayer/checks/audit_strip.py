#!/usr/bin/env python3
"""Independent pure-Python reconstruction, with no fixed search cap."""
from collections import deque
from itertools import combinations, product
import json
import sys

V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
x=y=d=0
P=[]
for t,c in enumerate(V):
    P.append((x,y,t,int(c=="L")))
    d = (d + (1 if c=="R" else -1)) % 4
    a,b = ((0,1),(1,0),(0,-1),(-1,0))[d]
    x,y=x+a,y+b
assert (x,y,d)==(-4,0,0)
assert min(y for x,y,t,c in P)==-4 and max(y for x,y,t,c in P)==0
word={}
for a,p,h in product(range(5),range(4),range(4)):
    word[a,p,h]=tuple(c for x,y,t,c in sorted(P) if y==-a and (p+x-y)%4==h)
def charge(w): return sum(1-2*c for c in w)
for p,h,b in product(range(4),range(4),range(2)):
    assert sum(charge(word[a,p,h]) for a in range(b,5,2))==0
rows=tuple(sum(charge(word[a,0,h]) for h in range(4)) for a in range(5))
assert rows == (2,4,0,-4,-2)
for p in range(4):
    assert sum(charge(word[0,p,h]) for h in range(4))==2
initial=(0,(0,)*8,(),False)
Q=deque([initial]); seen={initial}
edges=0; terminals=[0,0]; maxnew=0; maxactive=0
while Q:
    par,bits,A,dense = Q.popleft()
    # For each residue, an alternating word starting at b has charge <= 1-b.
    old = sum(charge(word[a,p,h]) for a,p in A for h in range(4))
    bound=(sum(1-bits[4*par+h] for h in range(4))-old)//2
    maxnew=max(maxnew,bound)
    for n in range(bound+1):  # deliberately no 4-layer cap
        if not A and not n: continue
        for positions in combinations(range(len(A)+n), n):
            chosen=set(positions)
            for p in product(range(4),repeat=n):
                oo=iter(A); nn=iter(p)
                X=tuple((0,next(nn)) if k in chosen else next(oo) for k in range(len(A)+n))
                E=list(bits)
                valid=True
                for h in range(4):
                    w=tuple(c for a,p in X for c in word[a,p,h])
                    k=4*par+h
                    if any(c != (E[k]^(j&1)) for j,c in enumerate(w)):
                        valid=False; break
                    E[k]^=len(w)%2
                if not valid: continue
                edges += 1
                D=bool(dense or n>=2 or (n>=1 and any(a==1 for a,p in A)))
                B=tuple((a+1,p) for a,p in X if a!=4)
                maxactive=max(maxactive,len(B))
                if not B:
                    if not any(E): terminals[D]+=1
                else:
                    T=(1-par,tuple(E),B,D)
                    if T not in seen: seen.add(T); Q.append(T)
assert (len(seen),edges,terminals,maxactive,sum(s[3] for s in seen))==(121,248,[8,0],3,40)
print("wall row charges", rows, "; eight per-layer residue charges = 0")
print("independent states",len(seen),"edges",edges,"terminal normal/dense",terminals,
      "max new-layer bound",maxnew,"max active",maxactive,"dense states",sum(s[3] for s in seen))
if len(sys.argv)>1:
    orig=json.load(open(sys.argv[1]))
    canonical=lambda s:(s[0],sum(b<<j for j,b in enumerate(s[1])),s[2],s[3])
    archived={(par,b,tuple(tuple(t) for t in A),d) for par,b,A,d in orig["state_list"]}
    assert {canonical(s) for s in seen}==archived
    print("all reachable states match archived certificate")
