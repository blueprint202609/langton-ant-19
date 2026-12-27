import json,collections,random,time,sys
from cornerlocal import VP,VO,walk,wturn,profile,events,bounds
D=dict(l.split() for l in open('double-words.txt') if l.strip());O,F,T,J,K=(D[x] for x in 'OFTJK')
def charge(w,p):
 # Canonical identity corner: P=(-dx-p,p), Q=(-p,dy+p).
 dx,dy,h=wturn(w);assert h==3
 X=-dx-p;Y=p;Qx=-p;Qy=dy+p
 A=collections.Counter();inc=[];out=[]
 for x,y,j,c in walk(w):A[(X+Y+x+y,(X+x)%2)]+=1-2*c
 for x,y,j,c in VP:inc.append((X+Y+x+y+4,(X+x)%2,1-2*c))
 for x,y,j,c in VO:out.append((Qx+Qy+x+y,(Qx+x)%2,1-2*c))
 lo=min([k for k,p in A]+[k for k,p,c in inc+out])-4
 hi=max([k for k,p in A]+[k for k,p,c in inc+out])+4
 for k in range(lo,hi+1):
  for pp in range(2):
   A[k,pp]+=sum(c for q,v,c in inc if v==pp and k>=q and (k-q)%4==0)+sum(c for q,v,c in out if v==pp and k<=q and (q-k)%4==0)
 # Outside interval tails cancel; validate boundary residues explicitly.
 assert all(A[k,p]==0 for k in list(range(lo,lo+4))+list(range(hi-3,hi+1)) for p in range(2))
 return tuple(sorted((k,p,v) for (k,p),v in A.items() if v))
def main():
 # The accepted catalogue is exported losslessly from the original profiles.
 import gzip
 C=gzip.open('catalogue.words.gz','rt').read().splitlines()
 from compensate import footprint
 assert C==sorted(set(C)) and len(C)==5593
 assert all(wturn(w)[2]==3 and footprint(w) is not None for w in C)
 rng=random.Random(811)
 G=collections.defaultdict(list)
 t=time.monotonic()
 for w in C:
  dx,dy,_=wturn(w)
  for p in (0,1):
   lam=(dx+dy+2*p)%4;Q=charge(w,p)
   G[(lam,Q)].append((w,p))
 profiles=[]
 for (lam,q),W in G.items():
  W.sort(key=lambda x:(len(x[0]),x[0]));profiles.append(dict(id=len(profiles),lam=lam,charge=q,words=W[:8],count=len(W),length=len(W[0][0])))
 json.dump(profiles,open('charge-profiles.json','w'))
 print('words',len(C),'profiles',len(profiles),'bylambda',collections.Counter(x['lam'] for x in profiles),'seconds',time.monotonic()-t,flush=True)
 # Cross-check direct ray event arithmetic on deterministic representative sample.
 for R in rng.sample(profiles,min(100,len(profiles))):
  w,p=R['words'][0];dx,dy,h=wturn(w);row=(-dx-p,p,w);lo,hi=bounds([row]);B=[]
  for k in range(lo,hi+1):
   for par in range(2):
    v=sum(1-2*e[-1] for e in events(row,k,par,0))
    if v:B.append((k,par,v))
  assert tuple(B)==tuple(map(tuple,R['charge']))
 print('crosscheck',min(100,len(profiles)),'PASS')
if __name__=='__main__':main()
