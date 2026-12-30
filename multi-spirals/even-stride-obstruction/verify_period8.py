"""Independent relation verifier. No solver or lattice library required."""
import json
from collections import defaultdict
from pathlib import Path
DIR=((0,1),(1,0),(0,-1),(-1,0))
D=json.loads((Path(__file__).parent/'local-reduce.json').read_text())
assert set(D)=={'0,0','0,1','1,0','1,1'}
for key,terms in D.items():
 a,h=map(int,key.split(','));sumq=defaultdict(int)
 for k,u,v,b,j,d in terms:
  assert (j+d)%2==0 and len(u)==len(v)==6
  endpoints=[]
  for coeff,w in [(k,u),(-k,v)]:
   x,y,e=j+b,b,d
   for c in w:
    assert c in 'RL'
    sg=1 if c=='R' else -1
    sumq[y%2,x-y]+=coeff*sg
    e=(e+sg)%4;dx,dy=DIR[e];x+=dx;y+=dy
   endpoints.append((x,y,e))
  assert endpoints[0]==endpoints[1]
 actual={k:v for k,v in sumq.items() if v}
 assert actual=={(a,h):1,(a,h+8):-1},(key,actual)
 print(key,'terms',len(terms),'l1 coefficients',sum(abs(t[0])for t in terms),'OK')
