import json,math
from collections import Counter
D=json.load(open('certificate-data.json'))
for s in range(2,65,2):
 g=math.gcd(s,8);cs=D[str(g)]['certs'];mods=[x['modulus']for x in cs];ww=[q['weights'] for q in cs]
 dp={(tuple(0 for _ in mods),0):1}
 for j in range(2*g):
  row=tuple(w[j]for w in ww);m=s//g;nq={}
  for (r,k),n in dp.items():
   for t in range(m+1):
    p=(tuple((a+t*b)%q for a,b,q in zip(r,row,mods)),k+t)
    nq[p]=nq.get(p,0)+n*math.comb(m,t)
  dp=nq
 ans=[]
 for r in (1,2):
  target=tuple(w[-2]*s*r % m for w,m in zip(ww,mods));ans.append({str(k):v for (a,k),v in sorted(dp.items()) if a==target})
 if str(s) in D:assert D[str(s)]['census']==ans,(s,D[str(s)]['census'],ans)
 print(s,g,[sum(c.values()) for c in ans],flush=True)
