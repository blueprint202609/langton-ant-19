import gzip
import json,random,collections,sys,time,os
P=json.load(gzip.open('pool.json.gz','rt'));N=len(P);D=160;W=(2*D+1)*2;T=N*W;NB=(T+7)//8
rng=random.Random(827142)
Q=[{(k,p):v for k,p,v in x['charge']} for x in P]
pos=[[(k,p) for (k,p),v in q.items() if v==1] for q in Q];neg=[[(k,p) for (k,p),v in q.items() if v==-1] for q in Q]
I={};st=time.monotonic()
# One bit represents (word, relative diagonal shift, relative parity).
for i,q in enumerate(Q):
 for (k,p),v in q.items():
  for d in range(-D,D+1):
   z=i*W+2*(d+D);byte=z//8
   for e in (0,1):
    key=k+d,p^e,v
    a=I.get(key)
    if a is None:a=I[key]=bytearray(NB)
    b=z+e;a[b//8]|=1<<(b%8)
I={k:int.from_bytes(v,'little') for k,v in I.items()}
print('INDEX',N,T,len(I),'sec',time.monotonic()-st,flush=True)
ALL=(1<<T)-1
S=collections.Counter();records=[];seen=set();L=int(sys.argv[1]);MAX=int(sys.argv[2])
def pair(q,r):return all(0<=q.get(k,0)+r.get(k,0)<=1 for k in q.keys()|r.keys())
for it in range(L):
 # Sample the overlapping pair. Bias toward words with negative charge.
 i=rng.randrange(N);j=rng.randrange(N)
 if not neg[i] and not neg[j]:continue
 if neg[i] and (not neg[j] or rng.randrange(2)):
  k,p=rng.choice(neg[i]);u,v=rng.choice(pos[j]) if pos[j] else (10000,0)
 else:
  u,v=rng.choice(neg[j]);k,p=rng.choice(pos[i]) if pos[i] else (10000,0)
 d=k-u;e=p^v
 if abs(d)>D:continue
 # break duplicate shifts; focus on non-pair-compatible corner charge
 key=i,j,d,e
 if key in seen:continue
 seen.add(key);S['pairs']+=1
 A=Q[i];B={(k+d,p^e):v for (k,p),v in Q[j].items()};U=A.copy()
 for k,v in B.items():U[k]=U.get(k,0)+v
 if any(v< -1 or v>2 for v in U.values()):S['impossible_unit']+=1;continue
 req=[(k,1 if v==-1 else -1) for k,v in U.items() if v not in (0,1)]
 if not req:S['pair_charge_already']+=1;continue
 S['defective_pair']+=1
 # mandatory coordinates, ordered by selectivity.
 masks=[I.get((k[0],k[1],v),0) for k,v in req]
 masks.sort(key=int.bit_count)
 bits=ALL
 for b in masks:
  bits &= b
  if not bits:break
 if not bits:continue
 S['mandatory_pass']+=1
 # Exclude forbidden values on pair-support coordinates.
 for k,v in U.items():
  if v==1:bits &= ~I.get((k[0],k[1],1),0)
  elif v==0:bits &= ~I.get((k[0],k[1],-1),0)
  if not bits:break
 if not bits:continue
 S['support_pass']+=1
 # Limited sample of possible placements, random starting index + low-bit iteration.
 pivot=rng.randrange(T);bits2=bits>>pivot
 if not bits2:bits2=bits;pivot=0
 cap=8
 while bits2 and cap:
  v=bits2&-bits2;bits2^=v;idx=pivot+v.bit_length()-1;k0,f=divmod(idx,W);dd,ee=divmod(f,2);dd-=D
  C={(k+dd,p^ee):v for (k,p),v in Q[k0].items()};cap-=1;S['candidate_checked']+=1
  if any(not 0<=v+U.get(k,0)<=1 for k,v in C.items()):continue
  # Pair charge-incompatibility score. Three mutually incompatible pairs are especially useful.
  nbad=1+int(not pair(A,C))+int(not pair(B,C))
  records.append(dict(i=i,j=j,k=k0,d=d,e=e,dd=dd,ee=ee,nbad=nbad))
  S['triple_pass']+=1;S['bad_pairs_'+str(nbad)]+=1
  if len(records)>=MAX:break
 if it%5000==0:print('PROG',it,dict(S),flush=True)
 if len(records)>=MAX:break
json.dump(records,gzip.open('joint-candidates.json.gz','wt'))
print('FINAL',dict(S),'sec',time.monotonic()-st,'records',len(records),flush=True)
