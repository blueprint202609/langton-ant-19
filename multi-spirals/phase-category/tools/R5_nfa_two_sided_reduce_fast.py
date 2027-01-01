"""Exact alternating forward/backward bisimulation, with both boundary
selectors retained. Worklist splitting: Pre_c(B) splits current blocks.
All split children are enqueued (the deterministic smaller-half shortcut
alone is unsound for general NFA). Verify every final class exactly.
"""
import collections,json,sys,time
from pathlib import Path
src,dst=sys.argv[1:3]
def parse(fn):
 with open(fn)as f:
  _,n=f.readline().split();n=int(n)
  def row():
   a=list(map(int,f.readline().split()));assert a[0]==len(a)-1;return a[1:]
  S=[row()for _ in range(4)];F=row();R=[];G=[]
  for i in range(n):R.append(int(f.readline()));G.append([row()for _ in range(4)])
 return S,F,R,G
S,F,R,G=parse(src);n0=len(G)
FP=Path(src+'.finish.json');SP=Path(src+'.start.json')
finish={k:set(v)for k,v in json.load(open(FP)).items()}if FP.exists()else {'all':set(F)}
start={k:[set(v)for v in L]for k,L in json.load(open(SP)).items()}if SP.exists()else {'all':[set(v)for v in S]}
def reverse(G):
 R=[[[]for _ in range(4)]for _ in G]
 for i,A in enumerate(G):
  for c,L in enumerate(A):
   for j in L:R[j][c].append(i)
 return R
def labels_for(R,S,F,start,finish):
 # Preserve actual entrance phase where supplied; in older files preserve
 # the four white-prefix angular residue labels, not an invented pin.
 return [(R[i],tuple(r for r,st in enumerate(S)if i in st),tuple(k for k,L in start.items()if i in L[R[i]]),i in F,tuple(k for k,L in finish.items()if i in L))for i in range(len(R))]
def partition(G,labels):
 import subprocess,tempfile
 from pathlib import Path
 n=len(G);dic={};initial=[]
 for k in labels:
  if k not in dic:dic[k]=len(dic)
  initial.append(dic[k])
 with tempfile.TemporaryFile(mode='w+t') as f:
  f.write(str(n)+'\n')
  f.write(' '.join(map(str,initial))+'\n')
  for A in G:
   for L in A:f.write(' '.join(map(str,[len(L)]+L))+'\n')
  f.flush();f.seek(0)
  r=subprocess.run([str(Path(__file__).resolve().parent/'R5_bisim_partition_fast')],stdin=f,stdout=subprocess.PIPE,encoding='utf-8',check=True)
 p,*owner=map(int,r.stdout.split());assert len(owner)==n
 B=[set()for _ in range(max(owner)+1)]
 for i,k in enumerate(owner):B[k].add(i)
 # Independent exact final strong bisimulation signature check.
 sig={}
 for i,A in enumerate(G):
  k=owner[i];h=(labels[i],tuple(tuple(sorted({owner[j]for j in L}))for L in A))
  if k in sig:assert sig[k]==h
  else:sig[k]=h
 print('PARTITION VERIFIED',len(B),'of',n,'passes',p,flush=True)
 return owner,B
def quotient(G,R,S,F,start,finish,direction):
 labels=labels_for(R,[set(v)for v in S],set(F),start,finish)
 H=G if direction=='F'else reverse(G)
 C,B=partition(H,labels)
 # For backward merging, original outgoing transitions form their union.
 G2=[[set()for _ in range(4)]for _ in B];R2=[]
 for k,L in enumerate(B):
  R2.append(R[next(iter(L))])
  for i in L:
   for c,z in enumerate(G[i]):G2[k][c].update(C[j]for j in z)
 G2=[[sorted(x)for x in A]for A in G2]
 S2=[sorted({C[i]for i in L})for L in S];F2=sorted({C[i]for i in F})
 start2={p:[{C[i]for i in L}for L in LL]for p,LL in start.items()};finish2={p:{C[i]for i in L}for p,L in finish.items()}
 return G2,R2,S2,F2,start2,finish2
t0=time.time();counts=[n0]
for loop in range(20):
 prev=len(G)
 for d in 'FR':
  G,R,S,F,start,finish=quotient(G,R,S,F,start,finish,d);counts.append(len(G))
  print('DIRECTION',d,'states',len(G),'sec',round(time.time()-t0),flush=True)
 if len(G)==prev:break
else:print('Iteration cap, all completed quotients exact',flush=True)
with open(dst,'w')as f:
 f.write(f'GLOBAL {len(G)}\n')
 for L in S:f.write(' '.join(map(str,[len(L)]+L))+'\n')
 f.write(' '.join(map(str,[len(F)]+F))+'\n')
 for i,A in enumerate(G):
  f.write(str(R[i])+'\n')
  for L in A:f.write(' '.join(map(str,[len(L)]+L))+'\n')
if FP.exists():Path(dst+'.finish.json').write_text(json.dumps({p:sorted(L)for p,L in finish.items()}))
if SP.exists():Path(dst+'.start.json').write_text(json.dumps({p:[sorted(L)for L in LL]for p,LL in start.items()}))
res=dict(source=n0,final=len(G),counts=counts,verified=True,arcs=sum(len(L)for A in G for L in A))
Path(dst+'.reduce.json').write_text(json.dumps(res,indent=2));print('TWO-SIDED VERIFIED',res,flush=True)
