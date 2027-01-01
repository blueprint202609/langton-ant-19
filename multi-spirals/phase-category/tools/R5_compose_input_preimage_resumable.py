"""Compose a projected input NFA with one typed physical lane and project
to its output. An NFA state contains the deterministic input subset for
one hidden input prefix and one exact lane history/suffix state. Hidden
colour choices remain nondeterministic, so correlations are preserved.
No angular window; count distinct finite colour words only afterwards.
"""
from R5_shifted_phase_frontier_wide import *
import sys
from R5_fifth_global_accept_check import read
fn=sys.argv[1];outfn=os.getenv('OUT','R5-composed-output-language.txt')
IN=set(map(int,os.getenv('PIN','2')));OUT=set(map(int,os.getenv('POUT','12')))
A_FINAL=os.getenv('FINAL_A','0');CAP=int(os.getenv('CAP','300000'))
PHASES[0]=(IN,OUT)
S,F,G=read(fn)
F0=json.load(open(fn+'.finish.json'))
F={i for p in A_FINAL for i in F0[p]}
@functools.lru_cache(500000)
def instep(I,c):return frozenset(j for i in I for j in G[i][c])
roots=[(frozenset(S[r]),0,r)for r in range(4)]
# On-the-fly suffix DAG quotient: equal outgoing output transitions
# into already-interned continuations are identical regular languages.
sys.setrecursionlimit(10000)
nodes=[];idx={};E=[];rev=[];Q=collections.deque();suffix={}
def add_node(x,row,queued):
 k=len(nodes);nodes.append(x);E.append(row);rev.append(set())
 for L in row:
  for j in L:rev[j].add(k)
 if queued:Q.append(k)
 return k
@functools.lru_cache(500000)
def tail_node(I,j,r):
 n=N[j];assert n[0]=='T';_,lab,dest=n
 A,d=lab[0];end=tail(lab[1:],dest)
 row=[set()for _ in range(4)]
 for c in range(4):
  if not (A>>c&1):continue
  J=instep(I,c^d)
  if not J:continue
  t=node((J,end,(r-1)%4))
  if t is not None:row[c].add(t)
 if not any(row):return None
 signature=(r,tuple(tuple(sorted(L))for L in row))
 if signature not in suffix:suffix[signature]=add_node((frozenset(),-1,r),row,False)
 return suffix[signature]
def node(x):
 I,j,r=x
 if N[j][0]=='T':return tail_node(I,j,r)
 if x not in idx:idx[x]=add_node(x,[set()for _ in range(4)],True)
 return idx[x]
# A complete frontier checkpoint is saved atomically at state boundaries.
import pickle,hashlib
CK=Path(os.getenv('CHECKPOINT',outfn+'.checkpoint'))
SIG=hashlib.sha256(Path(fn).read_bytes()+Path(fn+'.finish.json').read_bytes()+Path(os.environ['R5_CATALOG']).read_bytes()+Path(os.environ['R5_MIN_GENERATORS']).read_bytes()+repr(("preimage",sorted(IN),sorted(OUT),A_FINAL,LO,HI)).encode()).hexdigest()
if CK.exists():
 z=pickle.loads(CK.read_bytes());assert z['sig']==SIG,'checkpoint input/config changed'
 N[:]=z['N'];ids.clear();ids.update((v,i)for i,v in enumerate(N))
 nodes=z['nodes'];idx=z['idx'];E=z['E'];rev=z['rev'];Q=z['Q'];suffix=z['suffix'];I0=z['I0'];scans=z['scans']
 print('RESUME',scans,len(nodes),len(Q),flush=True)
else:
 I0=[node(x)for x in roots];scans=0
t0=time.time();last=t0
def checkpoint():
 tmp=CK.with_suffix(CK.suffix+'.tmp')
 with open(tmp,'wb')as f:pickle.dump(dict(sig=SIG,N=N,nodes=nodes,idx=idx,E=E,rev=rev,Q=Q,suffix=suffix,I0=I0,scans=scans),f,protocol=5)
 tmp.replace(CK)
 print('CHECKPOINT',scans,len(nodes),len(Q),CK.stat().st_size,flush=True)

while Q:
 i=Q.popleft();I,j,r=nodes[i];scans+=1
 for c in range(4):
  for k,b,acts in moves(0,j,r,c):
   J=instep(I,b)
   if not J:continue
   t=node((J,k,(r-1)%4))
   if t is not None:E[i][c].add(t);rev[t].add(i)
 if scans%100==0:print('COMPOSE DAG',scans,len(nodes),'suffix',len(suffix),'pending',len(Q),'sec',round(time.time()-t0),flush=True)
 now=time.time()
 if now-last>=45:
  checkpoint();last=time.time()
 if now-t0>=int(os.getenv('R5_PAUSE_SECONDS','1000000')):
  checkpoint();print('PAUSED',flush=True);sys.exit(75)
 if len(nodes)>CAP:
  checkpoint()
  print('UNKNOWN cap',len(nodes),'scans',scans,'pending',len(Q),flush=True);sys.exit(2)
FP={p:{i for i,(I,j,r)in enumerate(nodes)if I&F and j>=0 and N[j]==('E',p)}for p in OUT}
good=set().union(*FP.values());Q=collections.deque(good)
while Q:
 i=Q.popleft()
 for j in rev[i]:
  if j not in good:good.add(j);Q.append(j)
print('COMPOSE CLOSED',len(nodes),'coaccessible',len(good),'scans',scans,flush=True)
# Compress first by pruning all impossible continuations. Preserve exact
# terminal phase labels and initial white residue selectors.
D={i:k for k,i in enumerate(sorted(good))}
R=[nodes[i][-1]for i in sorted(good)]
E2=[[sorted(D[j]for j in A if j in good)for A in E[i]]for i in sorted(good)]
S0={D[i]for i in I0 if i in good};Q=collections.deque(S0)
while Q:
 i=Q.popleft()
 for j in E2[i][0]:
  if j not in S0:S0.add(j);Q.append(j)
S0=[sorted(i for i in S0 if R[i]==r)for r in range(4)]
rev0=collections.defaultdict(list)
for i,row in enumerate(E2):
 for j in row[0]:rev0[j].append(i)
F1={}
for p,L in FP.items():
 M={D[i]for i in L};Q=collections.deque(M)
 while Q:
  i=Q.popleft()
  for j in rev0[i]:
   if j not in M:M.add(j);Q.append(j)
 F1[p]=sorted(M)
Ftot=sorted({i for M in F1.values()for i in M})
with open(outfn,'w')as f:
 f.write(f'GLOBAL {len(E2)}\n')
 for L in S0:f.write(' '.join(map(str,[len(L)]+L))+'\n')
 f.write(' '.join(map(str,[len(Ftot)]+Ftot))+'\n')
 for i,A in enumerate(E2):
  f.write(str(R[i])+'\n')
  for L in A:f.write(' '.join(map(str,[len(L)]+L))+'\n')
Path(outfn+'.finish.json').write_text(json.dumps(F1))
print('COMPOSE COMPLETE',len(E2),'arcs',sum(len(L)for A in E2 for L in A),flush=True)
if CK.exists():CK.unlink()
