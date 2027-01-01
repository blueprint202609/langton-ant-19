"""Existential synchronous intersection of a projected colour NFA with
a typed physical lane's macro-language, without materializing macro
suffix nodes or enumerating input trails. Reach[s] is a bitset of input
NFA states paired with exact physical macro state s. Delta propagation
is the ordinary product reachability. Accepted witnesses are replayed.
"""
from R5_shifted_phase_frontier_wide import *
from R5_fifth_global_accept_check import accepts
import sys
CAP=int(os.getenv('CAP','1000000'));PIN=set(map(int,os.getenv('PIN','03')));POUT=set(map(int,os.getenv('POUT','0123')))
NONEMPTY=os.getenv('NONEMPTY','1')=='1'
fn=sys.argv[1]
def parse(fn):
 with open(fn)as f:
  _,n=f.readline().split();n=int(n)
  def row():
   a=list(map(int,f.readline().split()));assert a[0]==len(a)-1;return a[1:]
  S=[row()for _ in range(4)];F=row();R=[];G=[]
  for i in range(n):R.append(int(f.readline()));G.append([row()for _ in range(4)])
 return S,F,R,G
S,F,R,G=parse(fn)
if os.getenv('FINAL_A'):
 x=json.load(open(fn+'.finish.json'));F=sorted({i for p in os.getenv('FINAL_A')for i in x[p]})
def bits(L):
 v=0
 for i in L:v|=1<<i
 return v
def members(x):
 while x:
  v=x&-x;i=v.bit_length()-1;yield i;x^=v
FB=bits(F);rows=[[bits(L)for L in A]for A in G];NB=len(G)
# Optional nonempty tracking is exact: second flag records at least one
# black column in the common input mask, not simply a nonzero macro.
@functools.lru_cache(500000)
def image(x,A):
 v=0
 for i in members(x):
  for c in range(4):
   if A>>c&1:v|=rows[i][c]
 return v
def through(x,flag,L):
 # Split states by whether the input has a nonwhite column.
 cur={flag:x}
 for A,d in L:
  nxt={}
  for k,B in cur.items():
   if not B:continue
   if not NONEMPTY or k:
    Y=image(B,A)
    if Y:nxt[k]=nxt.get(k,0)|Y
   else:
    a=image(B,A&1);b=image(B,A&14)
    if a:nxt[False]=nxt.get(False,0)|a
    if b:nxt[True]=nxt.get(True,0)|b
  cur=nxt
  if not cur:break
 return cur
@functools.lru_cache(None)
def mac(s):
 j,r=s;n=N[j];out={}
 def add(t,L,act):
  if L and all(A for A,d in L):out.setdefault((t,L),act)
 if n[0]=='B':
  add((0,(r-1)%4),((1,0),),())
  if r%2==0:
   for p in range(2):
    if phased(r,p) in PIN:
     for t,L,acts in mac((active(p,initial),r)):add(t,L,(('start',p),)+acts)
 elif n[0]=='E':add((j,(r-1)%4),((1,0),),())
 else:
  _,mode,p,H=n
  for labs,k,act in blocks(j):add((k,(r-len(labs))%4),labs,tuple(('word',v)for v in act))
  if mode==0 and phased(r,p)in POUT:
   L=ending(j);add((1+phased(r,p),(r-len(L))%4),L,(('end',phased(r,p)),))
 return tuple((t,L,acts)for (t,L),acts in out.items())
reach={};pending={};Q=collections.deque();parents={};nreach=0
def push(s,B,prev):
 global nreach
 B&=~reach.get(s,0)
 if not B:return
 reach[s]=reach.get(s,0)|B;nreach+=B.bit_count()
 if not pending.get(s,0):Q.append(s)
 pending[s]=pending.get(s,0)|B
 for i in members(B):parents[s,i]=prev
for r in range(4):push(((0,r),False),bits(S[r]),None)
scanned=0;t0=time.time();found=None
while Q:
 s=Q.popleft();delta=pending.pop(s);scanned+=1;state,flag=s
 if N[state[0]][0]=='E' and (flag or not NONEMPTY) and reach[s]&FB:
  found=s,next(members(reach[s]&FB));break
 for t,L,acts in mac(state):
  for f,B in through(delta,flag,L).items():push((t,f),B,(s,delta,L,acts))
 if scanned%100==0:print('BLOCK PRODUCT',scanned,'states',len(reach),'pairs',nreach,'pending',len(Q),'sec',round(time.time()-t0),flush=True)
 if nreach>CAP:break
result=dict(status='accepted'if found else 'empty'if not Q else 'unknown',macro_states=len(reach),pairs=nreach,iterations=scanned,pending=len(Q))
if found:
 # Backtrack within each macro, using exact forward DP over input NFA
 # states and nonemptiness flag. Parent references strictly precede
 # each newly reached pair, so reconstruction terminates.
 s,j=found;parts=[]
 while parents[s,j] is not None:
  prev,delta,L,acts=parents[s,j];prev_state,prev_f=prev;now={(i,prev_f):None for i in members(delta)};layers=[]
  for A,d in L:
   nex={}
   for (i,f)in now:
    for c in range(4):
     if A>>c&1:
      ff=(f or c!=0)if NONEMPTY else f
      for k in G[i][c]:nex.setdefault((k,ff),(i,f,c))
   layers.append(nex);now=nex
  _,fl=s;cur=(j,fl);assert cur in now;word=[]
  for layer in reversed(layers):
   i,f,c=layer[cur];word.append(c);cur=(i,f)
  parts.append((word[::-1],acts));s=prev;j=cur[0]
 parts=parts[::-1];u=s[0][1];M=set();rec=dict(words=[],start=None,y=None)
 for L,acts in parts:
  for a in acts:
   if a[0]=='start':rec['start']=u-HI;rec['y']=a[1]
   if a[0]=='word':rec['words'].append(a[1])
  for c in L:
   for r in range(2):
    if c>>r&1:M.add((u,r))
   u-=1
 assert accepts(M,list(map(set,S)),set(F),G)
 w=''.join(idP[i]['word']for i in rec['words']);p=rec['y'];q=walk((rec['start']+p,p,0),w)[1]
 l=dict(x=rec['start']+p,y=p,heading='W',word=w,steps=len(w),exit=[*q[:2],'W'])
 bad,O,_,_,wide=eval_history(templates(l,0),M);assert not bad and not wide
 result.update(mask=sorted(M),lane=l,output=sorted(O),words=rec['words'])
print('BLOCK PRODUCT RESULT',result,flush=True)
Path(os.getenv('OUT','R5-macro-language-intersection-result.json')).write_text(json.dumps(result,indent=2))
