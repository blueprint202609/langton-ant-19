from strip import P
import collections,itertools,json
# Layers in chronological order, stored as (age, phase a). Process transverse heights descending.
# At each height, only the four ray residues with matching parity may have events.
W={}
for age in range(5):
 for a in range(4):
  for h in range(4):
   ev=sorted((x,j,c) for x,y,j,c in P if y==-age and (a+x-y)%4==h)
   W[age,a,h]=tuple(int(c) for x,j,c in ev)
def process(A,par,expected):
 for h in range(4):
  key=4*par+h;col=(expected>>key)&1
  for age,a in A:
   for c in W[age,a,h]:
    if c!=col:return None
    col^=1
  expected=(expected&~(1<<key))|(col<<key)
 return expected
def bound(A,par,expected):
 # Sum of charge at current height, over all four residues: each new top layer adds two R.
 # Existing layers + new ones must form alternating words starting at expected colors.
 old=sum(sum(1-2*c for c in W[age,a,h]) for age,a in A for h in range(4))
 maxbias=sum(1-((expected>>(4*par+h))&1) for h in range(4))
 return (maxbias-old)//2
def insert(A,n):
 # Insert n chronological layers (age0) at arbitrary ranks, preserving all older order.
 for Is in itertools.combinations(range(len(A)+n),n):
  for phases in itertools.product(range(4),repeat=n):
   j=k=0;Z=[]
   for i in range(len(A)+n):
    if j<n and Is[j]==i:Z.append((0,phases[j]));j+=1
    else:Z.append(A[k]);k+=1
   yield tuple(Z)
def run():
 # state = (height parity, expected bits, active old layers in chronological order, dense flag)
 # dense tracks once a pair of transverse positions is at distance <2.
 start=(0,0,(),False);q=collections.deque([start]);seen={start};edges=0;accept=[0,0];overflow=[];maxactive=0;parent={};depth={start:0}
 while q:
  s=q.popleft();par,e,A,dense=s
  nmax=bound(A,par,e)
  if nmax>4:
   overflow.append((s,nmax));continue
  for n in range(max(0,nmax)+1):
   if not A and not n:continue # cluster either starts or terminates; separated clusters independent
   for Z in insert(A,n):
    f=process(Z,par,e)
    if f is None:continue
    edges+=1;D=dense or n>=2 or (n>=1 and any(age==1 for age,a in A))
    X=tuple((age+1,a) for age,a in Z if age<4)
    maxactive=max(maxactive,len(X))
    if len(X)>8:overflow.append((s,n,X));continue
    if not X:
     if f==0:accept[D]+=1
     # A nonzero expected end is incompatible with total even layer charge.
     continue
    node=(1-par,f,X,D)
    if node not in seen:seen.add(node);parent[node]=(s,Z);depth[node]=depth[s]+1;q.append(node)
 print('states',len(seen),'edges',edges,'accept',accept,'overflow',len(overflow),'maxactive',maxactive,'dense states',sum(a[-1] for a in seen))
 json.dump(dict(states=len(seen),edges=edges,accept=accept,overflow=overflow[:20],overflow_count=len(overflow),maxactive=maxactive,dense_states=sum(a[-1] for a in seen),state_list=list(seen)),open('strip-automaton.json','w'))
if __name__=='__main__':run()
