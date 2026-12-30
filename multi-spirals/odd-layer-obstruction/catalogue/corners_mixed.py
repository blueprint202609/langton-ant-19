import collections,itertools,json,sys,time
from pathlib import Path
D=((0,1),(1,0),(0,-1),(-1,0))
V='RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'
WALLS=sorted({w for l in Path(__file__).with_name('mixed28.log').read_text().splitlines() if l.startswith('HIT 32 ') for w in l.split()[2:4]})

def walk(w):
 x=y=d=0;p=[]
 for c in w:
  c=int(c=='L');p.append((x,y,c));d=(d+1-2*c)%4;a,b=D[d];x+=a;y+=b
 return p,(x,y,d)

def strip(a,b,Y,h):
 E=collections.defaultdict(list)
 for i,w in enumerate((a,b)):
  for j,(x,y,c) in enumerate(walk(w)[0]):
   E[(y+i*Y)%2,(x-y+i*h)%4].append((-y-i*Y,i,x,j,c))
 return all(e[0][-1]==0 and all(a[-1]!=b[-1] for a,b in zip(e,e[1:])) for v in E.values() if (e:=sorted(v)))

def gen(N):
 words=[];seen={}
 def dfs(w,x,y,d):
  if d==3:words.append((w,x,y))
  if len(w)==N:return
  old=seen.get((x,y))
  for c in (0,1):
   if old==c:continue
   seen[x,y]=c;e=(d+1-2*c)%4;u,v=D[e];dfs(w+'RL'[c],x+u,y+v,e)
  if old is None:del seen[x,y]
  else:seen[x,y]=old
 dfs('',0,0,0);return words

def profile(w,x,y,a,b):
 p,_=walk(w);q=collections.Counter((u+v,u%2) for u,v,c in [])
 inc=[(u+v+4,u%2,1-2*c) for u,v,c in walk(a)[0]]
 out=[(x+y+u-v,(x-v)%2,1-2*c) for u,v,c in walk(b)[0]]
 for u,v,c in p:q[u+v,u%2]+=1-2*c
 ks=[k for k,j in q]+[k for k,j,c in inc+out];lo=min(ks)-8;hi=max(ks)+8
 for k,j,c in inc:
  for z in range(k,hi+1,4):q[z,j]+=c
 for k,j,c in out:
  for z in range(k,lo-1,-4):q[z,j]+=c
 # Mixed individual walls can have nonzero tails. Keep the full periodic tail
 # using a COMMON window instead of incorrectly assuming individual cancellation.
 return q,lo,hi

def exactq(w,x,y,a,b,L,H):
 p,_=walk(w);q=collections.Counter()
 for u,v,c in p:q[u+v,u%2]+=1-2*c
 for u,v,c in walk(a)[0]:
  k=u+v+4
  for z in range(k,H+1,4):q[z,u%2]+=1-2*c
 for u,v,c in walk(b)[0]:
  k=x+y+u-v
  for z in range(k,L-1,-4):q[z,(x-v)%2]+=1-2*c
 return {k:v for k,v in q.items() if v}

def local(rows):
 E=collections.defaultdict(list)
 for i,(X,Y,w,a,b) in enumerate(rows):
  p,(u,v,_)=walk(w);A=walk(a)[0];B=[(-y,x,c) for x,y,c in walk(b)[0]]
  for j,(x,y,c) in enumerate(p):
   x+=X;y+=Y;E[x+y,x%2].append(((x-x%2)//2,i,1,0,j,c))
  for k in range(-100,101):
   for z in (0,1):
    for j,(x,y,c) in enumerate(A):
     v0=k-z-Y-y
     if v0%2:continue
     g=v0//2;t=z-X+2*g-x
     if t%4==0 and t//4>=1:E[k,z].append((g,i,0,-t//4,j,c))
    for j,(x,y,c) in enumerate(B):
     v0=X+u+x-z
     if v0%2:continue
     g=v0//2;t=Y+v+2*g+y-(k-z)
     if t%4==0 and t//4>=0:E[k,z].append((g,i,2,t//4,j,c))
 return all(not v or v[0][-1]==0 and all(a[-1]!=b[-1] for a,b in zip(v,v[1:])) for e in E.values() if (v:=sorted(e)))

def run(N):
 words=gen(N);print('WORDS',len(words),'WALLS',WALLS,flush=True)
 # Only near interfaces (larger gaps are a separate search). Each interface is (word pair,Y,phase).
 I=[]
 for a,b in itertools.product(WALLS,repeat=2):
  for Y in range(-8,9):
   if abs(Y)<2:continue
   for h in range(4):
    if strip(a,b,Y,h):I.append((a,b,Y,(h+Y)%4))
 print('INTERFACES',len(I),flush=True)
 # Build profile index for each ordered pair of in/out wall words. The window
 # covers all candidate paths and all tested translations. Only central window
 # is inspected on combination; eight outer rays are the periodic tails.
 L,H=-N*2-28,N*2+28
 cache={}
 def get(a,b):
  k=a,b
  if k not in cache:
   g=collections.defaultdict(list)
   for w,x,y in words:
    q=exactq(w,x,y,a,b,L,H)
    g[tuple(sorted(q.items()))].append((w,x,y))
   G=list(g.items());idx=collections.defaultdict(int)
   for i,(q,_) in enumerate(G):
    for key,v in q:idx[key,v]|=1<<i
   cache[k]=G,idx,(1<<len(G))-1
  return cache[k]
 stats=collections.Counter();hits=[]
 # Narrow the first run to one specific wall pair and its exchange.
 a,b=next((a,b) for a,b,y,h in I if a=='RRRLRLRLLLLRLRLR' and b=='LRLRLRRRRLRLRLLL')
 incoming=[z for z in I if z[:2]==(a,b)]
 outgoing=[z for z in I if z[:2] in ((a,b),(b,a))]
 for a,b,Y,Xmod in incoming:
  for c,d,Z,Hmod in outgoing:
   A,_,_=get(a,c);B,idx,ALL=get(b,d)
   print('PAIR',WALLS.index(a),WALLS.index(b),Y,Xmod,WALLS.index(c),WALLS.index(d),Z,Hmod,'profiles',len(A),len(B),flush=True)
   for qa,wa in A:
    Q=dict(qa)
    for X in range(-20,21):
     if X%4!=Xmod:continue
     delta=X+Y
     # Ignore truncation boundary; full charge tails still covered by central interval.
     must=[(k,p,v) for (k,p),v in qa if abs(k)<=N+22 and v not in (0,1)]
     bits=ALL;stats['profile_tests']+=1
     for k,p,v in must:
      kk=(k-delta,(p-X)%2)
      bits&=idx[kk,-v]|idx[kk,1-v]
      if not bits:break
     while bits:
      bit=bits&-bits;bits^=bit;qb,wb=B[bit.bit_length()-1];R=dict(qb)
      if any(v+Q.get((k+delta,(p+X)%2),0) not in (0,1) for (k,p),v in qb if abs(k+delta)<=N+22):continue
      if any(v+R.get((k-delta,(p-X)%2),0) not in (0,1) for (k,p),v in qa if abs(k)<=N+22):continue
      stats['charge']+=1
      for w,x,y in wa:
       for z,u,v in wb:
        if x-X-u!=Z or (Y+v-y)%4!=Hmod:continue
        stats['geometry']+=1
        rr=[(0,0,w,a,c),(X,Y,z,b,d)]
        if local(rr):
         stats['local']+=1;hits.append(rr);print('HIT',len(w),len(z),rr,flush=True)
 print('FINAL',dict(stats),'hits',len(hits),flush=True)
 Path(__file__).with_name(f'corners{N}.json').write_text(json.dumps(hits))
if __name__=='__main__':run(int(sys.argv[1]))
