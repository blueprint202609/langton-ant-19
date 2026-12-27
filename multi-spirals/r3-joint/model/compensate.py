"""Exact temporal interface CSP for same-displacement alternative corners.
All spatially affected coordinates are covered by finitely many rays.
On each ray, affine event indices and interval endpoints give a finite partition.
"""
import collections,json,random,sys,math,re,time,functools,os
from z3native import z
from geometry_bound import bound
D=((0,1),(1,0),(0,-1),(-1,0))
V='RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'
@functools.lru_cache(maxsize=5000)
def footprint(w,d=0):
 x=y=0;f={}
 for c in w:
  k=x,y;v=int(c=='L')
  if k in f:
   if f[k][1]==v:return None
   f[k]=(f[k][0],v)
  else:f[k]=(v,v)
  d=(d+1-2*v)%4;a,b=D[d];x+=a;y+=b
 return (x,y,d),f
def pose(w):
 a=footprint(w);return a[0] if a else None
def turn(w):
 x=y=d=0
 for c in w:d=(d+1-2*(c=='L'))%4;a,b=D[d];x+=a;y+=b
 return x,y,d
def diff(a,b):return sum(a.get(k)!=b.get(k) for k in a.keys()|b.keys())
def build_options(seq,N,seed,cat):
 rng=random.Random(seed);opts=[];meta=[]
 for i,(w,a,b) in enumerate(seq):
  if i%2==0:opts.append([w]);continue
  p,F=footprint(w)
  Q=[v for v in cat[p] if v!=w]
  # Include distant interface variants, shorter words, and different known corners.
  near=sorted(Q,key=lambda v:(diff(F,footprint(v)[1]),len(v),v))
  short=sorted(Q,key=lambda v:(len(v),v))
  long=sorted(Q,key=lambda v:(-diff(F,footprint(v)[1]),len(v),v))
  pool=list(dict.fromkeys(near[:N//3]+short[:N//4]+long[:N//4]))
  rem=[v for v in Q if v not in pool];rng.shuffle(rem);pool=(pool+rem)[:N-1]
  opts.append([w]+pool)
 return opts
def families(seq,opts):
 F=[];x=y=u=v=d=0
 for i,((w,a,b),ws) in enumerate(zip(seq,opts)):
  if not b and a!=1:
   assert len(ws)==1
   ws=[w*a];a=1
  p,base=footprint(ws[0],d);dx,dy,nd=p
  for k,w0 in enumerate(ws):
   p,A=footprint(w0,d);assert p==(dx,dy,nd)
   for (P,Q),(first,last) in A.items():
    F.append((x+P,y+Q,u,v,dx if b else 0,dy if b else 0,a,b,i,k,first,last))
  x+=dx*a;y+=dy*a;u+=dx*b;v+=dy*b;d=nd
 assert u==v==d==0
 return [(P,Q,U+x,V+y,A,B,a,b,i,k,f,l) for P,Q,U,V,A,B,a,b,i,k,f,l in F]
def cross(x,y,u,v):return x*v-y*u
def raykey(x,y,u,v):return u,v,x*v-y*u,x%abs(u) if u else y%abs(v)
def div(a,b,c):
 assert a%c==0,(a,b,c)
 if b%c:return None
 return a//c,b//c
def constraint(A,B,lo,hi):
 # A*n+B >=0
 if A>0:lo=max(lo,-(B//A))
 elif A<0:hi=min(hi,B//(-A))
 elif B<0:return 1,0
 return lo,hi
INF=10**18
def event(e,q,ray,r,mod):
 # Target coordinate q+(mod*n+r)*ray for integer n>=0.
 x,y=q;u,v=ray;X=x+u*r;Y=y+v*r;U=u*mod;V=v*mod
 a,b,g,h,dx,dy,n,k,i,j,f,l=e
 lo,hi=0,INF
 if k:
  den=cross(g,h,dx,dy)
  assert den
  t=div(cross(U,V,dx,dy),cross(X-a,Y-b,dx,dy),den)
  w=div(cross(g,h,U,V),cross(g,h,X-a,Y-b),den)
  if t is None or w is None:return
  A,B=t;J,K=w
  lo,hi=constraint(J,K,lo,hi);lo,hi=constraint(k*A-J,n+k*B-K-1,lo,hi)
 else:
  den=cross(U,V,g,h)
  if den:
   num=cross(a-X,b-Y,g,h)
   if num%den:return
   lo=hi=num//den
   if lo<0:return
   t=div(0,X+U*lo-a,g) if g else div(0,Y+V*lo-b,h)
   if t is None:return
   A,B=t
   if a+g*B!=X+U*lo or b+h*B!=Y+V*lo:return
  else:
   if cross(X-a,Y-b,g,h):return
   t=div(U,X-a,g) if g else div(V,Y-b,h)
   if t is None:return
   A,B=t
  J=K=0
 lo,hi=constraint(A,B,lo,hi)
 if lo<=hi:return (lo,hi,A,B,i,J,K,j,f,l)
def patterns(seq,opts):
 F=families(seq,opts);fixed=[];growth=[]
 rays={};bydir=collections.defaultdict(list);nonpar=collections.defaultdict(list)
 for e in F:
  x,y,u,v,dx,dy,a,b,i,j,f,l=e
  assert u or v
  if b:growth.append(e)
  else:
   fixed.append(e);bydir[raykey(x,y,u,v)].append(e);nonpar[(u,v)].append(e)
   if len(opts[i])>1:
    key=raykey(x,y,u,v)
    if key not in rays or x*u+y*v<sum(a*b for a,b in zip(rays[key],(u,v))):rays[key]=(x,y)
 P=set();stats=collections.Counter()
 for key,q in rays.items():
  u,v=key[:2];ray=u,v
  # Include both orientations of collinear fixed rays, and each transverse family.
  ff=bydir[key]+bydir.get(raykey(*q,-u,-v),[])
  gg=[]
  for (g,h),E in nonpar.items():
   if cross(u,v,g,h):gg.extend(E)
  pool=ff+gg+growth
  for r in range(4):
   ev=[];cuts={0}
   for e in pool:
    a=event(e,q,ray,r,4)
    if a is None:continue
    ev.append(a);cuts.add(a[0])
    if a[1]<INF:cuts.add(a[1]+1)
   # Group equivalent affine visits before crossing analysis.
   slopes=set((a[2],a[3]) for a in ev)
   for A,B in slopes:
    for C,E in slopes:
     if A!=C:
      k=(E-B)//(A-C)
      if k>=0:cuts.update((k,k+1))
   # Within a growing block, different repetitions have parallel indices;
   # any possible crossing of repetition indices is covered too.
   rep=collections.defaultdict(set)
   for lo,hi,A,B,i,J,K,j,f,l in ev:rep[A,B,i].add((J,K))
   for vs in rep.values():
    for A,B in vs:
     for C,E in vs:
      if A!=C:
       k=(E-B)//(A-C)
       if k>=0:cuts.update((k,k+1))
   cuts=sorted(cuts)
   for idx,t in enumerate(cuts):
    active=collections.defaultdict(list)
    for lo,hi,A,B,i,J,K,j,f,l in ev:
     if lo<=t<=hi:active[A*t+B,i,J*t+K].append((j,f,l))
    S=[]
    for (_,i,_),xs in sorted(active.items()):
     # No duplicated alternatives for a particular visit/repetition.
     assert len(xs)==len(set(j for j,f,l in xs))
     S.append((i,tuple(sorted(xs))))
    if not S:continue
    far=idx==len(cuts)-1
    P.add((far,tuple(S)));stats['intervals']+=1
   stats['residues']+=1
  stats['rays']+=1
 # Independent of candidate: cells on no altered ray have exactly original events.
 return P,dict(stats)
def encode(P,opts,force=True):
 setup=['(set-option :timeout 15000)'];vars=[];vi={}
 for i,ws in enumerate(opts):
  if len(ws)==1:continue
  names=[f'x{i}_{j}' for j in range(len(ws))];vars.extend(names);vi[i]=names
  setup.extend(f'(declare-const {nm} Bool)' for nm in names)
  setup.append('(assert (or '+' '.join(names)+'))')
  setup.append('(assert ((_ at-most 1) '+' '.join(names)+'))')
 if force:setup.append('(assert (or '+' '.join(f'(not {v[0]})' for v in vi.values())+'))')
 clauses=set()
 def ass(s):clauses.add(s)
 def sb(v,n):return v if n else '(not '+v+')'
 for idx,(far,S) in enumerate(sorted(P)):
  # Merge fixed constant blocks and remove fixed prefix/suffix where possible.
  # Boolean transition relation: if active, color_before=first, color_after=not last;
  # if no visit, color_after=color_before.
  if all(i not in vi for i,xs in S):continue
  prev='false' if far else f'p{idx}_0'
  if not far:setup.append(f'(declare-const {prev} Bool)')
  for k,(i,xs) in enumerate(S):
   if i not in vi:
    assert len(xs)==1
    _,f,l=xs[0]
    if prev in ('true','false'):
     if (prev=='true')!=bool(f):ass('false')
    else:ass(sb(prev,f))
    prev='false' if l else 'true'
    continue
   aft=f'p{idx}_{k+1}';setup.append(f'(declare-const {aft} Bool)')
   names=vi[i];seen=set()
   for j,f,l in xs:
    seen.add(j);v=names[j]
    if prev in ('true','false'):
     if (prev=='true')!=bool(f):ass('(not '+v+')')
    else:ass(f'(=> {v} {sb(prev,f)})')
    ass(f'(=> {v} {sb(aft,not l)})')
   rest=[names[j] for j in range(len(names)) if j not in seen]
   if rest:
    test=rest[0] if len(rest)==1 else '(or '+' '.join(rest)+')'
    ass(f'(=> {test} (= {prev} {aft}))')
   prev=aft
 setup.extend(f'(assert {s})' for s in sorted(clauses))
 return '\n'.join(setup),vars,vi,len(clauses)
def synth(seq,M):
 p=(0,0);d=0;b={};B=set()
 for m in range(M):
  for w,a,g in seq:
   for _ in range(a+g*m):
    for c in w:
     l=c=='L'
     if p in b:
      if b[p]!=l:return None
     elif l:B.add(p)
     b[p]=not l;d=(d+1-2*l)%4;dx,dy=D[d];p=(p[0]+dx,p[1]+dy)
 return sorted(B)
def solve(R,cat,N):
 seq=R['sequence'];opts=build_options(seq,N,R['id']*32771+N,cat)
 P,stats=patterns(seq,opts)
 setup,vars,vi,ncl=encode(P,opts,False)
 cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg);z.Z3_del_config(cfg)
 def run(s):return z.Z3_eval_smtlib2_string(ctx,s.encode()).decode()
 try:
  run(setup);run('(push 1)')
  run('(assert (and '+' '.join(g[0] for g in vi.values())+'))')
  chk=run('(check-sat)').strip()
  assert chk=='sat',('positive control',chk)
  run('(pop 1)')
  run('(assert (or '+' '.join(f'(not {v[0]})' for v in vi.values())+'))')
  hits=[];ncheck=0
  print('BUILD',R['id'],sum(len(x)-1 for x in opts),len(P),ncl,stats,flush=True)
  for it in range(6):
   ans=run('(check-sat)').strip();ncheck+=1
   if ans!='sat':break
   val=run('(get-value ('+' '.join(vars)+'))')
   sel={int(i):int(j) for i,j,v in re.findall(r'\(x(\d+)_(\d+)\s+(true|false)\)',val) if v=='true'}
   assert len(sel)==len(vi)
   new=[[opts[i][sel.get(i,0)],a,b] for i,(w,a,b) in enumerate(seq)]
   changes=[(i,j) for i,j in sel.items() if j]
   M=max(4,min(80,R['M']))
   B=synth(new,M)
   assert B is not None,('finite failure',changes)
   info=bound(0,B,new)
   if info['M']>M:B=synth(new,info['M']);assert B is not None;info=bound(0,B,new)
   hits.append(dict(parent=R['id'],changes=changes,sequence=new,board=B,**info))
   print('HIT',R['id'],len(B),changes,info['M'],flush=True)
   run('(assert (or '+' '.join('(not x%d_%d)'%(i,j) for i,j in sel.items())+'))')
  print('RESULT',R['id'],ans,'hits',len(hits),flush=True)
  return dict(id=R['id'],status=ans,hits=hits,options=sum(len(x)-1 for x in opts),patterns=len(P),clauses=ncl,**stats)
 finally:z.Z3_del_context(ctx)
if __name__=='__main__':
 sh,ns,N,limit=map(int,sys.argv[1:])
 R=json.load(open('loop-verified.json'))
 C=json.load(open(os.environ.get('CORNERS','corner-mutants.json')));C=[x['word'] for x in C]+json.load(open('corners.json'))
 cat=collections.defaultdict(list)
 for w in sorted(set(C)):
  p=pose(w)
  if p is not None:cat[p].append(w)
 # compact first, diversify wall count
 rows=[]
 for k in (4,8,10,12,14,16):
  rows.extend([x for x in R if len(x['sequence'])//2==k][:limit])
 out=[]
 for i,r in enumerate(rows):
  if i%ns!=sh:continue
  try:out.append(solve(r,cat,N))
  except Exception as e:print('ERR',r['id'],repr(e),flush=True);out.append(dict(id=r['id'],error=repr(e)))
  json.dump(out,open(f'comp-{N}-{sh}.json','w'))
