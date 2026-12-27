"""Joint corner routes using a bounded number of visits per cell, not a time horizon."""
import sys,json,collections,re,math,functools,time
from pathlib import Path
import gzip
sys.path.insert(0,str(Path(__file__).resolve().parent/'model'))
from multi_interface import make_system
from cornerlocal import check
from module_search import strips
from z3native import z
D=((0,1),(1,0),(0,-1),(-1,0))
def solve(r,K=3,timeout=5000,pin_words=None):
 setup=['(set-option :timeout '+str(timeout)+')'];n=0;cl=0
 def var(typ='Bool'):
  nonlocal n;n+=1;v='v'+str(n);setup.append(f'(declare-const {v} {typ})');return v
 def ass(s):
  nonlocal cl;cl+=1;setup.append(f'(assert {s})')
 def OR(a):
  return 'false' if not a else a[0] if len(a)==1 else '(or '+' '.join(a)+')'
 def XOR(a):
  return 'false' if not a else a[0] if len(a)==1 else '(xor '+' '.join(a)+')'
 def NOT(a):return f'(not {a})'
 def lit(v,b):return v if b else NOT(v)
 def imply(a,b):ass(f'(=> {a} {b})')
 def atmost(a):
  if len(a)>1:ass('((_ at-most 1) '+' '.join(a)+')')
 # Add the relative parity constraints and eliminate all pinned suffix variables.
 basis={int(v).bit_length()-1:(int(v),c) for v,c in r['basis']}
 def insert(v,c):
  while v:
   k=v.bit_length()-1
   if k not in basis:basis[k]=(v,c);return True
   w,d=basis[k];v^=w;c^=d
  return not c
 for P,Q,C in zip(r['P'],r['Q'],r['cells']):
  x,y=P;classes=[(x%2,y%2),(1-x%2,y%2),(1-x%2,1-y%2),(x%2,1-y%2)]
  j=classes.index((Q[0]%2,Q[1]%2))
  if j%2!=1:return dict(status='parity')
  V=[0]*4
  for a,b,c,v,w in C:V[classes.index((a%2,b%2))]^=int(v)^int(w)
  for k in range(1,4):
   if not insert(V[k]^V[0],int(k<j)^int(0<j)):return dict(status='parity')
 S={i:var() for i in range(r['nvars']) if i not in basis}
 @functools.lru_cache(None)
 def expr(v,c=0):
  v=int(v);ls=[]
  while v:
   k=v.bit_length()-1;v^=1<<k
   if k in basis:
    w,d=basis[k];v^=w^(1<<k);c^=d
   else:ls.append(S[k])
  e=XOR(ls);return NOT(e) if c else e
 paths=[]
 for layer,(P,Q,b,C) in enumerate(zip(r['P'],r['Q'],r['boxes'],r['cells'])):
  P,Q=tuple(P),tuple(Q);lx,hx,ly,hy=b
  V={};start={};end={};incoming=collections.defaultdict(list);allnodes=[]
  width=math.ceil(math.log2(len(C)*K+2))
  typ=f'(_ BitVec {width})'
  for x,y,c,a,z0 in C:
   q=(x,y);start[q]=expr(a,c);end[q]=expr(z0,c)
   for j in range(K):
    node=q+(j,);U,neg,rank=var(),var(),var(typ);V[node]=(U,neg,rank);allnodes.append(node)
    if j>0:
     A,B,R=V[q+(j-1,)];imply(U,A);imply(U,f'(bvult {R} {rank})')
   ass(f'(= (xor {start[q]} {end[q]}) {XOR([V[q+(j,)][0] for j in range(K)])})')
  st=P+(0,);U,neg,rank=V[st];ass(U);ass(NOT(neg));ass(f'(= {rank} (_ bv0 {width}))')
  terminal_rank=var(typ);terminal=[]
  for node in allnodes:
   x,y,j=node;U,neg,rank=V[node];color=start[x,y] if j%2==0 else NOT(start[x,y]);out=[]
   axis=(x+y-P[0]-P[1])%2
   for sign in (0,1):
    d=axis+2*sign
    for c in (0,1):
     hd=(d+1-2*c)%4;u,v=D[hd];q=(x+u,y+v)
     condition=f'(and {U} {lit(neg,sign)} {lit(color,c)})'
     if q==Q and hd==3:
      a=var();imply(a,condition);imply(a,f'(bvult {rank} {terminal_rank})');out.append(a);terminal.append(a)
     if q not in start:continue
     for l in range(K):
      dest=q+(l,)
      if dest==st:continue
      A,B,R=V[dest];a=var()
      imply(a,condition);imply(a,A);imply(a,lit(B,hd//2));imply(a,f'(bvult {rank} {R})')
      incoming[dest].append(a);out.append(a)
   imply(U,OR(out));atmost(out)
  # Active visits are exactly one connected acyclic route to terminal.
  for node in allnodes:
   if node==st:continue
   A=V[node][0];imply(A,OR(incoming[node]));atmost(incoming[node])
  ass(OR(terminal));atmost(terminal)
  if pin_words is not None:
   p=P;d=0;vis=collections.Counter();used={}
   for t,c in enumerate(pin_words[layer]):
    j=vis[p];vis[p]+=1;used[p+(j,)]=(d,t);d=(d+1-2*(c=='L'))%4;u,v=D[d];p=(p[0]+u,p[1]+v)
   assert p==Q and d==3
   for node,(U,neg,rank) in V.items():
    if node not in used:ass(NOT(U))
    else:
     d,t=used[node];ass(U);ass(lit(neg,d//2));ass(f'(= {rank} (_ bv{t} {width}))')
   ass(f'(= {terminal_rank} (_ bv{len(pin_words[layer])} {width}))')
  paths.append(V)
 cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg);z.Z3_del_config(cfg)
 def run(s):return z.Z3_eval_smtlib2_string(ctx,s.encode()).decode()
 try:
  run('\n'.join(setup));res=run('(check-sat-using (then simplify bit-blast sat))').strip()
  out=dict(status=res,vars=n,clauses=cl,K=K)
  if res=='sat':
   val=run('(get-value ('+' '.join(S.values())+'))');truth={v for v,c in re.findall(r'\((v\d+)\s+(true|false)\)',val) if c=='true'};mask=0
   for i,v in S.items():
    if v in truth:mask|=1<<i
   for i,(v,c) in sorted(basis.items()):
    if c^(((v^(1<<i))&mask).bit_count()%2):mask|=1<<i
   rows=[]
   for P,Q,b,C in zip(r['P'],r['Q'],r['boxes'],r['cells']):
    B={(x,y) for x,y,c,v,w in C if c^((int(v)&mask).bit_count()%2)}
    E={(x,y) for x,y,c,v,w in C if c^((int(w)&mask).bit_count()%2)}
    p=tuple(P);d=0;w='';seen=collections.Counter()
    for _ in range(K*len(C)+1):
     if p==tuple(Q) and d==3 and B==E:break
     assert b[0]<=p[0]<=b[1] and b[2]<=p[1]<=b[3]
     seen[p]+=1;assert seen[p]<=K
     c=p in B;B.symmetric_difference_update({p});w+='L' if c else 'R';d=(d+1-2*c)%4;u,v=D[d];p=(p[0]+u,p[1]+v)
    else:raise AssertionError('route extraction')
    rows.append((*P,w))
   assert check(rows);assert strips(rows);out['rows']=rows;out['lengths']=[len(w) for x,y,w in rows]
  return out
 finally:z.Z3_del_context(ctx)
if __name__=='__main__':
 from cornerlocal import walk,wturn
 w=Path('control-word.txt').read_text().strip()
 assert len(w)==303
 p=(0,0);q=wturn(w)[:2];pts=[(x,y) for x,y,j,c in walk(w)]+[p,q]
 b=[min(x for x,y in pts),max(x for x,y in pts),min(y for x,y in pts),max(y for x,y in pts)]
 r=make_system([p],[q],[b]);assert r
 o=solve(dict(P=[p],Q=[q],boxes=[b],**r),5,30000,[w])
 print(o)
 assert o['status']=='sat' and o['rows'][0][2]==w
