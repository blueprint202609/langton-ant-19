"""Exact port-coordinate closure for a specified list of fixed modules.
Input per module: lanes in geometrical entry rank order, local G=(2,2)
by default; local wall directions W/N/E/S. Automatically rotate whole
modules to match successive tangent directions, and match output ranks to
next entry rank. Generation slip per connector indexed by output rank.
This does not prove word legality or nonadjacent global interference.
"""
import json,itertools,argparse
from pathlib import Path
D={'W':(-4,0),'N':(0,4),'E':(4,0),'S':(0,-4)}
DIR=('W','S','E','N') # CCW sequence
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def mul(k,a):return tuple(k*x for x in a)
def rot(p,k):
 for _ in range(k%4):p=(-p[1],p[0])
 return tuple(p)
def rot_dir(d,k):return DIR[(DIR.index(d)+k)%4]
def normal(p,d):
 dx,dy=D[d]
 return (dy*p[0]-dx*p[1])//4
def factor(p,d):
 v=D[d];i=0 if v[0] else 1;j=1-i
 if p[j] or p[i]%v[i]:raise ValueError(('nonintegral or normal mismatch',p,d))
 return p[i]//v[i]
def loadmod(j,k):
 A=j['lanes'];start=[rot((z['x'],z['y']),k)for z in A]
 end=[rot(z['exit'][:2],k)for z in A]
 di=rot_dir(A[0]['heading'],k);do=rot_dir(A[0]['exit'][2],k)
 assert all(rot_dir(z['heading'],k)==di and rot_dir(z['exit'][2],k)==do for z in A)
 assert all(normal(a,di)>normal(b,di)for a,b in zip(start,start[1:]))
 order=sorted(range(len(A)),key=lambda i:-normal(end[i],do))
 assert all(normal(end[a],do)>normal(end[b],do)for a,b in zip(order,order[1:]))
 q=tuple(end[i]for i in order)
 perm=tuple(order.index(i)for i in range(len(A)))
 return dict(start=start,end=q,di=di,do=do,G=rot(tuple(j.get('G',(2,2))),k),perm=perm,rotation=k)
def rotations(modules,d='W'):
 R=[]
 for j in modules:
  k=(DIR.index(d)-DIR.index(j['lanes'][0]['heading']))%4;M=loadmod(j,k);R.append(M);d=M['do']
 if d!=R[0]['di']:raise ValueError('total direction does not close')
 return R
def connector(A,B,m,margin=0):
 assert A['do']==B['di']
 d=A['do'];v=D[d]
 # T_B - T_A = A.end[0]-B.start[0]-m[0]*G_B + n0*v
 basis=[sub(sub(q,p),mul(k,B['G']))for q,p,k in zip(A['end'],B['start'],m)]
 base=basis[0]
 # n_i = n0 + factor(base-basis_i,d)
 offsets=[factor(sub(base,x),d)for x in basis]
 growth=factor(sub(B['G'],A['G']),d)
 assert growth>=0,('shrinking wall',growth)
 lower=max([margin-offset for offset in offsets]+[0])
 return dict(dir=d,base=base,offsets=offsets,growth=growth,lower=lower)
def chronology(R,slips):
 r=len(R[0]['perm']);out=[]
 for seq in itertools.permutations(range(r)):
  cur=seq;Orders=[]
  for A,m in zip(R,slips):
   Orders.append(cur)
   cur=tuple(A['perm'][i]for i in cur)
   # A traversal from epoch n to n+m must keep lexicographic time
   # order. For a single +1 slip, that output rank must be last.
   if any(x not in (0,1)for x in m)or sum(m)>1:raise ValueError('single +1 slip model only')
   if sum(m):
    j=m.index(1)
    if cur[-1]!=j:break
    cur=(j,)+cur[:-1]
  else:
   if cur==seq:out.append([[j+1 for j in a]for a in Orders])
 return out
def solve_fixed(R,slips,margin=0):
 C=[connector(A,B,m,margin)for A,B,m in zip(R,R[1:]+R[:1],slips)]
 S=(0,0)
 for c in C:S=add(S,add(c['base'],mul(c['lower'],D[c['dir']])))
 if any(x%4 for x in S):raise ValueError(('global translation residue',S))
 # Increase one connector in each needed direction. All four
 # present in the 4L, or 5L1R, outward-turn pattern.
 dx,dy=S
 n=[c['lower']for c in C]
 for x,d in [(dx,'W'if dx>0 else 'E'),(dy,'S'if dy>0 else 'N')]:
  if x:n[next(i for i,c in enumerate(C)if c['dir']==d)]+=abs(x)//4
 T=[(0,0)]
 for q,c in zip(n,C):
  T.append(add(T[-1],add(c['base'],mul(q,D[c['dir']]))))
 assert T[-1]==T[0]
 lengths=[]
 for j,(A,B,m,c,q)in enumerate(zip(R,R[1:]+R[:1],slips,C,n)):
  ns=[q+x for x in c['offsets']];assert min(ns)>=margin;lengths.append(ns)
  for i,l in enumerate(ns):
   assert sub(add(add(T[j+1],B['start'][i]),mul(m[i],B['G'])),add(T[j],A['end'][i]))==mul(l,D[c['dir']])
 return dict(translations=T[:-1],wall_periods=lengths,growth=[c['growth']for c in C],chronologies=chronology(R,slips),connectors=C)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('input');p.add_argument('--margin',type=int,default=0);p.add_argument('--out',default='R5-fixed-port-closure-result.json');a=p.parse_args()
 j=json.load(open(a.input));R=rotations([json.load(open(x))if isinstance(x,str)else x for x in j['modules']]);res=solve_fixed(R,j['slips'],a.margin)
 Path(a.out).write_text(json.dumps(res,indent=1));print('geometric closure',len(R),'modules; chronology',len(res['chronologies']))
