from splice import ev,legal,splits
from collections import defaultdict,Counter

def coupling(rows):
 E=defaultdict(list)
 for i,row in enumerate(rows):
  for k,v in ev(row).items(): E[k].extend((y,i,x,j,c)for y,x,j,c in v)
 edges=set();multiplicity=0
 for v in E.values():
  v=sorted(v)
  assert all(e[-1]=='RL'[j%2] for j,e in enumerate(v))
  for r,l in zip(v[::2],v[1::2]):
   if r[1]!=l[1]:edges.add(tuple(sorted((r[1],l[1]))));multiplicity+=1
 p=list(range(len(rows)))
 def root(i):
  while p[i]!=i:i=p[i]
  return i
 for i,j in edges:p[root(i)]=root(j)
 return len({root(i)for i in range(len(rows))}),len(edges),multiplicity
C=Counter()
for line in open('seeds.txt'):
 t=line.split();r=tuple((t[i],int(t[i+1]),int(t[i+2]))for i in range(0,len(t),3));assert legal(r)
 c,e,m=coupling(r);assert (c==1)==(splits(r)==0);C[c,e]+=1
print('checked',sum(C.values()),'component/edge counts',sorted(C.items()))
