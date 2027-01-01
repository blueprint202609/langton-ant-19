import json,sys
from pathlib import Path
def read(path):
 with open(path)as f:
  _,n=f.readline().split();n=int(n)
  def row():
   a=list(map(int,f.readline().split()));assert a[0]==len(a)-1;return a[1:]
  sky=[set(row())for _ in range(4)];finish=set(row());R=[];G=[]
  for i in range(n):R.append(int(f.readline()));G.append([row()for _ in range(4)])
  assert all(R[j]==(R[i]-1)%4 for i,A in enumerate(G)for S in A for j in S)
 return sky,finish,G
def accepts(M,sky,finish,G):
 if not M:return bool(sky[0]&finish)
 hi=max(u for u,r in M);lo=min(u for u,r in M);S=sky[hi%4]
 for u in range(hi,lo-1,-1):
  c=int((u,0)in M)+2*int((u,1)in M);S={j for i in S for j in G[i][c]}
  if not S:return False
 return bool(S&finish)
if __name__=='__main__':
 sky,F,G=read('R5-fifth-macro-language.txt')
 M24=set(map(tuple,json.load(open('R5-fourth-trails-21.json'))['trails'][0]['output']))
 M32=set(map(tuple,json.load(open('R5-fourth-trails-11.json'))['trails'][0]['output']))
 B=M32-M24
 for k,M,want in [('white',set(),True),('high8',B,True),('base24',M24,False),('32',M32,False)]:
  x=accepts(M,sky,F,G);print(k,x,want);assert x==want
 T=json.load(open('R5-fourth-charge-targets.json'))['phase_targets']
 n=0
 for p,L in T.items():
  for v in L:
   assert accepts(set(map(tuple,v['output'])),sky,F,G);n+=1
 print('All inverse target controls PASS',n)
