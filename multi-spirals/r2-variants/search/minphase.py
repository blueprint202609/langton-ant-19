from pathlib import Path
import json
D=((0,1),(1,0),(0,-1),(-1,0))
W=dict(s.split() for s in Path('words.txt').read_text().splitlines() if s.strip())
V,O,F,T,J,K=(W[k] for k in 'VOFTJK')
C=[O+V*33+J+F+T*9,F+T*13,F+T*13,F+T*13,F+T*10+K+V*2+O,O,O,O]
A=[1,17,24,1,33,59,66,43]
def word(n):return ''.join(w+V*(a+n) for w,a in zip(C,A))
tail=json.load(open('prefix-state.json'));R=set(map(tuple,tail['V']));f=tail['fold']
def fold(z):
 x,y=z
 def g(v,lo,hi):return v+4 if v<lo else v-4 if v>=hi else v
 return g(x,*f[:2]),g(y,*f[2:])
def future(z):
 while True:
  if z in R:return True
  q=fold(z)
  if q==z:return False
  z=q
w=''.join(word(n) for n in range(25))+C[0]
B=set(tuple(map(int,s.split())) for s in Path('board.txt').read_text().splitlines())
trace=[];last={}
x=y=d=0
for t,c in enumerate(w):
 p=x,y
 assert (p in B)==(c=='L')
 last[p]=t;trace.append((x,y,d))
 B.symmetric_difference_update({p});d=(d+1-2*(c=='L'))%4;u,v=D[d];x+=u;y+=v
B=set(tuple(map(int,s.split())) for s in Path('board.txt').read_text().splitlines())
support=set(last)
unused={z for z in B if z not in last and not future(z)}
B-=unused
print('initial minimal',len(B),'removed unread',len(unused),flush=True)
tail_needed={z for z in last if future(z)}
print('finite-read coords',len(last),'tail overlap',len(tail_needed),flush=True)
best=len(B);besttime=0;bestB=B.copy();bestpose=(0,0,0);snapshots=[]
for t,c in enumerate(w):
 x,y,d=trace[t];p=(x,y)
 assert (p in B)==(c=='L')
 B.symmetric_difference_update({p})
 if last[p]==t and p not in tail_needed:B.discard(p)
 if len(B)<best:
  best=len(B);besttime=t+1;bestB=B.copy();u,v=D[(d+1-2*(c=='L'))%4];bestpose=x+u,y+v,(d+1-2*(c=='L'))%4
  if best%25==0:print('new phase',besttime,best,bestpose,flush=True)
 if t+1==len(word(0)):print('after first pair',len(B),flush=True)
print('BEST',besttime,best,bestpose,flush=True)
json.dump(dict(t=besttime,pose=bestpose,board=sorted(bestB)),open('best-phase.json','w'))
# Last visit times and fold-base read set suffice to decide support for every possible phase.
with open('support.txt','w') as o:
 print(*f,len(R),len(last),file=o)
 for x,y in R:print(x,y,file=o)
 for (x,y),t in last.items():print(x,y,t,file=o)
with open('best-phase.txt','w') as o:
 print(besttime,*bestpose,len(bestB),file=o)
 for x,y in bestB:print(x,y,file=o)
