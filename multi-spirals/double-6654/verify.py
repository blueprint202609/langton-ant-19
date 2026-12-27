from pathlib import Path
import json
from collections import defaultdict
import argparse
parser=argparse.ArgumentParser()
parser.add_argument('--emit',action='store_true')
args=parser.parse_args()
assert __debug__
W=dict(line.split() for line in Path('words.txt').read_text().splitlines() if line.strip())
Vw,O,F,T,J,Kw=(W[k] for k in 'VOFTJK')
assert Vw=="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
corners=[O+Vw*33+J+F+T*9,F+T*13,F+T*13,F+T*13,F+T*10+Kw+Vw*2+O,O,O,O]
counts=[1,17,24,1,33,59,66,43]
data={'sequence':[v for w,a in zip(corners,counts) for v in ((w,1,0),(Vw,a,1))]}
rows=[tuple(map(int,l.split())) for l in Path('board.txt').read_text().splitlines() if l.strip()]
Bset=set(rows)
assert len(rows)==len(Bset)==6654
D=((0,1),(1,0),(0,-1),(-1,0))
K=25; f=(-5,-1,-200,-196)
def fold1(lo,hi,v):return v+4 if v<lo else v-4 if v>=hi else v
def fold(z):return fold1(f[0],f[1],z[0]),fold1(f[2],f[3],z[1])
def preim(z):return {(z[0]+a,z[1]+b) for a in [-4,0,4] for b in [-4,0,4] if fold((z[0]+a,z[1]+b))==z}
def word(k):return ''.join(w*(a+b*k) for w,a,b in data['sequence'])
def play(B,x,y,d,w):
 R=set()
 for i,c in enumerate(w):
  p=x,y;b=p in B
  assert b==(c=='L'),(i,p,c,b)
  B.symmetric_difference_update({p})
  R.add(p);d=(d+(1 if c=='R' else -1))%4;dx,dy=D[d];x+=dx;y+=dy
 return x,y,d,R
B=Bset.copy();x=y=d=0;t=0
for k in range(K):
 w=word(k); x,y,d,R=play(B,x,y,d,w);t+=len(w)
 assert (x,y,d)==(-2*(k+1),2*(k+1),0)
corner=data['sequence'][0][0]
x,y,d,_=play(B,x,y,d,corner);t+=len(corner)
pos0=(x,y,d)
print('prefix',K,'pairs + corner0',t,'steps',len(B),'black','pose',pos0);B0=B.copy()
w=word(K)[len(corner):]+word(K+1)+corner
base_word=w
x,y,d,R=play(B,x,y,d,w)
assert (x,y,d)==(pos0[0]-4,pos0[1]+4,pos0[2])
P=set().union(*(preim(z) for z in B0))
delta=B^P
print('base group',(K,K+1),len(w),'steps',len(R),'visited',len(delta),'delta')
safe=set();todo=list(delta)
while todo:
 q=fold(todo.pop())
 if q in safe:continue
 assert q not in R,('BAD',q)
 safe.add(q);todo.append(q)
assert len(safe)==23504
print('protected closure',len(safe))
print('all differences permanently untouched')
# Geometry checks, independent direct trace and affine bounds of each letter family.
def low(lo,hi,x,d):
 return (d==-4 and x<lo+4) or (d==0 and lo+4<=x<hi) or (d==4 and hi<=x)
def high(lo,hi,x,d):
 return (d==4 and hi-4<=x) or (d==0 and lo<=x<hi-4) or (d==-4 and x<lo)
def axis(lo,hi,l,g,u,a,k):
 return ((u==0 and low(lo,hi,l,g) and high(lo,hi,l,g))
  or (u==4 and low(lo,hi,l,g) and high(lo,hi,l+4*(a-1),g+4*k))
  or (u==-4 and low(lo,hi,l-4*(a-1),g-4*k) and high(lo,hi,l,g)))
seq=[(w,a+b*k,2*b) for k in [K,K+1] for w,a,b in data['sequence']]
seq=seq[1:]+[seq[0]]
x,y,d=pos0;gx,gy=-4,4;num=0
for w,a,b in seq:
 assert a>=1
 if b==0:w=w*a;a=1
 X,Y,hd=x,y,d;pts=[]
 for c in w:
  pts.append((x,y));d=(d+(1 if c=='R' else -1))%4;dx,dy=D[d];x+=dx;y+=dy
 dx,dy=x-X,y-Y
 if b:assert d==hd and (abs(dx),abs(dy)) in [(4,0),(0,4)]
 for i,j in pts:
  assert axis(f[0],f[1],i,gx,dx if b else 0,a,b),(i,j,gx,dx,a,b)
  assert axis(f[2],f[3],j,gy,dy if b else 0,a,b),(i,j,gy,dy,a,b)
  num+=1
 x+=(a-1)*dx;y+=(a-1)*dy;gx+=b*dx;gy+=b*dy
assert (x,y,d,gx,gy)==(pos0[0]-4,pos0[1]+4,pos0[2],-4,4)
assert (t,len(base_word),len(delta),len(R),num)==(559499,51440,3906,20210,23280)
print('geometry PASS',num,'letter families; band',f)
print('TOTAL finite replay',t+len(base_word))
if args.emit: Path('prefix-state.json').write_text(json.dumps({'B0':sorted(B0),'B1':sorted(B),'V':sorted(R),'delta':sorted(delta),'k':K,'fold':f,'pose':pos0,'prefix_steps':t,'word_len':len(base_word),'seq':seq}))
