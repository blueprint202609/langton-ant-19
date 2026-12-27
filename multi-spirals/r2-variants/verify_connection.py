#!/usr/bin/env python3
"""Exact independent integer checker. Each directory contains a finite folding certificate."""
from pathlib import Path
import sys
S=Path(sys.argv[1])
lines=(S/'config.txt').read_text().splitlines()
K,l,h,L,H,initial,n=map(int,lines[0].split())
seq=[(w,int(a),int(b)) for w,a,b in (s.split() for s in lines[1:])]
assert len(seq)==n==16 and h-l==H-L==4
D=((0,1),(1,0),(0,-1),(-1,0))
def word(k):return ''.join(w*(a+b*k) for w,a,b in seq)
def load(fn):
 A=[tuple(map(int,s.split())) for s in (S/fn).read_text().splitlines()]
 assert len(A)==len(set(A));return set(A)
def advance(p,c):
 x,y,d=p;d=(d+1-2*(c=='L'))%4;u,v=D[d];return x+u,y+v,d
def play(B,p,w):
 R=set()
 for c in w:
  z=p[:2];assert (z in B)==(c=='L'),(p,c)
  R.add(z);B.symmetric_difference_update({z});p=advance(p,c)
 return p,R
def fold(q):
 def f(x,a,b):return x+4 if x<a else x-4 if x>=b else x
 return f(q[0],l,h),f(q[1],L,H)
def low(a,b,x,d):return (d==-4 and x<a+4) or (d==0 and a+4<=x<b) or (d==4 and b<=x)
def high(a,b,x,d):return (d==4 and b-4<=x) or (d==0 and a<=x<b-4) or (d==-4 and x<a)
def axis(a,b,x,g,u,v,k):
 if u==0:return low(a,b,x,g) and high(a,b,x,g)
 if u==4:return low(a,b,x,g) and high(a,b,x+4*(v-1),g+4*k)
 if u==-4:return low(a,b,x-4*(v-1),g-4*k) and high(a,b,x,g)
 return False
B=load('original-board.txt');assert len(B)==initial
p=(0,0,0);parts=[]
for j in range(K):
 w=word(j);p,_=play(B,p,w);parts.append(w);assert p==(-2*(j+1),2*(j+1),0)
corner=seq[0][0];p0,_=play(B,p,corner);parts.append(corner);prefix=''.join(parts);B0=B.copy()
base=word(K)[len(corner):]+word(K+1)+corner;p,R=play(B,p0,base);assert p==(p0[0]-4,p0[1]+4,p0[2])
pre={(x+i,y+j) for x,y in B0 for i in (-4,0,4) for j in (-4,0,4) if fold((x+i,y+j))==(x,y)}
delta=B^pre;safe=set();todo=list(delta)
while todo:
 q=fold(todo.pop())
 if q in safe:continue
 assert q not in R
 safe.add(q);todo.append(q)
blocks=[(w,a+b*k,2*b) for k in (K,K+1) for w,a,b in seq];blocks=blocks[1:]+blocks[:1];q=p0;gx,gy=-4,4;rows=0
for w,a,b in blocks:
 assert a>=1
 start=q;pts=[]
 for c in w:pts.append(q[:2]);q=advance(q,c)
 u,v=q[0]-start[0],q[1]-start[1]
 if b:assert start[2]==q[2] and (abs(u),abs(v)) in ((4,0),(0,4))
 else:assert a==1
 for x,y in pts:assert axis(l,h,x,gx,u if b else 0,a,b) and axis(L,H,y,gy,v if b else 0,a,b);rows+=1
 q=q[0]+(a-1)*u,q[1]+(a-1)*v,q[2];gx+=b*u;gy+=b*v
assert q==p and (gx,gy)==(-4,4)
print('FOLD PASS',initial,'prefix',len(prefix),'base',len(base),'rows',rows,'delta',len(delta),'safe',len(safe))
if not (S/'reverse-witness.txt').exists():sys.exit(0)
lines=(S/'reverse-witness.txt').read_text().splitlines()
phase,back,x,y,d,count=map(int,lines[0].split());rev=lines[1];assert len(rev)==back and 0<=phase<=len(prefix)
def rot(q,k):
 a,b=q
 for _ in range(k):a,b=b,-a
 return a,b
def norm(q):return rot((q[0]-x,q[1]-y),(-d)%4)
def denorm(q):
 a,b=rot(q,d);return a+x,b+y
B={norm(tuple(map(int,z.split()))) for z in lines[2:]};assert len(B)==count==len(lines)-2 and B==load('reduced-board.txt')
r,_=play(B,(0,0,0),rev[::-1])
t=(0,0,0)
for c in prefix[:phase]:t=advance(t,c)
assert r==(*norm(t[:2]),(t[2]-d)%4)
r,_=play(B,r,prefix[phase:]);assert r==(*norm(p0[:2]),(p0[2]-d)%4)
diff=B^{norm(q) for q in B0}
for z in diff:
 q=denorm(z);seen=set()
 while q not in seen:
  assert q not in R;seen.add(q);q=fold(q)
print('REDUCED PASS',count,'bridge',back+len(prefix)-phase,'permanently unread differences',len(diff))
