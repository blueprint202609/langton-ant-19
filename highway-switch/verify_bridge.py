"""Integer-only verification of shared exterior and two register-to-tail adapters.
See PROOF.md for the all-time argument and reduction.  This script is not part of the Lean proof.
"""
from pathlib import Path
import re, json, hashlib
from collections import Counter
HERE=Path(__file__).resolve().parent
SRC=HERE.parent/'Langton19.lean'
S=SRC.read_text()
assert hashlib.sha256(SRC.read_bytes()).hexdigest()=='7dd75e1d8f744b92aeea8d4e9b5bdb20575aa481fbe9872bfa000d6cbe304967'
C=[tuple(map(int,p)) for p in re.findall(r'\((-?\d+), (-?\d+)\)',S.split('def cells :')[1].split('/-- The ant starts')[0])]
W={k:''.join(re.findall(r'\b[LR]\b',w)) for k,w in re.findall(r'def (V|w\d+) : List Bool :=\s*\[(.*?)\]',S,re.S)}
V=W['V'];assert len(V)==32
segs=[(int(a),'' if w=='[]' else W[w],*map(int,(x,y,hx,hy,sx,sy))) for a,w,x,y,hx,hy,sx,sy in re.findall(r'⟨(\d+), (w\d+|\[\]), (-?\d+), (-?\d+), (-?\d+), (-?\d+), (-?\d+), (-?\d+)⟩',S.split('def segs :')[1].split('def reps')[0])]
assert len(segs)==16
D={'N':(0,1),'E':(1,0),'S':(0,-1),'W':(-1,0)}
def turn(dx,dy,c):return (-dy,dx) if c=='L' else (dy,-dx)
def ev(w,x,y,dx,dy):
    a=[]
    for c in w:
        a.append((x,y,dx,dy,c));dx,dy=turn(dx,dy,c);x+=dx;y+=dy
    return a
base=[]
for a,w,x,y,hx,hy,sx,sy in segs:
    ux,uy=-4*hy,4*hx
    base.append((a,w,sx,sy,ux,uy,ev(V,x,y,hx,hy),ev(w,x+a*ux,y+a*uy,hx,hy)))
def out(e,ax,ay,b):
    x,y,*_=e
    return any(v>=b and z>=4 for v,z in [(x,ax),(-x,-ax),(y,ay),(-y,-ay)])
def strip(e,sx,sy,ux,uy,b):
    x,y,*_=e
    return (ux==0 and out((x,0),sx,0,b)) or (uy==0 and out((0,y),0,sy,b))
for i,(a,w,sx,sy,ux,uy,v,c) in enumerate(base):
    for e in v:
        assert strip(e,sx,sy,ux,uy,28)
        assert e[0]+max(0,ux*(a-1))<=38 and sx+max(ux,0)<=4
    for e in c:
        assert out(e,sx+ux,sy+uy,28)
        assert e[0]<=38 and sx+ux<=4
a,w,sx,sy,ux,uy,v,c=base[14]
assert all(out(e,sx+ux,sy+uy,32) for e in c[204:])
a,w,sx,sy,ux,uy,v,c=base[15]
assert all(strip(e,sx,sy,ux,uy,33) for e in v)
assert all(out(e,sx+ux,sy+uy,33) for e in c)
# NE quadrant at the cut: k=m-2 or m-1, symbolic reindexing of V from maximal endpoint.
ne=[]
for d in (2,1):
    m=4;k=m-d;r=27+4*m
    for i,(a,w,sx,sy,ux,uy,v,c) in enumerate(base):
        if d==1 and i==15:continue
        f=int(ux>0 or uy>0);j=f*(a+k-1)
        assert sx+f*ux-4<=0 and sy+f*uy-4<=0
        for x,y,*_ in v:
            assert not (x+k*sx+j*ux-r>=0 and y+k*sy+j*uy-r>=1)
        zx,zy=sx+ux-4,sy+uy-4;assert zx<=0 and zy<=0
        for l,(x,y,*_) in enumerate(c):
            if d==1 and i==14 and l>=204:break
            x=x+k*(sx+ux)-r;y=y+k*(sy+uy)-r
            if x>=0 and y>=1:
                assert zx==zy==0;ne.append((d,i,l,x,y))
corner={p for p,c in Counter((x,y) for _,_,_,x,y in ne).items() if c%2}
assert len(ne)==72 and len(corner)==16
class State:
    def __init__(self,B,p):self.B=set(B);self.x,self.y,self.dx,self.dy=p
    def pose(self):return (self.x,self.y,self.dx,self.dy)
    def step(self):
        p=(self.x,self.y);c='L' if p in self.B else 'R';self.B.symmetric_difference_update({p})
        self.dx,self.dy=turn(self.dx,self.dy,c);self.x+=self.dx;self.y+=self.dy;return c
    def run(self,n):return ''.join(self.step() for _ in range(n))
def raycert(B,p):
    s=State(B,p);q=[];w=''
    for _ in range(104):q.append(s.pose()[:2]);w+=s.step()
    dx,dy=s.x-p[0],s.y-p[1];assert (s.dx,s.dy)==p[2:] and abs(dx)==abs(dy)==2
    diff=set(B)^{(x-dx,y-dy) for x,y in s.B}
    for x,y in diff:
        for u,v in q:
            assert not ((x-u)%dx==0 and (x-u)//dx>=0 and y-v==((x-u)//dx)*dy)
    return w,(dx,dy),q,len(diff)
word,dd,reads,diff=raycert(corner,(0,1,0,1))
assert dd==(2,2) and diff==12 and min(x for x,y in reads)==0 and min(y for x,y in reads)==1
blank=State(set(),(0,0,0,1));blank.run(9977)
bw,_,_,_=raycert(blank.B,blank.pose())
assert word in bw+bw
prefix=State(C,(-4,-5,0,1));mx=max(x for x,y in C)
for _ in range(18745):mx=max(mx,prefix.x);prefix.step()
assert mx==34 and prefix.pose()==(33,1,1,0)
# Decoder R=white pair, L=black pair. Top row contains two interface cells.
A4=dict(size=4,black=[(0,1),(3,2)],steps=(20,32),outs=((4,2,1,0),(4,0,1,0)))
A5=dict(size=5,black=[(3,0),(4,0),(2,1),(0,2),(1,2),(2,2),(3,2),(1,3),(2,3),(0,4)],steps=(14,22),outs=((5,3,1,0),(5,1,1,0)))
for A in (A4,A5):
    h=A['size'];used=set()
    for b in (0,1):
        s=State(set(A['black'])|({(1,h-1),(2,h-1)} if b else set()),(0,2,1,0))
        for _ in range(A['steps'][b]):
            x,y=s.pose()[:2];assert 0<=x<h and 0<=y<h;used.add((x,y));s.step()
        assert s.pose()==A['outs'][b]
    A['reads']=used
def path(p,moves,marks,used):
    x,y,dx,dy=p
    for d in moves:
        u,v=D[d];cross=dx*v-dy*u;assert abs(cross)==1 and (x,y) not in used
        used.add((x,y))
        if cross==1:marks.add((x,y))
        x+=u;y+=v;dx,dy=u,v
    return x,y,dx,dy
def router(r,a,X,Y):
    # output pair (a,0),(a+1,0); West-facing circuit exit (X,Y)
    assert (X+Y)%2==0 and X<=a-5 and Y>=3 and r>=max(abs(X)+4,abs(a)+12,abs(Y)+4)
    A=A4 if a%2==0 else A5;h=A['size'];x0=a-1;y0=1-h
    entry=(x0,y0+2,1,0);upper=(x0+h,-1,1,0);lower=(x0+h,-3,1,0)
    xx,yy=X,Y;move=''
    if (yy-1-entry[1])%2:move='SW';xx-=1;yy-=1
    move+='S';yy-=1;move+='WSES'*((yy-entry[1])//2)+'E';xx+=1;move+='SENE'*((entry[0]-xx)//2)
    marks=set();used=set()
    assert path((X,Y,-1,0),move,marks,used)==entry
    local={(x+x0,y+y0) for x,y in A['reads']};assert not used&local;used|=local
    marks|={(x+x0,y+y0) for x,y in A['black']}
    rm='SENE'*((r-upper[0])//2)+'N'+'WNEN'*((r+1-(upper[1]+1))//2)
    lm='SENE'*((r-2-lower[0])//2)+'S'+'ESWS'*((lower[1]-1-(-r-1))//2)
    assert path(upper,rm,marks,used)==(r,r+1,0,1)
    assert path(lower,lm,marks,used)==(r-2,-r-1,0,-1)
    assert all(max(abs(x),abs(y))<=r for x,y in used)
    return A,marks,move,rm,lm,entry,upper,lower
def cut(m):
    r=27+4*m;j=m-1
    T=18745+4744*j+256*j*(j-1)+4397+480*j
    s=State(C,(-4,-5,0,1));s.run(T)
    assert s.pose()==(r-2,-r-1,0,-1)
    return T,{(x,y) for x,y in s.B if max(abs(x),abs(y))>r}
def tests():
    receipts=[]
    for m in (4,5,8):
        r=27+4*m;T,B=cut(m);j=m-1
        for a in (-6,-5):
            A,marks,em,rm,lm,entry,upper,lower=router(r,a,-17,7)
            for b in (0,1):
                s=State(B|marks|({(a,0),(a+1,0)} if b else set()),(-17,7,-1,0))
                s.run(len(em));assert s.pose()==entry
                s.run(A['steps'][b]);assert s.pose()==(lower if b else upper)
                s.run(len(lm if b else rm))
                if b:
                    tail=base[14][1][204:]+V*(base[15][0]+j)+base[15][1]
                    assert s.run(len(tail))==tail
                    for k in range(m,m+10):
                        w=''.join(V*(a+k)+w for a,w,*_ in segs);assert s.run(len(w))==w
                else:
                    assert s.run(1040)==word*10
            receipts.append(dict(m=m,r=r,cut=T,register_x=a,adapter=A['size'],entry=len(em),upper=len(rm),lower=len(lm)))
    return receipts
# Additional universal router sanity checks for various circuit bounds/parities.
for r in (43,55,99):
 for a in range(-10,11):
  for X in range(a-10,a-4):
   for Y in range(3,11):
    if (X+Y)%2==0:router(r,a,X,Y)
out=dict(affine_checks=True,corner=sorted(corner),corner_reads=len(ne),prefix_max_x=mx,highway_word=word,ray_difference_points=diff,two_adapters=True,tests=tests())
print(json.dumps(out,indent=2))
(HERE/'receipt.json').write_text(json.dumps(out,indent=2)+'\n')
