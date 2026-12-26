"""Runs the reduction of Reduction.lean on words, without Lean:
circuit word -> board word -> board -> ant.  The colour of every cell comes from the formula that Cells.lean
proves (`compile_cell`, `pic_at`): no walk of the ant, no recursion over the gates.  The tables are read
from the .lean files.  Usage: python3 checks/check_words.py"""
import os,random,re
here=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def table(f,name): return int(re.search(r'(?m)^(?:def |  \| )'+name+r'\s*(?:: Nat :=|=>)\s*(0x[0-9a-f]+)',open(os.path.join(here,f),encoding='utf8').read())[1],16)
X2=table('Exterior.lean','X2');codeE,codeW=table('Box.lean','codeE'),table('Box.lean','codeW')
box={b:table('Box.lean',b) for b in ('copyE','andE','copyW','writeW')}

# words (Words.lean, Reduction.lean)
def un(n): return [1]*n+[0]
def bit(w,i): return i<len(w) and w[i]==1
def ones(w,p):
    n=0
    while bit(w,p+n): n+=1
    return n
def circuit_of(w):
    m=ones(w,0);g=ones(w,m+1)+1;x=m+g+1
    return m,[[i for i in range(m+q) if bit(w,x+m+q*(m+g)+i)] for q in range(g)],[bit(w,x+i) for i in range(m)]
def circuit_word(m,gates,x):
    g=len(gates)
    return un(m)+un(g-1)+[int(b) for b in x]+[int(i in q) for q in gates for i in range(m+g)]
def value(m,gates,x):
    v=list(x)
    for q in gates: v.append(not all(v[i] for i in q))
    return v[-1]
def board_of(v):
    r=ones(v,0);p=ones(v,r+1);q=ones(v,r+p+2);s=r+p+q+3;n=2*r+1
    B={(i//n-r,i%n-r) for i in range(n*n) if bit(v,s+2+i)}
    d=1 if bit(v,s+1) else -1
    return B,p-r,q-r,(d,0) if bit(v,s) else (0,d)

# one cell (Cells.lean)
def far(r,x,y): return x<-r or r<x or y<-r or r<y
def bd(N,a,c): return -64<=a<64 and -64<=c<64 and N>>((c+64)*128+a+64)&1==1
def squeeze(lo,hi,j,v):
    if v<lo: return v+4*j if v+4*j<lo else v+4*((lo+3-v)//4)
    if v<hi: return v
    return v-4*j if hi<=v-4*j else v-4*((v-hi)//4+1)
def wire(r,a,p,q,h,x,y):
    u,v=x-(a-1),y-(1-h)
    return ((p-1<=x<=p and 3-h<=y<=q and not(x==p-1 and y==q)) or (p<=x<=a-2 and 2-h<=y<=3-h)
      or (0<=u<h and 0<=v<h and (v!=3 or 1<=u) and not(y==0 and x in(a,a+1)))
      or (x==a-1+h and y in(-1,-2)) or (a+h<=x<=r-1 and y in(-2,-3)) or (x in(r-1,r) and -r<=y<=-3)
      or (x==a-1+h and -6<=y<=-3) or (x==a+h and y in(-4,-5)) or (-r+1<=x<=a-2+h and y in(-6,-7))
      or (x in(-r,-r+1) and -r<=y<=-7))
def black(r,a,p,q,h,x,y):
    return ((x==p and y==q) or (x==p-1 and 3-h<=y<=q-1) or (y==2-h and p<=x<=a-2)
      or (x-(a-1),y-(1-h)) in((0,1),(3,2)) or (x==a-1+h and y==-2) or (y==-3 and a+h<=x<=r-1)
      or (x==r-1 and -r+1<=y<=-3) or (x==r and y==-r) or (x==a-1+h and y in(-4,-5))
      or (y==-6 and -r+1<=x<=a-2+h) or (x==-r and -r+1<=y<=-7))
def col(x): return max((x-1)//18,0)
def tb(code,x,y): return code>>(max(x,0)+32*max(y,0))&1==1
def band(N,k,g,x,y):
    if x<=0: return tb(codeW,x+2,y-27)
    if 18*N+1<=x: return tb(codeE,x-18*N,y)
    if y<17: return tb(box['writeW' if col(x)==k else 'copyW'],(x-1)%18+1,y+1)
    return tb(box['andE' if col(x) in g else 'copyE'],(x-1)%18+1,y-16)
def cell(m,gates,x,a,c):
    G=len(gates);N=m+G;j=5*N+9*G+3;r=28+4*j;o=18*N-9
    if far(r,a,c): return bd(X2,squeeze(-19,18,j,a),squeeze(-13,19,j,c))
    if wire(r,o,0,5,4,a,c): return black(r,o,0,5,4,a,c) or (a==0 and c==5)
    if c==0 and a in(o,o+1): return False
    if c==34*G and 1<=a<=18*N and (a-1)%18 in(8,9): return not(col(a)<m and x[col(a)])
    t=max(((c-1) if 1<=a else (c-28))//34,0)
    if t<G and (34*t+1<=c<=34*t+34 if 1<=a else 34*t+28<=c<=34*t+39): return band(N,m+G-1-t,gates[G-1-t],a,c-(34*t+1))
    return False
def reduce(w):
    m,gates,x=circuit_of(w);G=len(gates);j=5*(m+G)+9*G+3;r=4*j+37;n=2*r+1
    return un(r)+un(r)+un(34*G+5+r)+[1,0]+[int(cell(m,gates,x,a-r,c-r)) for a in range(n) for c in range(n)]

# the ant, as in check_board.py
C12=[(-2,1),(1,9),(1,11),(2,-11),(2,-3),(2,0),(2,11),(3,-10),(4,10),(9,-2),(9,4),(11,-1)]
D=[(0,1),(1,0),(0,-1),(-1,0)] # N E S W
HW='LRLRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRL'
def run(B,x,y,h,n,stop=None):
    w=[]
    for i in range(n):
        if stop and stop(x,y): break
        b=(x,y) in B
        if b: B.discard((x,y));h=(h+3)%4
        else: B.add((x,y));h=(h+1)%4
        x+=D[h][0];y+=D[h][1];w.append('RL'[b])
    return x,y,h,''.join(w)
memo={}
def cut(j):
    if j not in memo:
        B=set(C12);x,y,h,_=run(B,0,0,0,256*j*j+4696*j+20933);r=28+4*j
        assert (x,y,h)==(-r-1,-r,3)
        E={c for c in B if max(map(abs,c))>r}
        memo[j]=(E,run(B,x,y,h,20000)[3])
    return memo[j]
def check(name,w,want=None):
    m,gates,x=circuit_of(w);G=len(gates);j=5*(m+G)+9*G+3;r=28+4*j;v=value(m,gates,x)
    assert want is None or v==want
    b=reduce(w);B,px,py,d=board_of(b)
    assert (px,py,d)==(0,34*G+5,(-1,0))
    E,tail=cut(j)
    assert {c for c in B if max(map(abs,c))>r}==E   # the exterior is the 12-cell spiral
    X,Y,h,s=run(B,px,py,D.index(d),10**7,lambda x,y:max(abs(x),abs(y))>r)
    assert (X,Y,h)==((r+1,-r,1) if v else (-r-1,-r,3)),(name,X,Y,h)
    t=run(B,X,Y,h,20000)[3]
    assert (t[1:]==(HW*200)[:19999]) if v else t==tail
    print(name,'word of',len(w),'bits ->',len(b),'bits: value',int(v),'after',len(s),'steps','highway' if v else 'spiral',flush=True)
if __name__=='__main__':
    for name,m,gates,f in [('nand',2,[[0,1]],lambda x:not(x[0] and x[1])),
        ('xor',2,[[0,1],[0,2],[1,2],[3,4]],lambda x:x[0]!=x[1]),
        ('maj',3,[[0,1],[1,2],[0,2],[3,4,5]],lambda x:sum(x)>=2)]:
        for k in range(2**m):
            x=[bool(k>>i&1) for i in range(m)];w=circuit_word(m,gates,x)
            assert circuit_of(w)==(m,gates,x)
            check(name,w,f(x))
    check('empty',[])
    random.seed(1)
    for i in range(12): # any word is a circuit, also when bits are missing
        m,g=random.randrange(4),random.randrange(1,4)
        w=un(m)+un(g-1)+[random.randrange(2) for _ in range(random.randrange(m+g*(m+g)+3))]
        check('random',w)
