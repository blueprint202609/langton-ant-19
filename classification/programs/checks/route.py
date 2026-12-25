# Independent test of the general routing of PROOF.md section 3 (own code).
import random,itertools
D={'N':(0,1),'E':(1,0),'S':(0,-1),'W':(-1,0)}
right={'N':'E','E':'S','S':'W','W':'N'}; left={v:k for k,v in right.items()}
DEC={4:[(0,1),(3,2)],5:[(3,0),(4,0),(2,1),(0,2),(1,2),(2,2),(3,2),(1,3),(2,3),(0,4)]}
def lay(cells,pos,h,moves):
    x,y=pos
    for m in moves:
        if m==right[h]: c=0
        elif m==left[h]: c=1
        else: raise Exception('not a turn')
        if (x,y) in cells: raise Exception('path meets itself %s'%((x,y),))
        cells[(x,y)]=c
        x+=D[m][0]; y+=D[m][1]; h=m
    return (x,y),h
def test(X,Y,a,r,bit):   # bit True = register R (white) -> highway exit
    h=4 if a%2==0 else 5
    ex,ey=a-1,3-h
    cells={}
    p,hd=(X,Y),'W'
    if (Y-1-ey)%2: p,hd=lay(cells,p,hd,'SW')
    p,hd=lay(cells,p,hd,'S')
    n=(p[1]-ey); assert n>=0 and n%2==0
    p,hd=lay(cells,p,hd,'WSES'*(n//2))
    p,hd=lay(cells,p,hd,'E')
    n=ex-p[0]; assert n>=0 and n%2==0,(n,)
    p,hd=lay(cells,p,hd,'SENE'*(n//2)); assert p==(ex,ey) and hd=='E'
    z=a-1+h
    n=r-z; assert n>=0 and n%2==0
    q,g=lay(cells,(z,-1),'E','SENE'*(n//2)); assert q==(r,-1)
    q,g=lay(cells,q,g,'N'); n=r+1-q[1]; assert n%2==0
    q,g=lay(cells,q,g,'WNEN'*(n//2)); assert q==(r,r+1) and g=='N'
    n=r-2-z; assert n>=0
    q,g=lay(cells,(z,-3),'E','SENE'*(n//2)); assert q==(r-2,-3)
    q,g=lay(cells,q,g,'S'); n=q[1]+r+1; assert n%2==0
    q,g=lay(cells,q,g,'ESWS'*(n//2)); assert q==(r-2,-r-1) and g=='S'
    sq={(a-1+u,1-h+v) for u in range(h) for v in range(h)}
    assert not sq & set(cells),'route enters decoder'
    black={c for c,v in cells.items() if v}|{(a-1+u,1-h+v) for u,v in DEC[h]}
    if not bit: black|={(a,0),(a+1,0)}
    x,y,hd=X,Y,'W'; reads=set(); goal=((r,r+1,'N') if bit else (r-2,-r-1,'S'))
    for t in range(200*(r+10)):
        if (x,y,hd)==goal: break
        assert abs(x)<=r and abs(y)<=r,'left the square'
        reads.add((x,y)); b=(x,y) in black
        hd=(left if b else right)[hd]
        black^={(x,y)}
        x+=D[hd][0]; y+=D[hd][1]
    else: raise Exception('no exit')
    # reads at y>=0 only left of the circuit (x<=X), at the register and one neighbour, or on the right edge
    nb=(a+2,0) if h==4 else (a-1,0)
    for (u,v) in reads:
        if v>=0: assert u<=X or (u,v) in ((a,0),(a+1,0),nb) or u>=r-1,(u,v)
    return t
random.seed(7); cnt=0
def ok(X,Y,a): return (X+Y)%2==0 and X<=a-5 and Y>=3
for X,Y,a in itertools.product(range(-20,21),range(3,15),range(-14,30)):
    if not ok(X,Y,a): continue
    lo=max(abs(X)+4,abs(a)+12,abs(Y)+4,43); r=27+4*(-(-(lo-27)//4))
    for bit in (True,False): test(X,Y,a,r,bit); cnt+=1
for _ in range(1500):
    a=random.randint(-300,300); X=random.randint(-400,a-5); Y=random.randint(3,400); Y+= (X+Y)%2
    lo=max(abs(X)+4,abs(a)+12,abs(Y)+4,43); r=27+4*(-(-(lo-27)//4)+random.randint(0,20))
    for bit in (True,False): test(X,Y,a,r,bit); cnt+=1
print('routes tested',cnt,'all reach the right exit, inside the square, away from the circuit')
