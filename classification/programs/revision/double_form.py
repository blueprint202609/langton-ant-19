"""Check finite geometric data for the independent double spiral's membership in S*.

Usage: python3 double_form.py PATH_TO_404RubberDuck_LANGTON_ANT_RESEARCH
Pinned upstream: 619c3193a6d0965a8d3f2414e0a1348cce75ced7.
This checks the hypotheses of the form conditional on the published infinite
turn grammar, not the infinite trajectory itself. See classification/REVISION.ja.md.
"""
import sys
from pathlib import Path
from itertools import product
assert __debug__
root = Path(sys.argv[1]) / "two-lap-spiral"
words = dict(line.split() for line in (root / "checks/words.txt").read_text().splitlines())
V, O, F, T, J, K = (words[k] for k in "VOFTJK")
assert V == "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
assert (V+V).find(V, 1) == 32
assert all(set(w) <= set("LR") for w in words.values())
corners = [O+V*33+J+F+T*9, F+T*13, F+T*13, F+T*13, F+T*10+K+V*2+O,O,O,O]
counts = [32,38,55,22,64,80,97,64]
origins = [(0,0),(-104,-373),(194,-422),(243,-56),(9,-7),(-113,-384),(205,-431),(252,-45),(-2,2)]
U=[(-2,2),(-2,-2),(2,-2),(2,2)]
D=[(0,1),(-1,0),(0,-1),(1,0)]
def trace(p,d,w):
    pts=[]
    for c in w:
        pts.append(p)
        d=(d[1],-d[0]) if c=="R" else (-d[1],d[0])
        p=(p[0]+d[0],p[1]+d[1])
    return pts,p,d
def add(p,u,k=1):return tuple(a+k*b for a,b in zip(p,u))
def sub(p,q):return tuple(a-b for a,b in zip(p,q))
def norm(p):return max(map(abs,p))
board=[tuple(map(int,line.split())) for line in (root/"board.txt").read_text().splitlines()]
assert len(board)==len(set(board))==8318
C=max(map(norm,board))
types=[]
for i,(w,m) in enumerate(zip(corners,counts)):
    j=i%4
    a,b=U[j],U[(j+1)%4]
    dc,h,dh=trace(origins[i],D[j],w)
    assert dh==D[(j+1)%4]
    wall,end,dend=trace(h,dh,V)
    delta=sub(end,h)
    assert dend==dh and delta==sub(b,a)
    assert add(h,delta,m)==origins[i+1]
    assert sum(x*y for x,y in zip(D[j],dh))==0
    axis,=tuple(k for k in range(2) if delta[k]==0)
    assert a[axis]==b[axis] and abs(a[axis])==2
    last=[add(p,delta,m-1) for p in wall]
    base=dc+wall+last
    C=max(C,max(map(norm,base)))
    types.append((axis,a[axis]//2))
    print("part",i,"corner length",len(w),"base repeats",m,"normal axis/sign",types[-1])
assert all(types[i]==types[i+4] for i in range(4))
for i,j in product(range(8),repeat=2):
    if (i-j)%4==2:
        assert types[i][0]==types[j][0] and types[i][1]==-types[j][1]
# Bound successive positions of the same corner across individual laps.
lim=max(norm(sub(origins[i+4],origins[i])) for i in range(4))
lim=max(lim,max(norm(sub(add(origins[i],U[i]),origins[i+4])) for i in range(4)))
# For each point in pair g, 2g-C <= |p|_infty <= 2g+C.
# Equal positions imply g-g' <= C. Opposite part types are disjoint if g>C.
# Initially black sites also have radius <= C, so these are missed for g>C.
N=8*(C+1);q=2*C+2
print("H3 bound",lim,"uniform C",C,"H4 q",q,"H4 N (part index)",N)
print("H1-H6 verified from affine geometry conditional on published infinite grammar; no Lean claim.")
