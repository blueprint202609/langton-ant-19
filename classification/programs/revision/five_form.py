"""Finite affine geometry check of R5's membership in (S*).

Assumes the independently verified infinite formula (not a new permanence proof).
Uses only the published formula and initial board; Python standard library.
"""
from pathlib import Path
import lzma

assert __debug__, "assertions must be enabled"
root = Path(__file__).resolve().parents[3]
r5 = root / "multi-spirals" / "r5-five-laps"
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
D = ((0, 1), (1, 0), (0, -1), (-1, 0))
def add(p, d, n=1): return tuple(x+n*y for x,y in zip(p,d))
def sub(p, q): return tuple(x-y for x,y in zip(p,q))
def norm(p): return max(map(abs,p))
def trace(p,h,w):
    pts = [p]
    for t in w:
        assert t in "RL"
        h = (h+(1 if t=="R" else -1))%4
        p = add(p,D[h])
        pts.append(p)
    return p,h,pts
def advance(p,h,w,a):
    p,h,pts = trace(p,h,w)
    if a:
        q,h2,vt = trace(p,h,V)
        assert h2==h
        d=sub(q,p)
        pts += vt + [add(v,d,a-1) for v in vt]
        p=add(p,d,a)
    return p,h,pts
lines=(r5/"check/formula.txt").read_text().splitlines()
rows=[(w if w!="-" else "",int(a),int(c)) for w,a,c in (s.split() for s in lines[1:])]
assert int(lines[0]) == len(rows) == 390
assert all(a>=0 and c in (0,1) for w,a,c in rows)
assert sum(c for w,a,c in rows)==20
assert (V+V).find(V,1)==len(V)==32
p,h=(0,0),1
G=(2,2)
C=0
with lzma.open(r5/"R5-initial-black-cells.txt.xz","rt") as f:
    n=int(f.readline())
    count=0
    for line in f:
        C=max(C,norm(tuple(map(int,line.split()))))
        count+=1
    assert count==n==2826281
# Shift the time origin to the end of the first growing wall; account for its
# fixed prefix as well, and advance wrapped rows by one original generation.
cut=next(i for i,(_,_,c) in enumerate(rows) if c)+1
T=0
for w,a,c in rows[:cut]:
    if c:
        wp,wh,_=trace(p,h,w)
        ep,_,_=trace(wp,wh,V)
        G=add(G,sub(ep,wp),c)
    p,h,pts=advance(p,h,w,a)
    C=max(C,max(map(norm,pts)))
    T+=len(w)+32*a
start,head=p,h
rot=rows[cut:]+[(w,a+c,c) for w,a,c in rows[:cut]]
def group(g):
    p,h=add(start,G,g),head
    parts=[]
    origin=p
    corner=[p]; cw=""
    for w,a,c in rot:
        if not c:
            p,h,pts=advance(p,h,w,a)
            corner+=pts; cw+=w+V*a
            continue
        p,h,pts=trace(p,h,w)
        corner+=pts; cw+=w
        q,h2,vt=trace(p,h,V)
        assert h2==h
        d=sub(q,p)
        assert sorted(map(abs,d))==[0,4]
        end=add(p,d,a+g)
        wall=vt+[add(v,d,a+g-1) for v in vt]
        parts.append((origin,cw,d,a+g,corner,wall))
        p=end; origin=p; corner=[p]; cw=""
    assert p==add(start,G,g+1) and h==head and len(parts)==20 and cw==""
    return parts
base=group(0); nxt=group(1)
vel=[sub(b[0],a[0]) for a,b in zip(base,nxt)]
assert all(v in ((2,2),(-2,2),(-2,-2),(2,-2)) for v in vel)
# Induction: the shift changes by exactly one V displacement at each growing wall.
for i,(o,w,d,a,corner,wall) in enumerate(base):
    v=vel[i]
    assert vel[(i+1)%20]==add(v,d)
    b=nxt[i]
    assert b[1:3]==(w,d) and b[3]==a+1
    assert all(q==add(p,v) for p,q in zip(corner,b[4]))
    C=max(C,max(map(norm,corner+wall)))
    assert d==base[i%4][2] and v==vel[i%4]
    assert sum(x*y for x,y in zip(d,base[(i-1)%20][2]))==0
# Each part (corner and following wall) stays in the signed half-plane of
# the normal to its following wall. Check a constant cut separating
# opposite types, for every g>=0 (the normal velocity is +/-2).
types=[]
for i,(o,w,d,a,corner,wall) in enumerate(base):
    axis=next(j for j in (0,1) if d[j]==0)
    sign=vel[i][axis]//2
    assert sign in (-1,1)
    vals=[p[axis] for p in corner+wall]
    types.append((axis,sign,min(vals),max(vals)))
for axis in (0,1):
    lo=max(t[3] for t in types if t[:2]==(axis,-1))
    hi=min(t[2] for t in types if t[:2]==(axis,1))
    assert lo<hi
    print("opposite-part separation axis",axis,"negative max",lo,"positive min",hi)
for i in range(20):
    x,y=types[i],types[(i+2)%20]
    assert x[0]==y[0] and x[1]==-y[1]
# Across consecutive laps, starts of the same numbered part are separated
# by a fixed displacement (the fifth lap wraps to the next affine group).
B=max(norm(sub((base[i+4][0] if i<16 else nxt[i-16][0]),base[i][0])) for i in range(20))
# Every read has 2g-C <= ||p||_infty <= 2g+C, as the V wall's normal
# velocity and each corner's two velocities have magnitude 2.
# Equal reads imply |g-g'|<=C, hence at most 5(C+1) laps of lookback.
# The initial black sites after the cut all have norm <= C.
print("cut time",T,"parts per lap",4,"laps per group",5)
print("corner lengths",[len(p[1]) for p in base])
print("H3 bound",B,"C",C,"H4 q",5*(C+1),"H4 after lap",5*(C+1))
print("H1-H6 verified from affine geometry conditional on the infinite formula (not Lean).")
