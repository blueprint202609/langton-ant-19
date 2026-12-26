"""Runs the ant, without Lean, on boards printed by DumpBoard.lean (inside of the square) plus the exterior of
the 12-cell spiral simulated here.  Usage, after build.sh:
LEAN_PATH=build lean --run checks/DumpBoard.lean > board.txt; python3 checks/check_board.py board.txt"""
import sys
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
for line in open(sys.argv[1]):
    name,j,g,v,*cs=line.split();j=int(j);g=int(g);v=v=='true';r=28+4*j
    E,tail=cut(j);B=E|{tuple(map(int,c.split(','))) for c in cs}
    x,y,h,w=run(B,0,34*g+5,3,10**7,lambda x,y:max(abs(x),abs(y))>r)
    assert (x,y,h)==((r+1,-r,1) if v else (-r-1,-r,3)),(name,x,y,h)
    n=len(w);w=run(B,x,y,h,20000)[3]
    assert (w[1:]==(HW*200)[:19999]) if v else w==tail
    print(name,'value',int(v),'left the square after',n,'steps:','highway' if v else 'spiral')
