from cone import *
ns=[3,1,4,2,6,1]; S,lay=build(ns); w0=4*lay[0]+6
x,y,d=w0+7,3,2; dx=[1,0,-1,0];dy=[0,1,0,-1]; k=0; left=cost(lay[0]); bad=0; conn=False
for t in range(1,sum(map(cost,lay))+sum(6 if i%2==0 else 14 for i in range(len(lay)-1))+1):
    w=4*lay[k]+6
    if not conn: bad+= not(8<=x<8+w and 5*k<=y<5*k+5)
    else: bad+= (8<=x<8+w) 
    b=(x,y) in S; d=(d+(1 if b else 3))%4; S^={(x,y)}; x+=dx[d];y+=dy[d]; left-=1
    if left==0:
        if conn: conn=False;k+=1;left=cost(lay[k])
        elif k<len(lay)-1: conn=True; left=6 if k%2==0 else 14
print('タイル外の読み',bad,'最終',(x,y,d))
