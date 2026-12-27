import json,collections,random,itertools,sys
from cornerlocal import *
D0=dict(l.split() for l in open('double-words.txt') if l.strip());O,F,T,J,K=(D0[x] for x in 'OFTJK')
R=json.load(open('double-beam.json'))[0];M=modules(R['sequence'])
def norm(rows):
 x0,y0,_=rows[0];return [(x-x0,y-y0,w) for x,y,w in rows]
def kin(rows):
 x0,y0,_=rows[0];return tuple((y-y0,(x-x0)%4) for x,y,w in rows)
def kout(rows):
 Q=[(x+wturn(w)[0],y+wturn(w)[1]) for x,y,w in rows];x0,y0=Q[0];return tuple((-(x-x0),(y-y0)%4) for x,y in Q)
def twist(rows):
 return kin(rows[1:]+[(rows[0][0]-2,rows[0][1]+2,rows[0][2])])
def invtwist(key):
 # input key of twist predecessor, normalized to first lap.
 Y1,X1=key[1];Y2,X2=key[2];y1=2-Y2;x1=(-2-X2)%4
 return ((0,0),(y1,x1),(y1+Y1,(X1+x1)%4))
def strips(rows):
 return strip([((x-y)%4,y) for x,y,w in rows]) and strip([((Y-X)%4, -X) for x,y,w in rows for dx,dy,h in [wturn(w)] for X,Y in [(x+dx,y+dy)]])
# actual normalization outgoing strip: in next canonical, x'=Y, y'=-X so x'-y'=Y+X, correction below
def strips(rows):
 return strip([((x-y)%4,y) for x,y,w in rows]) and strip([((Y+X)%4, -X) for x,y,w in rows for dx,dy,h in [wturn(w)] for X,Y in [(x+dx,y+dy)]])
def compatible(rows):
 return strips(rows) and check(rows)
if __name__=='__main__':
 # identities: insert an additional corner into actual r=2 identity pair, preserving its endpoints.
 I=M[1];res=[];seen=set();trials=0;stripok=0
 W=[O]+[F+T*k for k in range(0,18)]
 W += [w for w in json.load(open('corners.json')) if wturn(w)[2]==3 and len(w)<500]
 W=list(dict.fromkeys(W))
 for w in W:
  x0,y0,w0=I[0];d0=wturn(w0)[0];dx,dy,_=wturn(w)
  for y in range(-40,51):
   x=x0+d0-dx-(y-y0)
   for at in range(3):
    rows=norm(I[:at]+[(x,y,w)]+I[at:])
    if kin(rows)!=kout(rows):continue
    key=tuple(rows)
    if key in seen:continue
    seen.add(key);trials+=1
    if not strips(rows):continue
    stripok+=1
    if check(rows):
     res.append(rows);print('IDENTITY',len(res),kin(rows),[(x,y,len(w)) for x,y,w in rows],flush=True)
 print('IDENTITY TOTAL',trials,stripok,len(res),flush=True)
 json.dump(res,open('identity3.json','w'))
