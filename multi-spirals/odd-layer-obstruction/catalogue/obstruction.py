import json,sys
from pathlib import Path
from corners_mixed import walk,strip
from collections import defaultdict,Counter

def events(rows):
 E=defaultdict(list)
 for i,(X,Y,w,a,b) in enumerate(rows):
  _,(u,v,_)=walk(w)
  for k in range(-100,101):
   for p in (0,1):
    for j,(x,y,c) in enumerate(walk(a)[0]):
     z=k-p-Y-y
     if z%2:continue
     g=z//2;t=p-X+2*g-x
     if t%4==0 and t//4>=1:E[k,p].append((g,i,0,-t//4,j,c))
    for j,(x,y,c) in enumerate(walk(b)[0]):
     x,y=-y,x;z=X+u+x-p
     if z%2:continue
     g=z//2;t=Y+v+2*g+y-(k-p)
     if t%4==0 and t//4>=0:E[k,p].append((g,i,2,t//4,j,c))
 return E

def gaps(rows):
 E=events(rows);bad=[];n=0;must=[]
 for (k,p),ev in E.items():
  ev=sorted(ev)
  for a,b in zip(ev,ev[1:]):
   if a[-1]!=b[-1]:continue
   n+=1
   slots=[(g,i) for g in range(a[0],b[0]+1) for i in range(2) if a[:3]<(g,i,1)<b[:3]]
   if not slots:bad.append((k,p,a,b))
   elif len(slots)==1:must.append((k,p,slots[0],1-a[-1]))
 return n,bad,must
if __name__=='__main__':
 for i,l in enumerate(Path(__file__).with_name('cases.txt').read_text().splitlines()):
  X,Y,w,z,a,b,c,d=l.split();rows=[(0,0,w,a,c),(int(X),int(Y),z,b,d)]
  n,bad,must=gaps(rows);print(i,'same-color wall gaps',n,'impossible',len(bad),'mandatory',len(must),'example',bad[:2])
