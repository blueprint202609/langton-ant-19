from compensate import V,turn,footprint
import itertools,collections,json
D=((0,1),(1,0),(0,-1),(-1,0))
def walk(w):
 x=y=d=0;P=[]
 for j,c in enumerate(w):P.append((x,y,j,c=='L'));d=(d+1-2*(c=='L'))%4;u,v=D[d];x+=u;y+=v
 return P
P=walk(V)
def strip(rows):
 # input (x-y modulo 4, y), chronological layer order as list
 for yp in range(2):
  for h in range(4):
   ev=[]
   for i,(a,Y) in enumerate(rows):
    for x,y,j,c in P:
     if (Y+y-yp)%2==0 and (a+x-y-h)%4==0:ev.append((-Y-y,i,x,j,c))
   ev.sort()
   if ev and (ev[0][-1] or any(a[-1]==b[-1] for a,b in zip(ev,ev[1:]))):return False
 return True
if __name__=='__main__':
 for r in (1,2,3):
  total=good=0;cnt=collections.Counter();examples=[]
  # sorted height differences; gaps > width=4 compressed to 5/6 by parity.
  for gaps in itertools.product(range(7),repeat=r-1):
   Y=[0]
   for g in gaps:Y.append(Y[-1]+g)
   for perm in set(itertools.permutations(Y)):
    for h in itertools.product(range(4),repeat=r-1):
     rows=list(zip((0,)+h,perm));total+=1
     if strip(rows):good+=1;cnt[gaps]+=1
     if strip(rows) and len(examples)<10:examples.append(rows)
  print(r,total,good,'gaps',cnt.most_common(20),'examples',examples)
