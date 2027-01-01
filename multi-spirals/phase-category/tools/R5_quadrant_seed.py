"""Exact finite initialization certificate for a single NE quadrant.

The input is one N->W compound corner, ordered by chronological lane
order, embedded so its full finite words are in x>=1,y>=1. Infinite V
extensions on each port, translated by (2,2) per generation. Each lane
has minimum actual generation for incoming-tail, word, outgoing-tail
separately. Output every required initial black cell, or report a
nonalternating actual visit sequence. No full R5 claim: one must first
verify quadrant partition & connector seam coverage for the whole orbit.
"""
import argparse,json,collections
from pathlib import Path
from R5_left_gap_cone import walk,V,H
def ceilpar(y,p):return y+(p-y)%2
def audit(lanes,epoch=None,translate=(0,0),seed=True):
 n=len(lanes);epoch=epoch or [(0,0,0)]*n;assert len(epoch)==n
 D=[];U=[];fixed=collections.defaultdict(list)
 for j,z in enumerate(lanes):
  a=(z['x']+translate[0],z['y']+translate[1],H[z['heading']]);b=(z['exit'][0]+translate[0],z['exit'][1]+translate[1],H[z['exit'][2]])
  W,e=walk(a,z['word']);assert e==b and a[2]==1 and b[2]==0
  assert all(u+y>=1 and y>=1 for u,y,t,c in W),('nonperiodic word outside quadrant',j)
  A,aa=walk(a,V);B,bb=walk(b,V)
  assert aa==(a[0],a[1]+4,a[2]) and bb==(b[0]-4,b[1],b[2])
  U.extend(u for u,y,t,c in W+A+B)
  D.append((A,B,len(W)))
  for u,y,t,c in W:fixed[u,y%2].append((y,j,t,c,epoch[j][1]))
 def ray(u,p):
  R=list(fixed[u,p])
  for j,(A,B,L) in enumerate(D):
   for side,C,slope in ((-1,A,4),(1,B,0)):
    for v,y,t,c in C:
     if (v-u)%4:continue
     k=(v-u)//4
     if (side==-1 and k>=0)or(side==1 and k<0):continue
     Y=y+k*slope
     if Y%2==p:R.append((Y,j,t+32*k+(L if side==1 else 0),c,epoch[j][0 if side==-1 else 2]))
  R.sort(key=lambda r:(-r[0],r[1],r[2]))
  return R
 lo=min(min(U)-4,-4);hi=max(max(U)+4,4)
 # In these tails, all R are incoming (u>hi) or outgoing (u<lo).
 # On a step by 4 outward in u, every threshold is nonincreasing
 # relative to the quadrant's lower Y. Find cutoff checking all residues.
 while any(y+2*m>ceilpar(max(1,1-u),p)for u in range(hi,hi+4)for p in (0,1)for y,j,t,c,m in ray(u,p)):hi+=4
 while any(y+2*m>ceilpar(max(1,1-u),p)for u in range(lo-3,lo+1)for p in (0,1)for y,j,t,c,m in ray(u,p)):lo-=4
 initial=[];black_count=0;rows=0;segments=0;max_lag=0
 for u in range(lo-3,hi+4):
  for p in (0,1):
   R=ray(u,p);rows+=1
   if not R:continue
   assert [c for y,j,t,c,m in R]==[i%2 for i in range(len(R))],('infinite history contradiction',u,p)
   max_lag=max(max_lag,(R[0][0]-R[-1][0])//2)
   lower=ceilpar(max(1,1-u),p)
   B=sorted({lower}|{y+2*m for y,j,t,c,m in R if y+2*m>=lower})
   for i,Y in enumerate(B):
    S=[r for r in R if r[0]+2*r[4]<=Y]
    segments+=1
    if any(a[3]==b[3]for a,b in zip(S,S[1:])):
     return dict(status='conflict',ray=[u,p],height=Y,history=S,epoch=epoch)
    if S and S[0][3]:
     assert i+1<len(B),('infinite black ray',u,p,Y)
     end=B[i+1];black_count+=(end-Y)//2
     if seed:initial.extend((u+h,h)for h in range(Y,end,2))
 return dict(status='pass',ray_rows=rows,segments=segments,black_count=black_count,max_generation_lag=max_lag,limits=[lo,hi],epoch=epoch,seed=initial if seed else None)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('file');p.add_argument('--translate',nargs=2,type=int,default=(3000,3000));p.add_argument('--epoch-json');p.add_argument('--out',default='R5-quadrant-seed-result.json');p.add_argument('--count-only',action='store_true');a=p.parse_args()
 j=json.load(open(a.file));L=j['lanes'];e=json.load(open(a.epoch_json))if a.epoch_json else None
 R=audit(L,e,a.translate,not a.count_only);Path(a.out).write_text(json.dumps(R));print({k:v for k,v in R.items()if k not in ('seed','history')})
