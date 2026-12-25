from ant import *
import pickle,known
from collections import defaultdict
B={b['name']:b for b in json.load(open('boards.json'))}; R=pickle.load(open('res.pkl','rb'))
ref={}
X=known.W
import re
Pw="11110100001111010000101111000010"
def cname(w):
    n=len(w); x,y,q=disp(w)
    if (n-303)%30==0 and n>=303 and norm(q)==1: return 'C%d'%((n-303)//30)
    if norm(q)==1 and n in (251,323): return 'E0'
    if norm(q)==1 and n>=399 and ((n-251)%148==0 or (n-323)%148==0): return 'E%d'%((n-(251 if (n-251)%148==0 else 323))//148)
    k=known.name(w); return k or '?%d'%n
G=defaultdict(list)
for n,_,a in R:
    if not a: continue
    runs=a['r']['runs']; seq=[(cname(w),norm(disp(w)[2])) for _,_,w in runs]; p=len(seq)//a['laps'] if len(seq)%a['laps']==0 else None
    # one lap = net turning 4, start after a corner
    i=next(i for i in range(len(seq)) if seq[i-1][1]==1); s=seq[i:]+seq[:i]; tot=0; lap=[]
    for q,t in s[:p]:
        lap.append(q); tot+=t
        if t: lap.append('/')
    assert tot==4,n
    sides="".join(lap).strip('/').split('/'); 
    m=min(sides[j:]+sides[:j] for j in range(len(sides))); G[(' / '.join(m),a['gain'])].append((len(B[n]['cells']),n,B[n]['src']))
for (r,g),v in sorted(G.items(),key=lambda z:-len(z[1])):
    print(g,r,len(v),'min',min(v)[0],'|',', '.join(q[1] for q in sorted(v)[:4]))
json.dump([[r,g,v] for (r,g),v in G.items()],open('rings_table.json','w'),ensure_ascii=False)
