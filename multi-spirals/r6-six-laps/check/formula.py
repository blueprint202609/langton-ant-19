import numpy as np,re,pickle
V='RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'; DX=(0,1,0,-1);DY=(1,0,-1,0)
b=np.unpackbits(np.fromfile('first.bits',dtype=np.uint8),bitorder='little'); s=''.join('R' if q else 'L' for q in b)
L0=2045052; G=[]; t=0
for n in range(6):
    l=L0+768*n
    if t+l>len(s): break
    G.append(s[t:t+l]); t+=l
def split(w):
    P=[];last=0;gap=''
    for m in re.finditer('(?:'+V+')+',w): P.append((w[last:m.start()],(m.end()-m.start())//32)); last=m.end()
    P.append((w[last:],0)); return P
S=[split(g) for g in G]; print(len(G),[len(x) for x in S])
assert all([p[0] for p in x]==[p[0] for p in S[0]] for x in S)
K=np.array([[p[1] for p in x] for x in S]); d=np.diff(K,axis=0); assert (d==d[0]).all(); print('growing walls',int((d[0]!=0).sum()),'sum of growth',int(d[0].sum()),'values',set(d[0].tolist()))
parts=[(p[0],int(K[0,i]),int(d[0,i])) for i,p in enumerate(S[0])]
with open('formula.txt','w') as f:
    f.write(f'{len(parts)}\n'); [f.write(f"{w or '-'} {a} {c}\n") for w,a,c in parts]
pickle.dump(parts,open('parts.pkl','wb')); print(len(parts),'parts; lengths',sum(len(w)+32*a for w,a,c in parts))
