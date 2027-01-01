"""Typed word-generator reduction with prefix trie rather than scanning
all shorter words at each cut. Every removed word gets an independently
checked exact factorization. Language and physical trajectory preserved.
"""
from verify_module import V
import json,collections,time,os
from pathlib import Path
J=lambda w:w[::-1].translate(str.maketrans('RL','LR'))
C=json.load(open(os.environ.get('R5_CATALOG','R5-frontier-catalog-user45-second110-inverse.json')))
L=[dict(frm=0,to=1,word=V[:18]),dict(frm=1,to=0,word=V[18:])]
for z in C:
 l=z['lane']
 if l['heading']=='W':L.extend([dict(frm=0,to=0,word=l['word']),dict(frm=1,to=1,word=J(l['word']))])
def minimize(L,name):
 seen={}
 for z in L:seen.setdefault((z['frm'],z['to'],z['word']),z)
 L=sorted(seen.values(),key=lambda z:(len(z['word']),z['frm'],z['to'],z['word']))
 # trie entries are [children,terminal retained arrow ids].
 T={};keep=[];remove=[];t0=time.time()
 for i,z in enumerate(L):
  a,b,w=z['frm'],z['to'],z['word'];n=len(w);Q=[{}for _ in range(n+1)];Q[0][a]=None
  for k in range(n):
   for r in Q[k]:
    node=T.get(r)
    if node is None:continue
    for d in range(k,n):
     node=node[0].get(w[d])
     if node is None:break
     for j in node[1]:Q[d+1].setdefault(keep[j]['to'],(k,r,j))
  if b in Q[n]:
   rec=[];k=n;r=b
   while k>0:k,r,j=Q[k][r];rec.append(j)
   rec=rec[::-1]
   assert len(rec)>=2 and all(len(keep[j]['word'])<n for j in rec)
   assert ''.join(keep[j]['word']for j in rec)==w
   assert keep[rec[0]]['frm']==a and keep[rec[-1]]['to']==b and all(keep[x]['to']==keep[y]['frm']for x,y in zip(rec,rec[1:]))
   remove.append(dict(arrow=z,factorization=rec))
  else:
   node=T.setdefault(a,[{},[]])
   for c in w:node=node[0].setdefault(c,[{},[]])
   node[1].append(len(keep));keep.append(z)
  if i%200==0:print(name,i,'keep',len(keep),'removed',len(remove),'sec',round(time.time()-t0),flush=True)
 out=dict(name=name,input=len(L),kept=len(keep),removed=len(remove),arrows=keep,factors=remove)
 Path(name+'.json').write_text(json.dumps(out,indent=2));print('MIN EXACT TRIE',name,len(L),len(keep),len(remove),flush=True)
minimize(L,os.getenv('R5_MIN_OUT','R5-phase2-user45-second110-min-trie'))
