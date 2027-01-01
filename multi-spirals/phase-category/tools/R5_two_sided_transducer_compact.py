"""Exact synchronized intersection: source NFA -- physical lane --> target NFA.
No projected intermediate language. Finite state reachability; caps mean
UNKNOWN. A partial source is a sound underapproximation (positive only).
Uses distinct subset transitions for the two projected masks, preserving
correlation by the shared input letter and physical transducer action."""
from R5_shifted_phase_frontier_wide import *
from R5_fifth_global_accept_check import read,accepts
import sys
In,Out=sys.argv[1:3];S,F,G=read(In);T,H,J=read(Out)
PIN=set(map(int,os.getenv('PIN','0123')));POUT=set(map(int,os.getenv('POUT','0123')))
PHASES[0]=(PIN,POUT)
CAP=int(os.getenv('CAP','200000'));MAXTIME=int(os.getenv('MAXTIME','180'))

from array import array
import pickle,hashlib,gc
outfn=os.getenv('OUT','R5-two-sided-compact.json');CK=Path(outfn+'.checkpoint')
sig=hashlib.sha256(Path(In).read_bytes()+Path(Out).read_bytes()+Path(os.environ['R5_CATALOG']).read_bytes()+Path(os.environ['R5_MIN_GENERATORS']).read_bytes()+repr((sorted(PIN),sorted(POUT),LO,HI)).encode()).hexdigest()

Isets=[];Ksets=[];Ii={};Ki={}
def inter(s,L,D):
 z=D.get(s)
 if z is None:z=len(L);L.append(s);D[s]=z
 return z
def key(i,j,k,r):
 assert i<1<<21 and k<1<<21 and j<1<<20
 return (i<<43)|(k<<22)|(j<<2)|r
def unpack(x):return x>>43,(x>>2)&((1<<20)-1),(x>>22)&((1<<21)-1),x&3
def pack(s):
 I,j,K,r=s
 return key(inter(I,Isets,Ii),j,inter(K,Ksets,Ki),r)
@functools.lru_cache(250000)
def stepin(i,c):
 s=frozenset(j for x in Isets[i] for j in G[x][c])
 return inter(s,Isets,Ii)if s else -1
@functools.lru_cache(250000)
def stepout(i,c):
 s=frozenset(j for x in Ksets[i] for j in J[x][c])
 return inter(s,Ksets,Ki)if s else -1
if CK.exists():
 z=pickle.loads(CK.read_bytes());assert z['sig']==sig
 N[:]=z['N'];ids.clear();ids.update((v,i) for i,v in enumerate(N))
 Isets[:]=z['Isets'];Ksets[:]=z['Ksets'];Ii.update((v,i)for i,v in enumerate(Isets));Ki.update((v,i)for i,v in enumerate(Ksets))
 keys,pa,lab,scans=z['keys'],z['pa'],z['lab'],z['scans'];D={k:i for i,k in enumerate(keys)};del z
 print('COMPACT RESUME',scans,len(keys),len(Isets),len(Ksets),len(N),flush=True)
elif os.getenv('CONVERT'):
 with open(os.environ['CONVERT'],'rb')as f:z=pickle.load(f)
 assert z['sig']==sig
 N[:]=z['N'];ids.clear();ids.update((v,i)for i,v in enumerate(N))
 keys=array('Q');pa=array('I');lab=bytearray();D={};scans=z['scans']
 for s,p in z['parents'].items():
  k=pack(s);assert k not in D
  if p is None:parent=0xffffffff;l=0
  else:prev,c,b,a=p;parent=D[pack(prev)];l=c*4+b
  D[k]=len(keys);keys.append(k);pa.append(parent);lab.append(l)
 assert len(keys)-scans==len(z['Q'])
 assert all(keys[i]==pack(s)for i,s in enumerate(z['Q'],scans))
 del z;gc.collect()
 print('CONVERTED',scans,len(keys),len(Isets),len(Ksets),len(N),flush=True)
else:
 keys=array('Q');pa=array('I');lab=bytearray();D={};scans=0
 for r in range(4):
  k=pack((frozenset(S[r]),0,frozenset(T[r]),r));D[k]=len(keys);keys.append(k);pa.append(0xffffffff);lab.append(0)
def checkpoint():
 tmp=CK.with_suffix(CK.suffix+'.tmp')
 with open(tmp,'wb')as f:pickle.dump(dict(sig=sig,N=N,Isets=Isets,Ksets=Ksets,keys=keys,pa=pa,lab=lab,scans=scans),f,protocol=5)
 tmp.replace(CK);print('CHECKPOINT',scans,len(keys),len(keys)-scans,CK.stat().st_size,flush=True)
checkpoint()
t0=time.time();last=t0;found=None
while scans<len(keys):
 kk=keys[scans];i,j,k,r=unpack(kk);ix=scans;scans+=1
 if N[j][0]=='E'and Isets[i]&F and Ksets[k]&H:found=ix;break
 for c in range(4):
  a=stepin(i,c)
  if a<0:continue
  for jj,b,acts in moves(0,j,r,c):
   bb=stepout(k,b)
   if bb<0:continue
   nk=key(a,jj,bb,(r-1)%4)
   if nk not in D:D[nk]=len(keys);keys.append(nk);pa.append(ix);lab.append(c*4+b)
 if scans%10000==0:print('SYNC',scans,'discovered',len(keys),'pending',len(keys)-scans,'sec',round(time.time()-t0),flush=True)
 now=time.time()
 if now-last>=45:checkpoint();last=time.time()
 if len(keys)>CAP or now-t0>MAXTIME:checkpoint();break
result=dict(status='accepted'if found is not None else'empty'if scans==len(keys)else'unknown',states=len(keys),scans=scans,pending=len(keys)-scans,source=In,target=Out)
print('SYNC RESULT',result,flush=True)
if found is not None:
 acts=[];ix=found
 while pa[ix]!=0xffffffff:
  p=pa[ix];i,j,k,r=unpack(keys[p]);ii,jj,kk,rr=unpack(keys[ix]);c,b=divmod(lab[ix],4)
  a=next(a for jj1,b1,a in moves(0,j,r,c)if jj1==jj and b1==b)
  acts.append((c,b,a));ix=p
 s=unpack(keys[ix])
 acts.reverse();u=s[-1];M=set();O=set();rec=dict(words=[],start=None,y=None)
 for c,b,L in acts:
  for a in L:
   if a[0]=='start':rec['start']=u-HI;rec['y']=a[1]
   if a[0]=='word':rec['words'].append(a[1])
  for r in range(2):
   if c>>r&1:M.add((u,r))
   if b>>r&1:O.add((u,r))
  u-=1
 assert accepts(M,S,F,G) and accepts(O,T,H,J)
 w=''.join(idP[i]['word']for i in rec['words']);p=rec['y'];q=walk((rec['start']+p,p,0),w)[1]
 l=dict(x=rec['start']+p,y=p,heading='W',word=w,steps=len(w),exit=[*q[:2],'W'])
 bad,O1,_,_,wide=eval_history(templates(l,0),M);assert not bad and not wide and O1==O
 result.update(mask=sorted(M),lane=l,output=sorted(O),words=rec['words'])

Path(outfn).write_text(json.dumps(result,indent=2))
if result['status']!='unknown'and CK.exists():CK.unlink()
