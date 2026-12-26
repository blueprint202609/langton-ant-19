# (S) の新しい文案の各条件を、公開された渦で直接確かめる。壁の表や部品の表は使わず、32歩周期の V の極大の連なりだけを見る。
# 使い方: ../../ で libsim.so を作ってから  python3 scheck.py 出力.jsonl [配置の一覧.json ...]   (4コアで約20秒)
# 一覧を書かなければ ../../boards.json を読む。1配置は {"name", "cells", "start"(なければ [0,0,0])}。
# 出力は1行に1配置。S = 渦、HW = ハイウェイ。m は1周の、のび続ける壁の数、words は部品の語の種類の最大、
# move は壁の始点と終点が1周に動いた縦横の最大、left / inward / joint は左角、内向きの角、継ぎ目の数。
import os,sys,json,numpy as np
from multiprocessing import Pool
BASE=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..')
sys.path.insert(0,BASE)
import ant
V=np.array([c=='L' for c in ant.V],dtype=np.uint8)
ROT={bytes(np.roll(V,-r)):r for r in range(32)}
def stretches(t,mn=64):
    a=np.frombuffer(t.encode(),np.uint8)==76
    a=a.astype(np.uint8); eq=np.concatenate([[0],(a[32:]==a[:-32]).astype(np.int8),[0]])
    d=np.diff(eq); s=np.where(d==1)[0]; e=np.where(d==-1)[0]
    out=[]
    for x,y in zip(s,e):
        if y-x+32>=mn and bytes(a[x:x+32]) in ROT: out.append((int(x),int(y)+32))   # [x, y+32): 32周期の極大区間
    return out
def one(job,mn=64):
    name,cells,start,T=job
    t,fin,(px,py)=ant.run([tuple(c) for c in cells],T,tuple(start),pos=True)
    if ant.highway(t): return name,'HW',None
    S=stretches(t,mn)[:-1]          # 最後の1本は途中なので除く
    if len(S)<60: return name,'few',None
    W=[]
    for x,y in S:
        dx=int(px[x+32]-px[x])//4; dy=int(py[x+32]-py[x])//4
        nx,ny=dy,-dx              # 進む向きの右 = 外側
        row=int((px[x:x+32]*nx+py[x:x+32]*ny).max())
        W.append((x,y,dx,dy,row))
    n=len(W)
    for m in range(3,80):         # 1周の連なりの数。最後の24周で、向きが同じで、ちょうど外へ2行
        K=min(24,(n-1)//m-1)
        if K<8: return name,'nolap',None
        I=range(n-K*m,n)
        if all(W[i][2:4]==W[i-m][2:4] and W[i][4]-W[i-m][4]==2 for i in I): break
    else: return name,'nom',None
    L=lambda i:W[i][1]-W[i][0]
    base=n-(K+1)*m
    gr=[L(base+j+K*m)-L(base+j) for j in range(m)]
    grow=[g>=32 for g in gr]
    mono=all(L(base+j+(k+2)*m)>=L(base+j+k*m) for j in range(m) if grow[j] for k in range(K-1))
    G=[i for i in range(base,n) if grow[(i-base)%m]]; mg=sum(grow)
    words=[set() for _ in range(mg)]; mv=0; turns=[]; short=max([L(base+j+K*m) for j in range(m) if not grow[j]] or [0]); long_=min(L(i) for i in G[-mg:])
    minl=None
    for q in range(len(G)-1):
        i,j=G[q],G[q+1]; words[q%mg].add(t[W[i][1]:W[j][0]])
        if W[i][1]>=W[j][0]: return name,'overlap',None   # 切れ目がない = 本物でない部品
        a,b=W[i][2:4],W[j][2:4]; z=a[0]*b[1]-a[1]*b[0]; c=a[0]*b[0]+a[1]*b[1]
        if q<mg: turns.append(1 if z>0 else -1 if z<0 else 0 if c>0 else 9)
        if q+mg<len(G):
            r=G[q+mg]; mv=max([mv]+[abs(int(p[W[r][e]]-p[W[i][e]])) for p in (px,py) for e in (0,1)])   # 壁の始点(e=0)と終点(e=1, 部品の始点)
    return name,'S',dict(T=T,K=K,m_all=m,m=mg,words=max(len(w) for w in words),maxword=max(len(x) for w in words for x in w),move=mv,left=turns.count(1),inward=turns.count(-1),joint=turns.count(0),opp=turns.count(9),mono=mono,short=short,long=long_)
def go(job):
    for T,mn in ((3_000_000,64),(3_000_000,96),(3_000_000,160),(3_000_000,300),(3_000_000,640),(12_000_000,64),(12_000_000,1300)):
        r=one(job[:3]+(T,),mn)
        if r[1]=='HW': return r
        if r[1]=='S' and r[2]['mono']: return r
    return r
def load(files):
    J=[]
    for f in files or [os.path.join(BASE,'boards.json')]:
        tag=os.path.basename(f).replace('.json','')
        for b in json.load(open(f)): J.append((tag+':'+str(b.get('name')),b['cells'],b.get('start',[0,0,0])))
    return J
if __name__=='__main__':
    J=load(sys.argv[2:]); print(len(J),flush=True)
    from collections import Counter
    C=Counter(); agg=Counter(); mx=Counter()
    with Pool(4) as p, open(sys.argv[1],'w') as f:
        for r in p.imap_unordered(go,J,chunksize=4):
            C[r[0].split(':')[0],r[1]]+=1; f.write(json.dumps(r,ensure_ascii=False)+'\n')
            if r[2]:
                d=r[2]; agg['L%d I%d opp%d mono%s'%(d['left'],d['inward'],d['opp'],d['mono'])]+=1; agg['words%d'%d['words']]+=1; agg['m%d'%d['m']]+=1
                for k in('move','maxword','short'): mx[k]=max(mx[k],d[k])
    print(C); print(agg); print(mx)
