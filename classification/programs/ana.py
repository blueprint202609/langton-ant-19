import pickle,math
from collections import Counter,defaultdict
R={r[0].replace(' ','_'):r for r in pickle.load(open('res.pkl','rb'))}
D={}
for f in('g0.out','g1.out'):
    for l in open(f):
        w=l.split(); D[w[0]]=([tuple(map(int,q.split(':'))) for q in w[1:] if ':' in q],'OUT' in l)
s=[];mx=defaultdict(float); inc=Counter()
for n,(q,o) in D.items():
    k,a=R[n][1],R[n][2]
    if k!='S': print(n,k,q[-1],'OUT',o,[round(z[1]/z[0],5) for z in q],[round(z[4]/z[0],5) for z in q]); continue
    (t1,r1,w1,h1,b1),(t2,r2,w2,h2,b2)=q[-2:]; d=math.sqrt(t2)-math.sqrt(t1)
    sr,sw,sh,sb=(r2-r1)/d,(w2-w1)/d,(h2-h1)/d,(b2-b1)/d*16/a['gain']
    s.append((sr,sw,sh,sb,n,r2/math.sqrt(t2),w2/math.sqrt(t2),w2*h2/t2))
    g=sum(e['growth'] for e in a['cl'])*32/a['laps']**2; inc[g]+=1
print(len(s))
for i,nm in enumerate(['dR/d√t (1/4)','dw/d√t (1/2)','dh/d√t (1/2)','dB/d√t ÷(c/16)']): v=sorted(s,key=lambda z:z[i]); print(nm,round(v[0][i],4),v[0][4],round(v[-1][i],4),v[-1][4])
for i,nm in((5,'R/√t'),(6,'w/√t'),(7,'area/t')): v=sorted(s,key=lambda z:z[i]); print(nm,round(v[0][i],3),v[0][4],round(v[-1][i],3),v[-1][4])
print('lap time increment per lap',inc)
