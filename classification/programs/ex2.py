from build import *
import math
cai=[(-2,1),(1,9),(1,11),(2,-11),(2,-3),(2,0),(2,11),(3,-10),(4,10),(9,-2),(9,4),(11,-1)]
def meas(cells,st,Ts):
    for T in Ts:
        t,f,(px,py),b=run(cells,T,st,pos=True,board=True); R=max(int(abs(px-st[0]).max()),int(abs(py-st[1]).max())); rr=runs(t,1); print('   t',T,'R/√t %.3f R/t %.5f B/√t %.2f B/t %.4f maxV %d'%(R/T**.5,R/T,len(b)/T**.5,len(b)/T,max([k for _,k in rr],default=0)),flush=True)
b=json.load(open('../examples/outside-675.json')); print('675'); meas([tuple(c) for c in b['black']],(*b['ant'],b['heading']),(50000,100000,150000,190000,400000,1000000))
print('13: 12+(500,60)?'); z=(-500,60); meas(cai+[z],(0,0,0),(100000,1000000,4000000,5000000))
print('blank'); meas([],(0,0,0),(9000,100000,1000000))
# swap pairs: same row counts and column counts
S=set(cai); found=[]
L=sorted(S)
for i in range(len(L)):
    for j in range(i):
        (a,b_),(c,d)=L[i],L[j]
        if a!=c and b_!=d and (a,d) not in S and (c,b_) not in S:
            Q=(S-{L[i],L[j]})|{(a,d),(c,b_)}; o,x=outcome(sorted(Q),(0,0,0),1000000); found.append((o,L[i],L[j],(a,d),(c,b_)))
print(Counter(q[0] for q in found)); print(found[:2])
rem=Counter(outcome(sorted(S-{c}),(0,0,0),1000000)[0] for c in S); print('remove one',rem)
json.dump(dict(ant=[0,0],heading=0,black=sorted(map(list,cai+[z]))),open('../examples/far-13.json','w'))
q=[q for q in found if q[0]=='H'][0]; json.dump(dict(ant=[0,0],heading=0,black=sorted(map(list,(S-{q[1],q[2]})|{q[3],q[4]}))),open('../examples/swap-12.json','w'))
