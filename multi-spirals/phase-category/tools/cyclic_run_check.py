"""Check of the finite facts used by the cyclic-run evenness theorem (u=-x, k=-x-y, sign R=+1 L=-1, k+h even)."""
import random
V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";D=((0,1),(1,0),(0,-1),(-1,0))
def walk(x,y,h,w):
    for c in w:
        yield -x,-x-y,h,c
        h=(h+(1 if c=='R' else 3))%4;x+=D[h][0];y+=D[h][1]
    yield -x,-x-y,h,None
# 1 step law
Phi=lambda c,u,h:0 if u<c else 2 if u>c else 3-h
bad=0
for h in range(4):
    for c in 'RL':
        for u in(-1,0,1):
            P=list(walk(-u,(h%2)+u,h,c));(u0,k0,_,_),(u1,_,h1,_)=P;assert (k0+h)%2==0
            bad+=((Phi(0,u1,h1)-Phi(0,u0,h))-(u0==0)*(1 if k0%2==0 else -1)*(1 if c=='R' else -1))%4!=0
print('step law failures',bad)
# 2 random words: charge of a fully crossed column = 2, not crossed = 0 (V tails both ends)
random.seed(3);r={}
for _ in range(20000):
    w=''.join(random.choice('RL') for _ in range(random.randrange(120)));x,y=random.randrange(-4,5),random.randrange(-4,5);h=(x+y)%2+2*random.randrange(2)
    P=list(walk(x,y,h,w));c=random.randrange(-10,11);q=sum((1 if k%2==0 else -1)*(1 if t=='R' else -1) for u,k,_,t in P[:-1] if u==c)%4
    a,b=P[0][0],P[-1][0]
    if a==c or b==c:continue
    s='crossed' if (a<c)!=(b<c) else 'same side';r[s,q]=r.get((s,q),0)+1
print('random words',r)
# 3 columns of the frozen wall: every k class read at least once; own reads alternate on each ray
R={};X={}
P=list(walk(0,-1,3,V*40));print('wall period shift (du,dk,h)',P[32][0]-P[0][0],P[32][1]-P[0][1],P[32][2],'start',P[0])
for t,(u,k,h,c) in enumerate(P[32*5:32*35]):
    X.setdefault((k,u%2),[]).append((-u,t,c))
    R[u,k%4]=R.get((u,k%4),0)+1
for u in sorted({a for a,_ in R}):print(' u',u,[R.get((u,k),0)/30 for k in range(4)])
al=0;ks=[k for k,_ in X];lo,hi=min(ks)+12,max(ks)-12
for (k,_),z in X.items():
    if lo<=k<=hi:
        z.sort();al+=any(a[2]==b[2] for a,b in zip(z,z[1:]))
print('wall alone: rays that do not alternate',al)
# 4 counting identity (B), all rank patterns up to 7+7 lanes
import itertools
n=0
for a in range(1,8):
    for m in range(1,8):
        for F in itertools.combinations(range(a+m),a):
            M=[i for i in range(a+m) if i not in F];n+=1
            for j,j2 in itertools.combinations(F,2):
                b=sum(j<l<j2 for l in M)
                assert (sum(l>j for l in M)+sum(l<j2 for l in M)-m-b)==0 and (sum(l>j2 for l in M)+sum(l<j for l in M)-m+b)==0
print('rank patterns',n,'identity ok')
# 5 which pairs of moving lanes survive in the 3+2 model
print('3+2 allowed',[p for p in itertools.combinations(range(5),2) if all(sum(f<l<g for l in p)%2==0 for f,g in itertools.combinations([i for i in range(5) if i not in p],2))])
