# own check: periodic stackings of the V wall (period 1 and 2), parity rule, all earlier walls included
V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
D=[(0,1),(1,0),(0,-1),(-1,0)]
x=y=h=0;P=[]
for r in range(8):
    for c in V:
        P.append((x,y,c)); h=(h+(1 if c=='R' else 3))%4; x+=D[h][0]; y+=D[h][1]
cnt={}
for a,b,c in P[:32]: cnt[(b,a%4)]=cnt.get((b,a%4),0)+1
need=[]
for t in range(160,192):
    a,b,c=P[t]; own=sum(1 for u in range(t) if P[u][:2]==(a,b)); need.append((b,a%4,(own+(c=='L'))%2))
def ok(prev):
    return all(sum(cnt.get((b-db,(a-da)%4),0) for da,db in prev)%2==n for b,a,n in need)
res=[]
M=8
moves=[(da,db) for da in range(4) for db in range(-M,M+1)]
for m1 in moves:
    for m2 in moves:
        s=m1[1]+m2[1]
        if s<=0: continue
        g=True
        for ms in ((m1,m2),(m2,m1)):   # last move first
            da=db=0;prev=[]
            for k in range(60):
                m=ms[k%2]; da-=m[0]; db-=m[1]; 
                if -4<=db<=4: prev.append((da%4,db))
            if not ok(prev): g=False;break
        if g: res.append((m1,m2,s/2))
for r in res: print(r)
print(len(res), 'speed2:',sum(r[2]==2 for r in res),'speed1:',sum(r[2]==1 for r in res))
