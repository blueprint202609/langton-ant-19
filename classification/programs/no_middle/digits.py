# 桁を書く道(アリではない)。尺度 S_0=1, S_1=2, S_{k+1}=S_k^2。
# 切り口 c (x=c の線) が k 番目のブロック(長さ S_k)を閉じたら、そのブロックへ戻って東へ渡り直し、
# 高さ G_k(c)=Σ_{i<=k} digit_i(c) で横切る。記録の k 番目の差は digit_k(c) になる。
import sys, math
S=[1,2]
while S[-1]<10**7: S.append(S[-1]**2)
def digit(c,k):  # 長さ S_k のブロックが、長さ S_{k+1} のブロックの中で何番目か
    return (c//S[k]) % (S[k+1]//S[k])
def G(c,k): return sum(digit(c,i) for i in range(k+1))
def build(n, turning=False):
    P=[(0,0)]; x=y=0
    def go(dx,dy):
        nonlocal x,y; x+=dx;y+=dy; P.append((x,y))
    def toh(h):
        while y<h: go(0,1)
        while y>h: go(0,-1)
    for c in range(n):
        toh(0); go(1,0)                     # 切り口 c の最初の通過(高さ0)
        k=0
        while (c+1)%S[k]==0:
            a=c+1-S[k]
            while x>a: go(-1,0)             # 西へ戻る
            for cc in range(a,c+1):
                toh(G(cc,k)); go(1,0)       # 高さ G_k で渡り直す
            k+=1
    return P
def check(P, axis):
    # axis 0: x=c の前向き(東)の通過、記録は y の差。axis 1: y=c の北向きの通過、記録は x の差
    cur={}; holder={}
    for i in range(len(P)-1):
        a,b=P[i],P[i+1]
        if b[axis]==a[axis]+1 and a[axis]>=0:
            c=a[axis]; other=a[1-axis]
            if c not in cur: key=(); cur[c]=(key,other)
            else:
                key,prev=cur[c]; key=key+(other-prev,); cur[c]=(key,other)
            d=holder.get(key)
            if d is not None and d!=c and cur[d][0]==key: return ('衝突',axis,c,d,i)
            holder[key]=c
    return None
if __name__=='__main__':
    for n in (300,3000,30000,300000):
        P=build(n)
        tau={}
        for t,(x,y) in enumerate(P):
            r=max(abs(x),abs(y))
            if r not in tau: tau[r]=t
        R=max(tau); r=n
        print('n',n,'歩数',len(P)-1,'最大の高さ',max(y for _,y in P),'τ(n)',tau[n],'τ/(n log2log2 n) %.2f'%(tau[n]/(n*math.log2(math.log2(n)))),
              '東の衝突',check(P,0),'北の衝突',check(P,1),flush=True)
