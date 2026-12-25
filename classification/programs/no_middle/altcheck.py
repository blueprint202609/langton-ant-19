# 道がアリの軌道かどうかの3条件を数える: (a) 毎歩90度曲がる (b) 同じマスでの曲がり方が訪問ごとに交互 (c) 初めて踏むマスで左に曲がる回数
def stats(P):
    a=b=c=0; last={}; n=0
    for i in range(1,len(P)-1):
        p,q,r=P[i-1],P[i],P[i+1]; d1=(q[0]-p[0],q[1]-p[1]); d2=(r[0]-q[0],r[1]-q[1])
        cr=d1[0]*d2[1]-d1[1]*d2[0]; n+=1
        if cr==0: a+=1; continue
        t='L' if cr>0 else 'R'
        if q in last:
            if last[q]==t: b+=1
        elif t=='L': c+=1
        last[q]=t
    return n,a,b,c
import comb, digits
P=comb.build(1000,23); print('命題5の道 歩数 %d: 曲がらない %d, 交互でない %d, 初訪問で左 %d'%stats(P))
P=digits.build(3000); print('桁を書く道 歩数 %d: 曲がらない %d, 交互でない %d, 初訪問で左 %d'%stats(P))
