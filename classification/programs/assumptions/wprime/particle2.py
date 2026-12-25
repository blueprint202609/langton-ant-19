# 帯の検査を、交わらない帯の数に上限をつけずに、もう一度数える (particle.py は 4 本まで)。
import itertools
B=frozenset([(0,-3),(1,-3),(2,-4),(2,-3),(2,-2),(3,-4),(3,-3),(3,-2)])
def sh(S,da,db): return frozenset(((a+da)%4,b+db) for a,b in S)
W=sh(B,2,2)
cand=[(a,b) for a in range(4) for b in range(-8,9) if not sh(B,a,b)&W and sh(B,a,b)&B]
print('B に触れ、W を避ける帯のずらし', len(cand), cand)
full=0;mix=0;worst=[]
def rec(i,chosen,U):
    global full,mix
    if chosen:
        if (0,0) in chosen:
            assert chosen==[(0,0)]; full+=1
        else:
            used=B-U; made=U-B
            assert used
            assert len(made)<=len(used) and (not made or max(b for a,b in made)<max(b for a,b in used)),(chosen,used,made)
            mix+=1; worst.append((len(used)-len(made), max(b for a,b in used)-(max(b for a,b in made) if made else -99)))
    for j in range(i,len(cand)):
        T=sh(B,*cand[j])
        if T&U: continue
        rec(j+1,chosen+[cand[j]],U|T)
rec(0,[],frozenset())
print('帯だけで B を埋める並び',full,'混ざる並び',mix)
print('(減る余りの数, 下がる最高の行) の最小',min(w[0] for w in worst),min(w[1] for w in worst))
