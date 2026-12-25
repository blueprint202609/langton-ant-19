# 実際の渦を土台にする。盤面を時刻 t0 で止め、辺の帯の位置を壁から求める。
import sys, os, json
ROOT=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../..')
sys.path.insert(0,ROOT); import ant   # programs/ の ant.py と libsim.so
def board(n):
    "boards.json の、番号 n の配置"
    return next(b for b in json.load(open(ROOT+'/boards.json')) if b['n']==n)
Bset={(0,-3),(1,-3),(2,-4),(2,-3),(2,-2),(3,-4),(3,-3),(3,-2)}
def rot(v,k):
    x,y=v
    for _ in range(k%4): x,y=-y,x
    return (x,y)
def board10(i=0):
    l=open(ROOT+'/../results/recheck/ten/boards.txt').read().split('\n')[i]
    v=list(map(int,l.split())); return [(v[j],v[j+1]) for j in range(1,len(v),2)]
def walls_of(t,px,py,k=4):
    out=[]
    for s,c in ant.runs(t,k):
        e=s+32*c
        d=(int(px[s+32]-px[s]),int(py[s+32]-py[s]))
        kk=next(k for k in range(4) if rot((-4,0),k)==d)
        p=(int(px[s]),int(py[s]))
        can=[rot((int(px[j])-p[0],int(py[j])-p[1]),-kk) for j in range(s,e)]
        out.append(dict(s=s,e=e,d=d,k=kk,p=p,lo=min(c[0] for c in can),hi=max(c[0] for c in can)))
    return out
def rel(w1,w2):
    "壁 w2 の枠を、w1 の標準の座標で"
    x,y=rot((w2['p'][0]-w1['p'][0],w2['p'][1]-w1['p'][1]),-w1['k'])
    return (x%4,y)
def to_plane(w,c):
    x,y=rot(c,w['k']); return (x+w['p'][0],y+w['p'][1])
def to_can(w,c):
    return rot((c[0]-w['p'][0],c[1]-w['p'][1]),-w['k'])
if __name__=='__main__':
    cells=board10(0)
    t,fin,(px,py)=ant.run(cells,400000,(0,0,0),pos=True)
    print(len(t),ant.highway(t))
    W=walls_of(t,px,py)
    print(len(W))
    # 同じ向きの、続く壁の枠の差
    from collections import Counter
    c=Counter(); last={}
    for w in W:
        if w['d'] in last: c[rel(last[w['d']],w)]+=1
        last[w['d']]=w
    print(c.most_common(8))
    print(W[-6:])
