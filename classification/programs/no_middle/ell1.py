# ℓ=1、後ろの自由な列 x=-1 は上下に無限。ただ1本の無限の枝(黒い列に沿って南へ下る通路)から分かれる部分木を調べる。
# 各部分木について、分かれた点からの上下の到達範囲と、前線の最大の前進を記録する。
import sys
sys.setrecursionlimit(1000000)
L=1; DX=[0,1,0,-1];DY=[1,0,-1,0]
res=[]
def sub(board,known,x,y,d,H,stats):
    while True:
        if x<0 and (x,y) not in known:
            for c in (0,1):
                b2=dict(board); k2=set(known); k2.add((x,y))
                if c: b2[(x,y)]=1
                sub(b2,k2,x,y,d,H,stats)
            return
        b=board.get((x,y),0); board[(x,y)]=b^1
        d=(d+(3 if b else 1))%4; x+=DX[d]; y+=DY[d]
        stats['ymin']=min(stats['ymin'],y); stats['ymax']=max(stats['ymax'],y)
        if x>H: H=x
        if x<H-L: stats['N']=max(stats['N'],H); return
        if H>L:  # 自由なマスに届かない。決まった動き: ここでは深さ1を超えるまで進める(ハイウェイは深さ5以上なので現れない)
            pass
        if abs(y)>10**4: raise Exception('far')
# 通路をたどる
board={}; known=set(); x,y,d,H=0,0,1,0
k=0; out=[]
while k<60:
    if x<0 and (x,y) not in known:
        # 白を選んだ部分木
        st={'ymin':y,'ymax':y,'N':-1}
        b2=dict(board); k2=set(known); k2.add((x,y)); sub(b2,k2,x,y,d,H,st)
        out.append((y,st['ymax']-y,y-st['ymin'],st['N']))
        known.add((x,y)); board[(x,y)]=1; k+=1; continue
    b=board.get((x,y),0); board[(x,y)]=b^1; d=(d+(3 if b else 1))%4; x+=DX[d]; y+=DY[d]
    if x>H: H=x
    assert x>=H-L
print('分かれ目のy, 上へ届く量, 下へ届く量, 前線の最大の前進')
for o in out[:8]: print(o)
print('...'); 
for o in out[-4:]: print(o)
print('上へ届く量の最大',max(o[1] for o in out),'N の最大',max(o[3] for o in out), 'すべて同じ形か', len(set(o[1:] for o in out[2:])))
