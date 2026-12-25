from ant import *
from PIL import Image,ImageDraw,ImageFont
import json
F=lambda s:ImageFont.truetype('/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf',s)
INK=(32,36,44);GREY=(196,201,209);BLUE=(29,105,196);RED=(200,60,50);BG=(255,255,255)
def panel(cells,start,T,title,sub,S=620,lap=None,mark=None,box=None,col=BLUE):
    t,f,(px,py),b=run(cells,T,start,pos=True,board=True)
    xs=[c[0] for c in b]; ys=[c[1] for c in b]; x0,x1,y0,y1=box or (min(xs),max(xs),min(ys),max(ys)); n=max(x1-x0,y1-y0)+7
    im=Image.new('RGB',(n,n),BG); ox=(n-(x1-x0))//2-x0; oy=(n-(y1-y0))//2-y0; p=im.load()
    q=lambda x,y:(x+ox,n-1-(y+oy))
    def put(x,y,c):
        a,d=q(x,y)
        if 0<=a<n and 0<=d<n: p[a,d]=c
    for c in b: put(*c,(150,156,166))
    if lap:
        for i in range(max(0,len(px)-lap),len(px)): put(int(px[i]),int(py[i]),col)
    im=im.resize((S,S),Image.NEAREST if n<=S else Image.LANCZOS); 
    if mark:
        d=ImageDraw.Draw(im); a,c=q(*mark); k=S/n; d.ellipse((a*k-11,c*k-11,a*k+13,c*k+13),outline=RED,width=4)
    out=Image.new('RGB',(S,S+92),BG); out.paste(im,(0,92)); d=ImageDraw.Draw(out); d.text((4,8),title,font=F(27),fill=INK); d.text((4,50),sub,font=F(18),fill=(90,96,106)); return out
B={b['name']:b for b in json.load(open('boards.json'))}
c12=[tuple(c) for c in B['12']['cells']]; L=B['first-594']; cL=[tuple(c) for c in L['cells']]
a=analyse(run(c12,90000)[0]); 
def laplen(cells,st,T):
    x=check(run(cells,T,st)[0]); return sum(32*e['wall']+e['len'] for e in x['cl'])//x['laps']
J=json.load(open('../examples/c-order.json')); cj=[tuple(c) for c in J['black']]; sj=(*J['ant'],J['heading'])
O=json.load(open('../examples/outside-162.json')); co=[tuple(c) for c in O['black']]; so=(*O['ant'],O['heading'])
# choose the moment just before the ring reaches the leftover square
t,f,(px,py)=run(co,40000,so,pos=True); z=(-14,21); hits=[i for i in range(len(t)) if (px[i],py[i])==z]; print('visits of z',hits[:6])
P=[panel(c12,(0,0,0),30000,'(1) correct ring: a spiral','12 cells (Cai); four left corners',lap=laplen(c12,(0,0,0),30000)),
   panel(cL,tuple(L['start']),60000,'(2) correct ring: an L-shaped spiral','594 cells (Muller); 5 left corners, 1 inward',lap=laplen(cL,tuple(L['start']),60000)),
   panel(cj,sj,363500,'(3) wrong order: the highway','looks like a spiral for 19 laps; highway from step 361,513',lap=2100,col=RED),
   panel(co,so,hits[1]-1,'(4) a cell left outside (red circle)','the ring hits it and breaks; highway from step 19,842',lap=1100,mark=z)]
W=Image.new('RGB',(620*2+60,712*2+50),BG)
for i,q in enumerate(P): W.paste(q,(10+(i%2)*(640),10+(i//2)*732))
W=W.quantize(64); W.save('../rings.png',optimize=True); print(W.size)
