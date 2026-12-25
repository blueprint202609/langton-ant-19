# ハイウェイの、東向き前線からの後戻りの深さ(はじめの黒から十分外で)
B=set(); x=y=0; d=0; DX=[0,1,0,-1];DY=[1,0,-1,0]
rec={a:-10**9 for a in range(4)}; mx={a:0 for a in range(4)}; dep={a:[] for a in range(4)}
for t in range(30000):
    b=(x,y) in B; d=(d+(3 if b else 1))%4; B^={(x,y)}; x+=DX[d]; y+=DY[d]
    pr=[x,y,-x,-y]
    for a in range(4):
        if rec[a]-pr[a]>mx[a]: mx[a]=rec[a]-pr[a]
        if pr[a]>rec[a]:
            rec[a]=pr[a]
            if t>15000: dep[a].append(mx[a])
            mx[a]=0
print({a:(max(dep[a]) if dep[a] else None, len(dep[a])) for a in range(4)}, x,y)
