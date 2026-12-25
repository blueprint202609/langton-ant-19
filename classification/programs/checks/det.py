# 補題Bの検査: 直前 Q=5m 個の状態が同じなら次の状態も同じか。違う配置どうし、違う周どうしで比べる
import collections,itertools
seqs=collections.defaultdict(list);M={}
for i in range(4):
    for l in open(f'st{i}.txt'):
        _,b,m,h,dx,dy,a=l.split(); seqs[b].append((h,dx,dy)); M[b]=int(m)
F={};src={};conf=0;pairs=0;A=set()
for b,s in seqs.items():
    m=M[b];Q=5*m
    for j in range(Q,len(s)):
        key=(m,tuple(s[j-Q:j])); 
        if key in F:
            pairs+=1; conf+= F[key]!=s[j]
            if src[key]!=b:A.add(b)
        else:F[key]=s[j];src[key]=b
print('boards',len(seqs),'keys',len(F),'repeats',pairs,'conflicts',conf,'boards agreeing with another board',len(A))
