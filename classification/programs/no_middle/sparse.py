# 黒が無限個なら、ハイウェイ型でないのに速さが0にならない例:幅はほとんど1、2の累乗番目だけ広い
from cone import *
J=400; ns=[1]+[ (int(j**.5)+1 if j&(j-1)==0 else 1) for j in range(1,J)]
m=run(ns)
for i in (50,100,200,400,600,len(m)-1): t,R=m[i]; print('層',i+1,'t',t,'R',R,'R/t %.4f'%(R/t))
