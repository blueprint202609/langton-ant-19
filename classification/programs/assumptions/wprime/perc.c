// 周期 p の重ね方 (ずれ δ_1..δ_p、δa は 0..3、δb は -D..D) をすべて調べる。per.py の C 版。
#include <stdio.h>
#include <stdlib.h>
#include "masks.h"
int p,D,na; int da[16],db[16];
long found=0, tried=0;
int check(){
  int G=0; for(int i=0;i<p;i++) G+=db[i];
  if(G<=0) return 0;
  int K=p*(p*D+12)/G+2*p+4; int n=K+p;
  static int A[4096],B[4096];
  // 位置: 添字 K が壁0
  A[K]=0;B[K]=0;
  for(int k=0;k<p-1;k++){A[K+k+1]=(A[K+k]+da[k])&3;B[K+k+1]=B[K+k]+db[k];}
  for(int k=0;k>-K;k--){int i=((k-1)%p+p)%p; A[K+k-1]=(A[K+k]-da[i]+4)&3;B[K+k-1]=B[K+k]-db[i];}
  for(int k=0;k<p;k++){
    unsigned v=0; int ak=A[K+k],bk=B[K+k];
    for(int j=0;j<K+k;j++){int d=B[j]-bk; if(d<-4||d>4) continue; v^=MASK[(A[j]-ak+4)&3][d+4];}
    if(v!=RHS) return 0;
  }
  return 1;
}
int canon(){ // 巡回のうち辞書順最小だけ数える
  for(int s=1;s<p;s++){
    for(int i=0;i<p;i++){int x=da[(i+s)%p]*100+db[(i+s)%p]+50, y=da[i]*100+db[i]+50; if(x<y) return 0; if(x>y) break;}
  }
  return 1;
}
void rec(int i){
  if(i==p){ if(!canon()) return; tried++; if(check()){found++; int G=0; printf("  ");for(int k=0;k<p;k++){printf("(%d,%d)",da[k],db[k]);G+=db[k];} printf("  速さ %.4f\n",(double)G/p);} return;}
  for(int a=0;a<4;a++) for(int b=-D;b<=D;b++){da[i]=a;db[i]=b;rec(i+1);}
}
int main(int c,char**v){p=atoi(v[1]);D=atoi(v[2]);rec(0);printf("p=%d D=%d: 調べた列 %ld、正しい列 %ld\n",p,D,tried,found);}
