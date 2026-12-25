// 実際の軌道での N(ℓ): 前線(4方向それぞれ)の更新 i ごとに、前の更新からの最大の深さ d_i を記録し、
// d_i <= ℓ の更新が何回続くかの最大を数える。はじめの黒から m マス以上外の更新だけ。
// 入力: name n x y h cells... (渦の配置)。または "rand S runs" で乱数の配置(ハイウェイの前だけ)。
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define N 4096
static uint8_t g[N*N]; static uint8_t turn[1<<23]; static int dep[4][N]; static int gap[4][N]; static long lastt[4]; static long when[4][N];
static const int LS[8]={1,2,3,4,6,8,16,32};
static int best[8]; static const int SS[8]={9,17,25,33,49,65,81,89}; static int bestg[8];
static uint64_t s; static inline uint64_t rn(){ s^=s<<13; s^=s>>7; s^=s<<17; return s; }
static int H0=0; static void runone(long T,int px0,int margin,long cut){ // cut: この歩より前の更新だけ数える
  const int D[4]={N,1,-N,-1}; long p=(long)(N/2)*N+N/2; int hd=H0; int rec[4]={0,0,0,0}, mx[4]={0,0,0,0}; int nrec[4]={0}; for(int a=0;a<4;a++)lastt[a]=0;
  for(long t=0;t<T;t++){ uint8_t q=g[p]; g[p]=q^1; if(t<(1<<23))turn[t]=q; hd=(hd+1+2*q)&3; p+=D[hd];
    int X=(int)(p%N)-N/2, Y=(int)(p/N)-N/2; int pr[4]={X,Y,-X,-Y};
    if(X>N/2-4||X<-N/2+4||Y>N/2-4||Y<-N/2+4) break;
    for(int a=0;a<4;a++){ int d=rec[a]-pr[a]; if(d>mx[a])mx[a]=d; if(pr[a]>rec[a]){ rec[a]=pr[a]; if(rec[a]>px0+margin && t<cut && nrec[a]<N){ dep[a][nrec[a]]=mx[a]; gap[a][nrec[a]]=(int)(t+1-lastt[a]); nrec[a]++; } lastt[a]=t+1; mx[a]=0; } } }
  for(int a=0;a<4;a++) for(int k=0;k<8;k++){ int run=0; for(int i=0;i<nrec[a];i++){ if(dep[a][i]<=LS[k]){ run++; if(run>best[k])best[k]=run; } else run=0; }
    for(int k=0;k<8;k++){ int run=0; for(int i=0;i<nrec[a];i++){ if(gap[a][i]<=SS[k]){ run++; if(run>bestg[k])bestg[k]=run; } else run=0; } } } }
int main(int c,char**v){
  if(c>1 && !strcmp(v[1],"rand")){ int S=atoi(v[2]),R=atoi(v[3]); long T=1<<23;
    for(int z=0;z<R;z++){ s=0x9E3779B97F4A7C15ull*(z+7)+S; for(int i=0;i<10;i++)rn(); memset(g,0,sizeof g);
      for(int y=0;y<S;y++)for(int x=0;x<S;x++) g[(N/2-S/2+y)*N+N/2-S/2+x]=rn()&1;
      // 先にハイウェイの始まりを求める
      const int D[4]={N,1,-N,-1}; long p=(long)(N/2)*N+N/2; int hd=0; long n=0;
      for(;n<T;n++){ uint8_t q=g[p]; turn[n]=q; g[p]=q^1; hd=(hd+1+2*q)&3; p+=D[hd]; int X=(int)(p%N)-N/2,Y=(int)(p/N)-N/2; if(abs(X)>N/2-4||abs(Y)>N/2-4){n++;break;} }
      long k=n-104; while(k>0 && turn[k-1]==turn[k-1+104]) k--; long t0=k;
      memset(g,0,sizeof g); s=0x9E3779B97F4A7C15ull*(z+7)+S; for(int i=0;i<10;i++)rn(); for(int y=0;y<S;y++)for(int x=0;x<S;x++) g[(N/2-S/2+y)*N+N/2-S/2+x]=rn()&1;
      runone(t0,S/2,4,t0-1); }
    printf("rand S=%d runs=%d",S,R); }
  else { static char nm[256]; int n,x,y,h; long T=atol(v[1]); int cnt=0;
    while(scanf("%255s %d %d %d %d",nm,&n,&x,&y,&h)==5){ memset(g,0,sizeof g); int ext=0; for(int i=0;i<n;i++){int a,b; scanf("%d %d",&a,&b); g[(size_t)(b-y+N/2)*N+a-x+N/2]=1; if(abs(a-x)>ext)ext=abs(a-x); if(abs(b-y)>ext)ext=abs(b-y);} 
      H0=h&3;
      runone(T,ext,40,T); cnt++; }
    printf("spirals=%d T=%ld",cnt,T); }
  for(int k=0;k<8;k++) printf(" N(%d)=%d",LS[k],best[k]); for(int k=0;k<8;k++) printf(" Nt(%d)=%d",SS[k],bestg[k]); printf("\n"); }
