#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#define N 8192
static uint8_t g[(size_t)N*N], v[(size_t)N*N];
static uint64_t s; static inline uint64_t rn(){ s^=s<<13; s^=s>>7; s^=s<<17; return s; }
// 全面を密度 d/256 の乱数で埋めた背景(有限でない初期配置の模型)。K点で t,R,V=t/D,fill
int main(int c,char**a){ int d=atoi(a[1]), seeds=atoi(a[2]); int K=6; const int S[4]={N,1,-N,-1}; static double LR[16],V[16],F[16],lo[16],hi[16]; int cnt[16]={0}; for(int k=0;k<16;k++)lo[k]=1e9;
 for(int z=0;z<seeds;z++){ s=88172645463325252ull+z*1234567891011ull; for(int i=0;i<20;i++)rn(); for(size_t i=0;i<(size_t)N*N;i+=8){uint64_t q=rn(); for(int j=0;j<8;j++) g[i+j]=((q>>(8*j))&255)<d;} memset(v,0,sizeof v);
  long p=(long)(N/2)*N+N/2,t=0,D=0,nx=10000; int R=0,h=0,k=0;
  while(k<K){ if(!v[p]){v[p]=1;D++;} uint8_t q=g[p]; g[p]=q^1; h=(h+1+2*q)&3; p+=S[h]; t++; int e=abs((int)(p&(N-1))-N/2),f=abs((int)(p/N)-N/2); if(f>e)e=f; if(e>R)R=e; if(R>N/2-3)break;
   if(t==nx){ double u=R/sqrt((double)t); LR[k]+=u; V[k]+=(double)t/D; F[k]+=D/((2.0*R+1)*(2.0*R+1)); if(u<lo[k])lo[k]=u; if(u>hi[k])hi[k]=u; cnt[k]++; k++; nx*=4; } } }
 long t=10000; for(int k=0;k<K;k++,t*=4) if(cnt[k]) printf("d=%d t=%ld n=%d R/sqrt t mean %.3f [%.3f,%.3f] V=%.2f fill=%.3f\n",d,t,cnt[k],LR[k]/cnt[k],lo[k],hi[k],V[k]/cnt[k],F[k]/cnt[k]); }
