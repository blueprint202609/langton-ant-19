// 黒が有限個の乱数配置で、ハイウェイになる前に、はじめの黒の外で「速く」遠ざかる場面があるか。
// 一辺 S の正方形に密度1/2の黒。T 歩動かし、104歩周期の尾からハイウェイの始まり t0 を求める。
// t0 より前に限り、r >= S で (τ(r+h)-τ(r))/r の最小を記録する。
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define N 4096
static uint8_t g[N*N]; static uint8_t turn[1<<22]; static long tau[N];
static uint64_t s; static inline uint64_t rn(){ s^=s<<13; s^=s>>7; s^=s<<17; return s; }
int main(int c,char**a){ int S=atoi(a[1]), runs=atoi(a[2]), h=atoi(a[3]); long T=1<<22; const int D[4]={N,1,-N,-1};
 double worst=1e9; int wz=-1,wr=0; long wt0=0; int nobig=0, nohw=0; double hist[6]={0}; // 比 <1,<2,<4,<8,<16,それ以上
 for(int z=0;z<runs;z++){ s=0x9E3779B97F4A7C15ull*(z+1)+S; for(int i=0;i<10;i++)rn(); memset(g,0,sizeof g);
  for(int y=0;y<S;y++)for(int x=0;x<S;x++) g[(N/2-S/2+y)*N+N/2-S/2+x]=rn()&1;
  long p=(long)(N/2)*N+N/2; int hd=0,R=0; long t; memset(tau,0,sizeof tau); tau[0]=0;
  for(t=0;t<T;t++){ uint8_t q=g[p]; turn[t]=q; g[p]=q^1; hd=(hd+1+2*q)&3; p+=D[hd]; int e=abs((int)(p%N)-N/2),f=abs((int)(p/N)-N/2); if(f>e)e=f; if(e>R){R=e;tau[R]=t+1; if(R>N/2-4){t++;break;}} }
  long n=t; long t0=n; // 尾が104周期になる最初の位置
  while(t0>104 && turn[t0-1]==turn[t0-1+104 < n ? t0-1+104 : t0-1]) { if(t0-1+104>=n) break; t0--; }
  { long k=n-104; while(k>0 && turn[k-1]==turn[k-1+104]) k--; t0=k; }
  if(n-t0<104*50){ nohw++; continue; }
  int big=0; double m=1e9; int mr=0;
  for(int r=S;r+h<=R;r++){ if(tau[r+h]>t0) break; big=1; double v=(double)(tau[r+h]-tau[r])/r; if(v<m){m=v;mr=r;}
     int b=v<1?0:v<2?1:v<4?2:v<8?3:v<16?4:5; hist[b]++; }
  if(!big){nobig++;continue;}
  if(m<worst){worst=m;wz=z;wr=mr;wt0=t0;} }
 printf("S=%d runs=%d h=%d ハイウェイにならず=%d 黒の外で決着前の記録なし=%d 最小の比=%.3f (run %d, r=%d, 始まり %ld) 分布 <1:%g <2:%g <4:%g <8:%g <16:%g 以上:%g\n",S,runs,h,nohw,nobig,worst,wz,wr,wt0,hist[0],hist[1],hist[2],hist[3],hist[4],hist[5]); }
