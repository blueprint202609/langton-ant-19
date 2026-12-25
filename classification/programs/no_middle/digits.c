// 桁を書く道を n 本の切り口まで作り、東向きと北向きの記録の衝突を調べる(記録は64ビットのハッシュと長さ)。
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static long S[8]; static int NS;
static long digit(long c,int k){ return (c/S[k])%(S[k+1]/S[k]); }
static long G(long c,int k){ long s=0; for(int i=0;i<=k;i++) s+=digit(c,i); return s; }
typedef struct { uint64_t h; uint32_t len; int32_t prev; } Hist;
static Hist *E_, *Nr; static long nE, nN;
// 東: 現在の記録 -> 切り口 を開番地ハッシュで
#define HS (1u<<25)
static uint64_t *tk; static int32_t *tv;
static int hashfind(uint64_t key){ uint32_t i=(uint32_t)(key*0x9E3779B97F4A7C15ull>>39)&(HS-1); while(tv[i]>=0){ if(tk[i]==key) return i; i=(i+1)&(HS-1);} return i; }
static long x=0,y=0,steps=0,eastcoll=0,northcoll=0,maxy=0; static long tau_n=-1, target;
static uint64_t mix(uint64_t h,long v,uint32_t len){ h^= (uint64_t)(v+1000003)*0xD6E8FEB86659FD93ull + len; h*=0x9E3779B97F4A7C15ull; h^=h>>29; return h; }
static void north_cross(long c,long xx){ // y=c を北向きに横切った。記録は x の差
  if(c<0) return; if(c>=nN) { fprintf(stderr,"row overflow\n"); exit(1);} Hist*r=&Nr[c];
  if(r->len==0){ r->len=1; r->h=0x1234; r->prev=(int32_t)xx; } else { r->h=mix(r->h,xx-r->prev,r->len); r->len++; r->prev=(int32_t)xx; }
  for(long d=0; d<nN; d++) if(d!=c && Nr[d].len==r->len && Nr[d].h==r->h){ northcoll++; break; } }
static void go(int dx,int dy){
  if(dx==1 && x>=0){ long c=x; Hist*e=&E_[c]; uint64_t key;
     if(e->len==0){ e->len=1; e->h=0xABCD; e->prev=(int32_t)y; } else { e->h=mix(e->h,y-e->prev,e->len); e->len++; e->prev=(int32_t)y; }
     key=e->h ^ ((uint64_t)e->len<<56); int i=hashfind(key);
     if(tv[i]>=0 && tv[i]!=c){ long d=tv[i]; Hist*f=&E_[d]; uint64_t kd=f->h ^ ((uint64_t)f->len<<56); if(kd==key) eastcoll++; }
     tk[i]=key; tv[i]=(int32_t)c; }
  if(dy==1) north_cross(y,x);
  x+=dx; y+=dy; steps++; if(y>maxy)maxy=y; if(x==target && tau_n<0) tau_n=steps; }
static void toh(long h){ while(y<h) go(0,1); while(y>h) go(0,-1); }
int main(int argc,char**argv){ long n=atol(argv[1]); target=n; S[0]=1;S[1]=2; NS=2; while(S[NS-1]<4*n){S[NS]=S[NS-1]*S[NS-1]; NS++;}
  E_=calloc(n+2,sizeof(Hist)); nN=4096; Nr=calloc(nN,sizeof(Hist)); tk=malloc(sizeof(uint64_t)*HS); tv=malloc(sizeof(int32_t)*HS); memset(tv,-1,sizeof(int32_t)*HS);
  for(long c=0;c<n;c++){ toh(0); go(1,0); int k=0; while(k+1<NS && (c+1)%S[k]==0){ long a=c+1-S[k]; while(x>a) go(-1,0); for(long cc=a;cc<=c;cc++){ toh(G(cc,k)); go(1,0);} k++; } }
  double ll=log2(log2((double)n));
  printf("n=%ld 歩数=%ld τ(n)=%ld τ/(n·log2log2 n)=%.3f 最大の高さ=%ld 東の衝突=%ld 北の衝突=%ld\n",n,steps,tau_n,tau_n/(n*ll),maxy,eastcoll,northcoll); }
