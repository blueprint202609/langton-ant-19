// N_h(ℓ): 記録の瞬間から始める。アリは (0,y0) で東向き。x>=0 はすべて白((c): 前線の列とその先はまだ誰も訪れていない)。
// 後ろの x=-ℓ..-1, y=0..h-1 の色は自由(段階0)。それ以外は白。
// 「後戻りが ℓ を超える」まで、前線がいくつ進むか。平行移動(同じ形が前線とともにずれてくり返す)になったものは除く。
// 上下には制限なし。自由なマスを読むと枝分かれ。前線が ℓ+1 進むと自由なマスには届かず、決まった動きになる。
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W 2048
#define OX 64
#define OY 1024
static uint8_t g[W*W]; static int L,Hh; static long CAP;
static const int DX[4]={0,1,0,-1}, DY[4]={1,0,-1,0};
static uint8_t kn[W*W]; static int M; static long aborts=0; static int maxy=0;
static long leaves,viol,trans,unres,best=-1,bestT=-1; static long hist[256];
static int *ulog; static long un=0;
// 列ごとの多項式ハッシュ
static const uint64_t P=(1ull<<61)-1;
static uint64_t mulm(uint64_t a,uint64_t b){ __uint128_t r=(__uint128_t)a*b; uint64_t lo=(uint64_t)(r&P), hi=(uint64_t)(r>>61); uint64_t s=lo+hi; if(s>=P)s-=P; return s; }
static uint64_t pw[W], ipw[W], cw[256]; static uint64_t ch[W];
static void flip(int x,int y){ int i=(y+OY)*W+x+OX; g[i]^=1; uint64_t v=pw[y+OY]; if(g[i]) { ch[x+OX]+=v; if(ch[x+OX]>=P)ch[x+OX]-=P; } else { ch[x+OX]+=P-v; if(ch[x+OX]>=P)ch[x+OX]-=P; } }
static uint64_t *tk; static int *tv; static uint32_t *tg; static uint32_t gen=0; static long TS=1<<16;
static uint64_t whash(int H,int ax,int ay,int d){ uint64_t h=0; for(int j=0;j<=L;j++){ h=mulm(h,1000003)+ch[H-L+j+OX]; if(h>=P)h-=P; } h=mulm(h,ipw[ay+OY]); h^=((uint64_t)(ax-H+L)*4+d)<<1; return h|1; }
static int bestStart[4];
static void det(int x,int y,int d,int H,int y0){ gen++; long steps=0; int lastH=-1;
  for(;;){ if(H>lastH){ uint64_t k=whash(H,x,y,d); long i=k&(TS-1); while(tg[i]==gen && tk[i]!=k) i=(i+1)&(TS-1);
      if(tg[i]==gen){ trans++; leaves++; return; } tg[i]=gen; tk[i]=k; tv[i]=H; lastH=H; }
    int b=g[(y+OY)*W+x+OX]; flip(x,y); ulog[un++]=(y+OY)*W+x+OX; d=(d+(b?3:1))&3; x+=DX[d]; y+=DY[d]; if(x>H)H=x;
    if(x<H-L){ viol++; leaves++; if(H>best){best=H; bestStart[0]=y0;} if(H<256)hist[H]++; return; }
    if(++steps>CAP || x>W-OX-4 || y<-OY+4 || y>W-OY-4){ unres++; leaves++; if(H>bestT)bestT=H; return; } } }
static void undo(long m){ while(un>m){ int i=ulog[--un]; int x=i%W-OX, y=i/W-OY; flip(x,y);} }
static void run(int x,int y,int d,int H,int y0){
  for(;;){ if(H>L){ det(x,y,d,H,y0); return; }
    if(x<0 && !kn[(y+OY)*W+x+OX]){ int ii=(y+OY)*W+x+OX; if(abs(y)>maxy)maxy=abs(y);
      if(abs(y)>M){ aborts++; leaves++; return; }
      for(int c=0;c<2;c++){ long m=un; kn[ii]=1; if(c){ flip(x,y); ulog[un++]=ii; } run(x,y,d,H,y0); undo(m); kn[ii]=0; } return; }
    int b=g[(y+OY)*W+x+OX]; flip(x,y); ulog[un++]=(y+OY)*W+x+OX; d=(d+(b?3:1))&3; x+=DX[d]; y+=DY[d]; if(x>H)H=x;
    if(x<H-L){ viol++; leaves++; if(H>best){best=H;bestStart[0]=y0;} if(H<256)hist[H]++; return; } } }
int main(int c,char**v){ L=atoi(v[1]); Hh=atoi(v[2]); CAP=c>3?atol(v[3]):2000000;
  ulog=malloc(sizeof(int)*(1<<27)); tk=malloc(8*TS); tv=malloc(4*TS); tg=calloc(TS,4);
  pw[0]=1; for(int i=1;i<W;i++) pw[i]=mulm(pw[i-1],0x5bd1e995u); // 逆元
  uint64_t inv=1,b=0x5bd1e995u,e=P-2; while(e){ if(e&1)inv=mulm(inv,b); b=mulm(b,b); e>>=1;} ipw[0]=1; for(int i=1;i<W;i++) ipw[i]=mulm(ipw[i-1],inv);
  M=Hh; { un=0; run(0,0,1,0,0); undo(0); }
  printf("上下に無限の自由な帯 打ち切り|y|>%d: 打ち切った枝=%ld 読んだ自由なマスの最大|y|=%d ",M,aborts,maxy); printf("ℓ=%d h=%d 葉=%ld 深く戻る=%ld 平行移動=%ld 未決=%ld  深く戻る前の最大の前進 N=%ld (未決の中の最大=%ld) 分布:",L,Hh,leaves,viol,trans,unres,best,bestT);
  for(int i=0;i<=best && i<256;i++) printf(" %ld",hist[i]); printf("\n"); }
