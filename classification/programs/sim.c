// plain Langton ant: white -> right, black -> left. y up, heading 0N 1E 2S 3W
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define N 8192
static uint8_t *g; static const int DX[4]={0,1,0,-1},DY[4]={1,0,-1,0};
static int lo_x,hi_x,lo_y,hi_y;
// returns number of steps done; turns[t]=1 for L. px,py,ph before each step (may be NULL)
long sim(const int*cx,const int*cy,int n,int x,int y,int h,long T,uint8_t*turns,int*px,int*py,int*fin){
  if(!g) g=calloc((size_t)N*N,1);
  int O=N/2; int x0=x+O,x1=x+O,y0=y+O,y1=y+O; for(int i=0;i<n;i++){int a=cx[i]+O,b=cy[i]+O; g[(size_t)b*N+a]=1; if(a<x0)x0=a; if(a>x1)x1=a; if(b<y0)y0=b; if(b>y1)y1=b;}
  int a=x+O,b=y+O; long t=0;
  for(;t<T;t++){ if(a<2||b<2||a>N-3||b>N-3)break; if(px){px[t]=a-O;py[t]=b-O;} uint8_t*q=&g[(size_t)b*N+a]; int v=*q&1; turns[t]=v; *q=v^1; h=(h+1+2*v)&3; a+=DX[h]; b+=DY[h]; if(a<x0)x0=a; if(a>x1)x1=a; if(b<y0)y0=b; if(b>y1)y1=b; }
  lo_x=x0;hi_x=x1;lo_y=y0;hi_y=y1;
  if(fin){fin[0]=a-O;fin[1]=b-O;fin[2]=h;}
  return t; }
// copy black cells of current board into bx,by ; return count; then clear
long blacks(int*bx,int*by,long cap){ long k=0; for(int b=lo_y;b<=hi_y;b++)for(int a=lo_x;a<=hi_x;a++) if(g[(size_t)b*N+a]&1){ if(k<cap){bx[k]=a-N/2;by[k]=b-N/2;} k++; } return k; }
void clear(void){ for(int b=lo_y;b<=hi_y;b++) memset(g+(size_t)b*N+lo_x,0,hi_x-lo_x+1); }
