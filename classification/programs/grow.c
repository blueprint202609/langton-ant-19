// long plain runs: R(t) (sup distance from start), box w,h, black count at checkpoints t = T0*2^k ; stdin: name n x y h cells...
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 8192
static uint8_t g[(size_t)N*N];
int main(int c,char**v){ long T0=atol(v[1]); int K=atoi(v[2]); static char nm[256]; int n,x,y,h; const int S[4]={N,1,-N,-1};
 while(scanf("%255s %d %d %d %d",nm,&n,&x,&y,&h)==5){ memset(g,0,sizeof g); long B=n; int O=N/2; for(int i=0;i<n;i++){int a,b; if(scanf("%d %d",&a,&b)!=2)return 1; g[(size_t)(b-y+O)*N+a-x+O]=1;}
  long p=(long)O*N+O; int x0=O,x1=O,y0=O,y1=O; long t=0,next=T0; printf("%s",nm); int k=0,out=0;
  while(k<K){ long e=next; for(;t<e;){ long m=t+32<e?t+32:e; for(;t<m;t++){ uint8_t q=g[p]; g[p]=q^1; B+=1-2*q; h=(h+1+2*q)&3; p+=S[h]; int a=p&(N-1); int b=p>>13; if(a<x0)x0=a; if(a>x1)x1=a; if(b<y0)y0=b; if(b>y1)y1=b; } if(x0<40||y0<40||x1>N-40||y1>N-40){out=1;break;} } if(out)break;
    int R=O-x0; if(x1-O>R)R=x1-O; if(O-y0>R)R=O-y0; if(y1-O>R)R=y1-O; printf(" %ld:%d:%d:%d:%ld",t,R,x1-x0+1,y1-y0+1,B); k++; next*=4; }
  printf("%s\n",out?" OUT":""); fflush(stdout); } }
