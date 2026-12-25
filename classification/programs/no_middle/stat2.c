// 842配置の統計: name n x y h cells.. ; T歩。出力: t, D(訪れたマス), R, 最大訪問回数, 充填率, (後半)最大の「前に踏んでからの歩数」/(16√t), min (τ(r+4)-τ(r))/r (r>=r0), 発見上界の余裕の最小
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#define N 4096
static uint8_t g[(size_t)N*N]; static uint32_t v[(size_t)N*N]; static uint32_t last[(size_t)N*N]; static uint16_t lp[(size_t)N*N];
int main(int c,char**a){ long T=atol(a[1]); int r0=c>2?atoi(a[2]):200; static char nm[256]; int n,x,y,h; const int S[4]={N,1,-N,-1}; static long tau[N];
 while(scanf("%255s %d %d %d %d",nm,&n,&x,&y,&h)==5){ memset(g,0,sizeof g); memset(v,0,sizeof v); memset(last,0,sizeof last); int O=N/2,r00=0;
  for(int i=0;i<n;i++){int p,q; if(scanf("%d %d",&p,&q)!=2)return 1; g[(size_t)(q-y+O)*N+p-x+O]=1; if(abs(p-x)>r00)r00=abs(p-x); if(abs(q-y)>r00)r00=abs(q-y);}
  long p=(long)O*N+O,t=0,D=0; int R=0,out=0; uint32_t M=0; double lag=0; long lap=0; int side=0,mx=0,mn=0; memset(lp,0,sizeof lp); long slack=1L<<60;
  for(;t<T;t++){ if(!v[p])D++; else if(t>T/4){ double L=lap-lp[p]; if(L>lag)lag=L; }
    lp[p]=lap; last[p]=t; if(++v[p]>M)M=v[p]; long s=(t+1+7)/2+2L*n-D; if(s<slack)slack=s;
    uint8_t q=g[p]; g[p]=q^1; h=(h+1+2*q)&3; p+=S[h]; {int X=(int)(p&(N-1))-O; if(X>mx){mx=X; if(side==0){side=1;lap++;}} if(X<mn){mn=X; side=0;}} int e=abs((int)(p&(N-1))-O),f=abs((int)(p/N)-O); int rr=e>f?e:f; if(rr>R){R=rr;tau[R]=t+1; if(R>O-3){out=1;break;}} }
  printf("laps=%ld ",lap); double m=1e18; for(int r=(r0>r00?r0:r00)+1;r+4<=R;r++){ double z=(double)(tau[r+4]-tau[r])/r; if(z<m)m=z; }
  uint32_t M2=0; for(long i=0;i<(long)N*N;i++) if(v[i]>M2)M2=v[i];
  printf("%s %d %ld %ld %d V=%.4f fill=%.4f Vfill=%.4f maxvisit=%u lag=%.3f min4=%.2f slack=%ld%s\n",nm,n,t,D,R,(double)t/D,D/((2.0*R+1)*(2.0*R+1)),(double)t/((2.0*R+1)*(2.0*R+1)),M2,lag,m,slack,out?" OUT":""); fflush(stdout);} }
