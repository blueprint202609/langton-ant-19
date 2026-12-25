#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define N 9000
static unsigned char *g;
int main(){int n;g=malloc((long)N*N);int id=0;while(scanf("%d",&n)==1){memset(g,0,(long)N*N);long B=n;for(int i=0;i<n;i++){int x,y;scanf("%d%d",&x,&y);g[(long)(y+N/2)*N+x+N/2]=1;}
 int x=0,y=0,dx=0,dy=1;long R=0,D=0;id++;printf("%d (%d cells)",id,n);double r1=0,t1=0;
 for(long t=1;t<=100000000;t++){unsigned char*p=&g[(long)(y+N/2)*N+x+N/2];int nx;if(*p){nx=-dy;dy=dx;dx=nx;B--;*p=0;}else{nx=dy;dy=-dx;dx=nx;B++;*p=1;}x+=dx;y+=dy;
  if(abs(x)>R)R=abs(x);if(abs(y)>R)R=abs(y);
  if(t==1000000||t==10000000||t==100000000)printf("  t=%.0e R/sqrt=%.4f B/sqrt=%.3f",(double)t,R/sqrt(t),B/sqrt(t));
  if(t==25000000){r1=R;t1=t;} if(t==100000000)printf(" slopeR=%.4f",(R-r1)/(sqrt(t)-sqrt(t1)));}
 puts("");}}
