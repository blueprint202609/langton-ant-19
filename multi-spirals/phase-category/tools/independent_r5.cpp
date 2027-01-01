#include <bits/stdc++.h>
using namespace std;
using ll=long long;
struct P{int x,y,h;};
struct E{int x,y,part;ll t;bool r;};
struct Part{string w;int a,c;P start,after,end;int vx,vy;vector<E> core,period;int dx=0,dy=0;};
struct Tail{E e;int dx,dy,dt;};
struct RayEvent{int u,y,part;ll t;bool r;};
static const string V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
int dxs[]={0,1,0,-1},dys[]={1,0,-1,0};
void move(P &p,bool r){p.h=(p.h+(r?1:3))&3;p.x+=dxs[p.h];p.y+=dys[p.h];}
int parity(int x){return (x%2+2)%2;}
ll floordiv(ll a,ll d){assert(d>0);ll q=a/d,r=a%d;return q-(r<0);}
ll ceildiv(ll a,ll d){return -floordiv(-a,d);}
uint64_t key(int x,int y){return ((uint64_t)(uint32_t)x<<32)|(uint32_t)y;}
int main(int argc,char**argv){
 string seed=argc>1?argv[1]:"cells.txt",form=argc>2?argv[2]:"formula.txt";int rounds=argc>3?atoi(argv[3]):20;
 ifstream f(form);int n;f>>n;assert(n>0);
 vector<Part> A(n);P q{0,0,1};int vx=2,vy=2;ll total=0;int grow=0,turnsum=0;
 int xmin[4],xmax[4],ymin[4],ymax[4];fill(xmin,xmin+4,INT_MAX);fill(ymin,ymin+4,INT_MAX);fill(xmax,xmax+4,INT_MIN);fill(ymax,ymax+4,INT_MIN);
 auto zonev=[](int x,int y){assert(abs(x)==2&&abs(y)==2);return (x>0)*2+(y>0);};
 auto include=[&](P p,int z){xmin[z]=min(xmin[z],p.x);xmax[z]=max(xmax[z],p.x);ymin[z]=min(ymin[z],p.y);ymax[z]=max(ymax[z],p.y);};
 for(int i=0;i<n;i++){
   auto& p=A[i];f>>p.w>>p.a>>p.c;assert(f&&p.a>=0&&(p.c==0||p.c==1));if(p.w=="-")p.w.clear();p.start=q;p.vx=vx;p.vy=vy;int z=zonev(vx,vy);
   auto append=[&](char c,vector<E>& v){assert(c=='R'||c=='L');v.push_back({q.x,q.y,i,total,c=='R'});move(q,c=='R');total++;turnsum+=(c=='R'?1:-1);};
   include(q,z);for(char c:p.w){append(c,p.core);include(q,z);}p.after=q;
   if(p.c){assert(p.a>=1);grow++;P b=q;for(int k=0;k<p.a;k++)for(char c:V){
       if(k==0)append(c,p.period);else{move(q,c=='R');total++;turnsum+=(c=='R'?1:-1);}
     }p.dx=(q.x-b.x)/p.a;p.dy=(q.y-b.y)/p.a;assert(q.h==b.h&&abs(p.dx)+abs(p.dy)==4);P r=b;for(char c:V)move(r,c=='R');assert(r.x-b.x==p.dx&&r.y-b.y==p.dy&&r.h==b.h);assert(q.x==b.x+p.a*p.dx&&q.y==b.y+p.a*p.dy);
      vx+=p.dx;vy+=p.dy;
   }else for(int k=0;k<p.a;k++)for(char c:V){append(c,p.core);include(q,z);}
   p.end=q;
 }
 assert(q.x==2&&q.y==2&&q.h==1&&vx==2&&vy==2);cerr<<"precheck "<<total<<" "<<grow<<" "<<turnsum<<"\n";assert(total==4709060&&grow==20&&turnsum==3532);assert(A.back().c==0);
 int xl=max(xmax[0],xmax[1]),xr=min(xmin[2],xmin[3]);int yl=max(ymax[0],ymax[2]),yr=min(ymin[1],ymin[3]);assert(xl<xr&&yl<yr);
 int cx=xl+(xr-xl)/2,cy=yl+(yr-yl)/2;cerr<<"zones "<<cx<<" "<<cy<<"; steps "<<total<<" growing "<<grow<<" turnsum "<<turnsum<<"\n";
 int winding=0;
 for(int i=0;i<n;i++)if(A[i].c){
    auto&p=A[i];int z=zonev(p.vx,p.vy),w=zonev(p.vx+p.dx,p.vy+p.dy);assert((z^w)==1||(z^w)==2);
    assert(i+1<n&&A[i+1].vx==p.vx+p.dx&&A[i+1].vy==p.vy+p.dy);
    // Each periodic wall has transverse coordinate in one half-plane; its
    // entire extra forward period lies in the destination and entire extra
    // backward period in the source. Outward velocities preserve this.
    auto physicalZone=[&](int x,int y){return (x>=cx)*2+(y>=cy);};
    for(auto e:p.period){assert(physicalZone(e.x,e.y)==z);assert(physicalZone(e.x+(p.a-1)*p.dx,e.y+(p.a-1)*p.dy)==w);
      assert(physicalZone(e.x-p.dx,e.y-p.dy)==z);assert(physicalZone(e.x+p.a*p.dx,e.y+p.a*p.dy)==w);
      if(p.dx)assert((e.y>=cy)==bool(z&1));else assert((e.x>=cx)==bool(z&2));}
    if(p.dx&& (z&1))winding+=(p.dx<0?1:-1);
 }
 assert(winding==5);int period=n;for(int d=1;d<n;d++){bool eq=true;for(int i=0;i<n;i++)if(A[i].w!=A[(i+d)%n].w){eq=false;break;}if(eq){period=d;break;}}
 assert(period==n);cerr<<"winding "<<winding<<" minimal cyclic word-list period "<<period<<"\n";
 ifstream fs(seed);int ns;fs>>ns;assert(ns>=0);vector<pair<int,int>> black[4];int x,y;int sc=0;int bxlo=0,bxhi=0,bylo=0,byhi=0;
 while(fs>>x>>y){++sc;black[(x>=cx)*2+(y>=cy)].push_back({x,y});bxlo=min(bxlo,x);bxhi=max(bxhi,x);bylo=min(bylo,y);byhi=max(byhi,y);}
 assert(fs.eof()&&sc==ns);
 ll sumray=0,sumseed=0;
 for(int z=0;z<4;z++){
   int sx=(z&2)?1:-1,sy=(z&1)?1:-1,ZX=sx>0?cx:1-cx,ZY=sy>0?cy:1-cy;
   vector<RayEvent> ev;vector<Tail> tails;int lo=INT_MAX,hi=INT_MIN;
   auto bound=[&](int u){lo=min(lo,u);hi=max(hi,u);};
   auto add=[&](E e){int X=e.x*sx,Y=e.y*sy;bound(X-Y);ev.push_back({X-Y,Y,e.part,e.t,e.r});};
   for(int i=0;i<n;i++){
     auto&p=A[i];int a=zonev(p.vx,p.vy);
     if(a==z)for(auto e:p.core)add(e);
     if(p.c&&a==z)for(auto e:p.period)tails.push_back({e,p.dx,p.dy,32});
     if(p.c&&zonev(p.vx+p.dx,p.vy+p.dy)==z)for(auto e:p.period){
          e.x+=(p.a-1)*p.dx;e.y+=(p.a-1)*p.dy;e.t+=32LL*(p.a-1);
          tails.push_back({e,-p.dx,-p.dy,-32});
     }
   }
   // For signed inward horizontal tails, u decreases and y is constant;
   // for inward vertical tails, u increases and x is constant.
   // Outside [lo,hi], only tails of a single axis can contribute and
   // their heights translate uniformly under u -> u +/- 4. Select the
   // bounds also so that such visits are outside the zone in generation 0.
   for(auto t:tails){
      int X=t.e.x*sx,Y=t.e.y*sy,Dx=t.dx*sx,Dy=t.dy*sy;
      assert((Dx==-4&&Dy==0)||(Dx==0&&Dy==-4));bound(X-Y);
      if(Dx)bound(ZX-Y-4);else bound(X-ZY+4);
   }
   vector<uint64_t> B;for(auto [ix,iy]:black[z]){int X=sx*ix,Y=sy*iy;assert(X>=ZX&&Y>=ZY);bound(X-Y);B.push_back(key(X,Y));}
   sort(B.begin(),B.end());assert(adjacent_find(B.begin(),B.end())==B.end());
   int L=lo-4,H=hi+4;
   // Exact enumeration of every periodic visit on the chosen rays,
   // directly solving the integer interval for the period index m.
   for(auto t:tails){
      int X=t.e.x*sx,Y=t.e.y*sy,Dx=t.dx*sx,Dy=t.dy*sy,u=X-Y,du=Dx-Dy;
      ll low,high;if(du==4){low=ceildiv(L-u,4);high=floordiv(H-u,4);}else{assert(du==-4);low=ceildiv(u-H,4);high=floordiv(u-L,4);}
      low=max(0LL,low);
      for(ll m=low;m<=high;m++){int U=u+m*du,YY=Y+m*Dy;assert(U>=L&&U<=H);ev.push_back({U,YY,t.e.part,t.e.t+m*t.dt,t.e.r});}
   }
   sort(ev.begin(),ev.end(),[](auto a,auto b){return tuple(a.u,parity(a.y),-a.y,a.part,a.t)<tuple(b.u,parity(b.y),-b.y,b.part,b.t);});
   vector<uint64_t> predicted;ll rays=0,tailrays=0;
   for(size_t l=0;l<ev.size();){
     size_t r=l+1;while(r<ev.size()&&ev[r].u==ev[l].u&&parity(ev[r].y)==parity(ev[l].y))r++;
     rays++;int u=ev[l].u,py=parity(ev[l].y),bottom=ev[r-1].y;
     if(u<lo||u>hi)tailrays++;
     for(size_t j=l;j<r;j++){
       if(ev[j].r!=((j-l)%2==0)){cerr<<"conflict zone "<<z<<" ray "<<u<<" parity "<<py<<" event "<<j-l<<"\n";return 2;}
       if(j+1==r||ev[j+1].y==ev[j].y||((j-l+1)%2==0))continue;
       int low=max({ev[j+1].y,bottom,ZY,ZX-u}),high=ev[j].y-2;
       low+=parity(py-low);for(int yy=low;yy<=high;yy+=2)predicted.push_back(key(u+yy,yy));
     }
     l=r;
   }
   sort(predicted.begin(),predicted.end());assert(adjacent_find(predicted.begin(),predicted.end())==predicted.end());
   if(predicted!=B){cerr<<"initial board mismatch zone "<<z<<" expected "<<predicted.size()<<" supplied "<<B.size()<<"\n";return 3;}
   sumray+=rays;sumseed+=B.size();cout<<"zone "<<z<<" representative rays "<<rays<<" outside core "<<tailrays<<" black "<<B.size()<<" errors 0\n";
 }
 cout<<"ALL GENERATIONS: exact ray classes "<<sumray<<" required black "<<sumseed<<" conflicts 0\n";
 // Independent finite replay: actual cell colors decide turns, compared
 // to the formula; a checked bitmap has bounds for every read and write.
 int pad=2*rounds+64;
 int minx=min(bxlo,min(xmin[0],xmin[1]))-pad,maxx=max(bxhi,max(xmax[2],xmax[3]))+pad;
 int miny=min(bylo,min(ymin[0],ymin[2]))-pad,maxy=max(byhi,max(ymax[1],ymax[3]))+pad;
 ll W=(ll)maxx-minx+1,H=(ll)maxy-miny+1;vector<uint64_t> board((W*H+63)/64);
 auto idx=[&](int x,int y){assert(x>=minx&&x<=maxx&&y>=miny&&y<=maxy);return (ll)(y-miny)*W+(x-minx);};
 for(int z=0;z<4;z++)for(auto [x,y]:black[z]){ll k=idx(x,y);board[k/64]|=1ULL<<(k%64);}
 P ant{0,0,1};ll steps=0,nblack=ns;
 auto step=[&](char c){ll k=idx(ant.x,ant.y);uint64_t m=1ULL<<(k%64);bool b=board[k/64]&m;assert((c=='R')==!b);board[k/64]^=m;nblack+=b?-1:1;move(ant,!b);steps++;};
 for(int g=0;g<rounds;g++){for(auto&p:A){for(char c:p.w)step(c);for(int k=0;k<p.a+p.c*g;k++)for(char c:V)step(c);}
     assert(ant.x==2*(g+1)&&ant.y==2*(g+1)&&ant.h==1&&steps==320LL*(g+1)*(g+1)+4708740LL*(g+1)&&nblack==ns+3532LL*(g+1));
 }
 cout<<"DIRECT REPLAY "<<rounds<<" generations "<<steps<<" steps "<<ant.x<<" "<<ant.y<<" heading "<<ant.h<<" black "<<nblack<<"\n";
}
