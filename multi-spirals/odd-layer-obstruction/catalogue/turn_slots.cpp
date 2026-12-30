#include <bits/stdc++.h>
using namespace std;
const int R=80,S=4*R+2,OFF=2*R;
int md(int x,int m){return (x%m+m)%m;}
int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
struct P{int x,y,c;};
struct W{string w;int x,y;vector<P> p;};
W walk(string w){int x=0,y=0,d=0;vector<P> p;for(char c:w){int v=c=='L';p.push_back({x,y,v});d=md(d+1-2*v,4);x+=dx[d];y+=dy[d];}return {w,x,y,p};}
struct Row{int x,y;W in,out;int ex,ey;};
using Ev=array<int,6>;using Events=array<vector<Ev>,S>;using Charge=array<int8_t,S>;
int idx(int x,int y){return OFF+2*(x+y)+md(x,2);}
void wall(Events &E,Row r,int i){for(int k=-R;k<=R;k++)for(int z=0;z<2;z++){auto &v=E[OFF+2*k+z];for(int j=0;j<(int)r.in.p.size();j++){auto [x,y,c]=r.in.p[j];int v0=k-z-r.y-y;if(v0%2)continue;int g=v0/2,t=z-r.x+2*g-x;if(t%4==0&&t/4>=1)v.push_back({g,i,0,-t/4,j,c});}for(int j=0;j<(int)r.out.p.size();j++){auto [u,vv,c]=r.out.p[j];int x=-vv,y=u,v0=r.x+r.ex+x-z;if(v0%2)continue;int g=v0/2,t=r.y+r.ey+2*g+y-(k-z);if(t%4==0&&t/4>=0)v.push_back({g,i,2,t/4,j,c});}}}

struct Way{int x,y,d,X,Y,D,pre,post;};
struct Gap{array<vector<Way>,2> P;};
static int DS,DO,DN;static vector<unsigned short> DD;
int did(int x,int y,int d){return ((x+DO)*DS+y+DO)*4+d;}
void initdist(int N){DN=N;DO=N+2;DS=2*DO+1;DD.assign(DS*DS*4,65535);queue<array<int,3>> q;q.push({0,0,0});DD[did(0,0,0)]=0;while(!q.empty()){auto [x,y,d]=q.front();q.pop();int n=DD[did(x,y,d)];if(n==N)continue;for(int c=0;c<2;c++){int e=md(d+1-2*c,4),u=x+dx[e],v=y+dy[e],i=did(u,v,e);if(DD[i]==65535){DD[i]=n+1;q.push({u,v,e});}}}}
int dist(int x,int y,int d,int X,int Y,int e){X-=x;Y-=y;for(int i=0;i<d;i++){int t=X;X=-Y;Y=t;}if(abs(X)>DN||abs(Y)>DN)return 65535;return DD[did(X,Y,md(e-d,4))];}
void genWay(Row const&r,int N,int x,int y,int c,vector<Way>&out){for(int d=0;d<4;d++){int p=dist(0,0,0,x,y,d);if(p>=N)continue;int D=md(d+1-2*c,4),X=x+dx[D],Y=y+dy[D],q=dist(X,Y,D,r.ex,r.ey,3);if(p+1+q<=N)out.push_back({x,y,d,X,Y,D,p,q});}}
bool pairway(int N,Way const&p,Way const&q){return p.pre+1+dist(p.X,p.Y,p.D,q.x,q.y,q.d)+1+q.post<=N;}
int solve(Events const&E,Row const&a,Row const&b,int N,int &np,int &ng){
 Row const*rs[]={&a,&b};vector<Gap> gaps;int oldforce[2]={0,0};
 for(int k=0;k<S;++k){
  auto e=E[k];sort(e.begin(),e.end());Ev prev={-100000,0,0,0,0,1};
  int ray=(k-OFF)/2;if(k-OFF<0&&(k-OFF)%2)ray--;int par=md(k-OFF,2);
  for(auto cur:e){if(prev[5]==cur[5]){
   Gap h;int oldmask=0;for(int i=0;i<2;i++){
    auto &r=*rs[i];for(int g=max(-N-40,prev[0]);g<=min(N+40,cur[0]);g++){
     Ev slot={g,i,1,0,0,0};if(!(prev<slot&&slot<cur))continue;
     int x=par+2*g-r.x,y=ray-par-2*g-r.y;
     if(abs(x)+abs(y)+abs(x-r.ex)+abs(y-r.ey)>N)continue;
     oldmask|=1<<i;
     genWay(r,N,x,y,1-prev[5],h.P[i]);
    }}
   if(!oldmask)return 0;if(oldmask==1)++oldforce[0];if(oldmask==2)++oldforce[1];gaps.push_back(move(h));
  }prev=cur;}
 }
 int m=gaps.size();ng=m;if(m>2*N||oldforce[0]>N||oldforce[1]>N)return 0;
 // For zero gaps, the endpoint alone may already violate the turn-axis budget.
 if(dist(0,0,0,a.ex,a.ey,3)>N||dist(0,0,0,b.ex,b.ey,3)>N)return 1;
 int force[2]={0,0};vector<vector<int>> adj(2*m),rev(2*m);
 auto edge=[&](int x,int y){adj[x].push_back(y);rev[y].push_back(x);};
 for(int i=0;i<m;i++){int mask=(!gaps[i].P[0].empty())+2*(!gaps[i].P[1].empty());if(!mask)return 1;
 if(mask==1){++force[0];edge(2*i+1,2*i);}if(mask==2){++force[1];edge(2*i,2*i+1);}}
 if(force[0]>N||force[1]>N)return 1;
 for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int l=0;l<2;l++){
  auto &P=gaps[i].P[l],&Q=gaps[j].P[l];if(P.empty()||Q.empty())continue;
  bool pass=false;for(auto p:P){for(auto q:Q){if(pairway(N,p,q)||pairway(N,q,p)){pass=true;break;}}if(pass)break;}
  if(!pass){++np;edge(2*i+l,2*j+1-l);edge(2*j+l,2*i+1-l);}
 }
 vector<int>vis(2*m),order,comp(2*m,-1);auto dfs=[&](auto&&dfs,int x)->void{if(vis[x])return;vis[x]=1;for(int y:adj[x])dfs(dfs,y);order.push_back(x);};for(int i=0;i<2*m;i++)dfs(dfs,i);
 auto ds=[&](auto&&ds,int x,int c)->void{if(comp[x]>=0)return;comp[x]=c;for(int y:rev[x])ds(ds,y,c);};reverse(order.begin(),order.end());for(int x:order)ds(ds,x,x);
 for(int i=0;i<m;i++)if(comp[2*i]==comp[2*i+1])return 2;
 return 3;
}
int main(int argc,char**argv){
 int N=atoi(argv[1]),type=atoi(argv[2]);assert(N%2==1);initdist(N);vector<W>walls;
 if(type==16){for(string w:{"LRLRLRRRRLRLRLLL","LRLRRRRLRLRLLLLR","LRRRRLRLRLLLLRLR","RRRLRLRLLLLRLRLR"})walls.push_back(walk(w));}
 else {ifstream f("walls24.txt");string s;while(f>>s)walls.push_back(walk(s));}
 int cost,X,Y,x,y,u,v,ia,ib,oa,ob;long long stat[4]={},pairs=0,gaps=0;int n=0;
 while(cin>>cost>>X>>Y>>x>>y>>u>>v>>ia>>ib>>oa>>ob){if(cost>2*N)continue;++n;Row a{0,0,walls[ia],walls[oa],x,y},b{X,Y,walls[ib],walls[ob],u,v};Events E;wall(E,a,0);wall(E,b,1);int np=0,ng=0;int r=solve(E,a,b,N,np,ng);++stat[r];pairs+=np;gaps+=ng;
 if(r==3)cout<<cost<<" "<<X<<" "<<Y<<" "<<x<<" "<<y<<" "<<u<<" "<<v<<" "<<ia<<" "<<ib<<" "<<oa<<" "<<ob<<"\n";
 if(n%10000==0)cerr<<"PROGRESS "<<n<<" "<<stat[0]<<" "<<stat[1]<<" "<<stat[2]<<" "<<stat[3]<<" pairs "<<pairs<<" gaps "<<gaps<<endl;
 }
 cerr<<"FINAL "<<N<<" "<<type<<" "<<n<<" "<<stat[0]<<" "<<stat[1]<<" "<<stat[2]<<" "<<stat[3]<<" pairs "<<pairs<<" gaps "<<gaps<<endl;
}
