#define main turn_main
#include "turn_slots.cpp"
#undef main
using Charge=array<int8_t,S>;
struct Candidate{W w;Charge q;};
map<pair<int,int>,vector<W>> catalogue;

vector<W> const&getcat(int ex,int ey,int N){
 auto key=make_pair(ex,ey);auto it=catalogue.find(key);if(it!=catalogue.end())return it->second;
 auto &out=catalogue[key];int seen[100][100];memset(seen,-1,sizeof(seen));string w;vector<P>P0;
 auto dfs=[&](auto&&dfs,int x,int y,int d)->void{
  if((int)w.size()+dist(x,y,d,ex,ey,3)>N)return;
  if(x==ex&&y==ey&&d==3)out.push_back({w,x,y,P0});
  if((int)w.size()==N)return;int &old=seen[x+50][y+50],save=old;
  for(int c=0;c<2;c++)if(c!=save){old=c;w.push_back(c?'L':'R');P0.push_back({x,y,c});int e=md(d+1-2*c,4);dfs(dfs,x+dx[e],y+dy[e],e);P0.pop_back();w.pop_back();}old=save;
 };dfs(dfs,0,0,0);return out;
}
vector<Candidate> genfast(Row const&a,Row const&b,int layer,int N,Events const&E,long long &raw,long long &fail){
 array<array<vector<Ev>,2>,S>slots;
 for(int x=-N;x<=N;x++)for(int y=-N;y<=N;y++){
  if(abs(x)+abs(y)+abs(x-b.ex)+abs(y-b.ey)>N)continue;
  int X=x+b.x,Y=y+b.y,k=idx(X,Y);if(k<0||k>=S)continue;
  for(int c=0;c<2;c++){vector<Way> tmp;genWay(b,N,x,y,c,tmp);if(!tmp.empty())slots[k][c].push_back({(X-md(X,2))/2,1-layer,1,0,0,c});}
 }
 for(auto &ar:slots)for(auto &v:ar)sort(v.begin(),v.end());
 auto test=[&](int k,vector<Ev>const&v){int count=0;Ev prev={-100000,0,0,0,0,1};for(auto cur:v){if(cur[5]==prev[5]){
   auto &P=slots[k][1-prev[5]];auto it=upper_bound(P.begin(),P.end(),prev);if(it==P.end()||!(*it<cur))return -1;count++;
  }prev=cur;}return count;};
 int base[S],bad=0,total=0;for(int k=0;k<S;k++){base[k]=test(k,E[k]);if(base[k]<0)bad++;else total+=base[k];}
 vector<Candidate>out;
 for(auto const&w:getcat(a.ex,a.ey,N)){
  raw++;map<int,vector<Ev>>added;Charge q{};int j=0;
  for(auto p:w.p){int X=p.x+a.x,Y=p.y+a.y,k=idx(X,Y);added[k].push_back({(X-md(X,2))/2,layer,1,0,j++,p.c});q[k]+=1-2*p.c;}
  int bleft=bad,need=total;bool ok=true;
  for(auto &[k,ar]:added){if(base[k]<0)--bleft;else need-=base[k];ar.insert(ar.end(),E[k].begin(),E[k].end());sort(ar.begin(),ar.end());int p=test(k,ar);if(p<0){ok=false;break;}need+=p;}
  if(!ok||bleft||need>N){fail++;continue;}out.push_back({w,q});
 }
 return out;
}
bool exactfast(Events const&base,Row const&a,Row const&b,W const&A,W const&B){
 Events E=base;int i=0;for(auto [r,w]:vector<pair<Row,W>>{{a,A},{b,B}}){for(int j=0;j<(int)w.p.size();j++){auto [x,y,c]=w.p[j];x+=r.x;y+=r.y;E[idx(x,y)].push_back({(x-md(x,2))/2,i,1,0,j,c});}i++;}
 for(auto &v:E){sort(v.begin(),v.end());int last=1;for(auto &e:v){if(last==e[5])return false;last=e[5];}}return true;
}
int main(int argc,char**argv){
 int N=atoi(argv[1]),type=atoi(argv[2]),shard=atoi(argv[3]),shards=atoi(argv[4]);initdist(N);vector<W>walls;
 if(type==16){for(string w:{"LRLRLRRRRLRLRLLL","LRLRRRRLRLRLLLLR","LRRRRLRLRLLLLRLR","RRRLRLRLLLLRLRLR"})walls.push_back(walk(w));}
 else {ifstream f("walls24.txt");string s;while(f>>s)walls.push_back(walk(s));}
 int cost,X,Y,x,y,u,v,ia,ib,oa,ob,n=0,done=0;long long raw=0,fail=0,pairs=0,charge=0,hit=0;
 while(cin>>cost>>X>>Y>>x>>y>>u>>v>>ia>>ib>>oa>>ob){if(n++%shards!=shard)continue;++done;Row a{0,0,walls[ia],walls[oa],x,y},b{X,Y,walls[ib],walls[ob],u,v};Events E;wall(E,a,0);wall(E,b,1);for(auto &e:E)sort(e.begin(),e.end());Charge q{};for(int k=0;k<S;k++)for(auto &e:E[k])q[k]+=1-2*e[5];
 auto A=genfast(a,b,0,N,E,raw,fail);if(A.empty())continue;auto B=genfast(b,a,1,N,E,raw,fail);if(B.empty())continue;
 for(auto &a0:A)for(auto &b0:B){pairs++;bool ok=true;for(int k=0;k<S;k++){int v=q[k]+a0.q[k]+b0.q[k];if(v!=0&&v!=1){ok=false;break;}}if(!ok)continue;++charge;cout<<"NEAR "<<cost<<" "<<X<<" "<<Y<<" "<<x<<" "<<y<<" "<<u<<" "<<v<<" "<<ia<<" "<<ib<<" "<<oa<<" "<<ob<<" "<<a0.w.w<<" "<<b0.w.w<<endl;if(exactfast(E,a,b,a0.w,b0.w)){++hit;cout<<"HIT "<<X<<" "<<Y<<" "<<a0.w.w<<" "<<b0.w.w<<" "<<walls[ia].w<<" "<<walls[ib].w<<" "<<walls[oa].w<<" "<<walls[ob].w<<endl;}}
 if(done%100==0)cerr<<"PROGRESS "<<done<<" raw "<<raw<<" fail "<<fail<<" pairs "<<pairs<<" charge "<<charge<<" hit "<<hit<<endl;
 }
 cerr<<"FINAL "<<done<<" raw "<<raw<<" fail "<<fail<<" pairs "<<pairs<<" charge "<<charge<<" hit "<<hit<<endl;
}
