#include<bits/stdc++.h>
using namespace std;int md(int x,int m){return(x%m+m)%m;}
int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
struct Row{string w;int X,Y;};using Triple=array<Row,3>;
using Key=array<int,3>;using Event=array<int,5>;
unordered_map<string,Key>dummy;map<Key,vector<string>>catalog;
Key pose(string const&w){int x=0,y=0,d=0;for(char c:w){d=md(d+(c=='R'?1:-1),4);x+=dx[d];y+=dy[d];}return {x,y,d};}
void gen(int x,int y,int d,string &w,int N){if(!w.empty())catalog[{x,y,d}].push_back(w);if((int)w.size()==N)return;for(char c:{'R','L'}){int e=md(d+(c=='R'?1:-1),4);w+=c;gen(x+dx[e],y+dy[e],e,w,N);w.pop_back();}}
struct Eval{int local=0,bad=0,individual=0,edges=0;array<vector<Event>,8> E;};
bool legal(Eval const&e,int mask){
 for(auto &v:e.E){int last=1;for(auto a:v)if(mask>>a[1]&1){if(a[4]==last)return false;last=a[4];}}return true;
}
Eval evaluate(Triple const&T){Eval z;for(int i=0;i<3;i++){int x=0,y=0,d=0,j=0;map<pair<int,int>,int>seen;auto &r=T[i];for(char c:r.w){int b=c=='L';auto p=make_pair(x,y);auto it=seen.find(p);if(it!=seen.end()&&it->second==b)z.local++;seen[p]=b;int k=4*md(y+r.Y,2)+md(x+r.X-y-r.Y,4);z.E[k].push_back({-y-r.Y,i,x,j++,b});d=md(d+1-2*b,4);x+=dx[d];y+=dy[d];}assert(x==-4&&y==0&&d==0);}
 bool edge[3][3]={};for(auto &v:z.E){sort(v.begin(),v.end());int last=1;for(int j=0;j<(int)v.size();j++){z.bad+=last==v[j][4];last=v[j][4];if(j%2==1&&v[j-1][4]==0&&v[j][4]==1){int a=v[j-1][1],b=v[j][1];if(a!=b)edge[min(a,b)][max(a,b)]=1;}}}
 for(int i=0;i<3;i++){z.individual+=legal(z,1<<i);for(int j=i+1;j<3;j++)z.edges+=edge[i][j];}
 return z;
}
bool primitive(Eval const&e){if(e.local||e.bad)return false;for(int i=0;i<3;i++)if(legal(e,1<<i)&&legal(e,7^(1<<i)))return false;return true;}
int fitness(Eval const&e,Triple const&T){int n=0;for(auto&r:T)n+=r.w.size();return 9*e.local+6*e.bad+2*e.individual-2*e.edges+(n>128?(n-128)/16:0);}
void norm(Triple&T){int x=T[0].X,y=T[0].Y;for(auto&r:T){r.X=md(r.X-x,4);r.Y-=y;}}
int main(int argc,char**argv){int seed=atoi(argv[1]),trials=atoi(argv[2]);mt19937 rng(seed);string w;gen(0,0,0,w,12);vector<Triple>seeds;ifstream f("seeds.txt");Triple t;while(f>>t[0].w>>t[0].X>>t[0].Y>>t[1].w>>t[1].X>>t[1].Y>>t[2].w>>t[2].X>>t[2].Y)seeds.push_back(t);cerr<<"SEEDS "<<seeds.size()<<" endpoint types "<<catalog.size()<<endl;
 long long accepted=0,legalcount=0;int best=999;Triple bestT;
 for(int tr=0;tr<trials;tr++){if(tr%50000==0){t=seeds[rng()%seeds.size()];}
 Eval cur=evaluate(t);int fc=fitness(cur,t);Triple u=t;int j=rng()%3;
 if(rng()%10==0){auto &r=u[j];int x=(int)(rng()%5)-2,y=(int)(rng()%5)-2;if(md(x-y,2))continue;r.X+=x;r.Y+=y;norm(u);if(abs(u[1].Y)>15||abs(u[2].Y)>15)continue;}
 else {auto &w=u[j].w;if(w.size()<4)continue;int a=rng()%w.size(),n=1+rng()%min<size_t>(12,w.size()-a);string old=w.substr(a,n);auto key=pose(old);auto it=catalog.find(key);if(it==catalog.end())continue;auto &v=it->second;string nw=v[rng()%v.size()];if(nw==old||w.size()+nw.size()-n>100)continue;w.replace(a,n,nw);}
 auto e=evaluate(u);if(primitive(e)){cout<<"PRIMITIVE "<<tr;for(auto&r:u)cout<<" "<<r.w<<" "<<r.X<<" "<<r.Y;cout<<endl;return 0;}
 if(!e.local&&!e.bad){++legalcount;if(e.edges>=2){cout<<"CONNECTED-DECOMPOSABLE "<<tr;for(auto&r:u)cout<<" "<<r.w<<" "<<r.X<<" "<<r.Y;cout<<endl;}}
 int fv=fitness(e,u);double temp=1.0+5.0*(1.0-(tr%50000)/50000.0);if(fv<=fc||exp((fc-fv)/temp)>generate_canonical<double,53>(rng)){t=move(u);++accepted;if(fv<best){best=fv;bestT=t;cerr<<"BEST "<<best<<" local "<<e.local<<" bad "<<e.bad<<" indiv "<<e.individual<<" edges "<<e.edges<<" trial "<<tr<<endl;}}
 if(tr%100000==99999)cerr<<"PROGRESS "<<tr+1<<" accept "<<accepted<<" legal "<<legalcount<<" best "<<best<<endl;
 }
 cout<<"FINAL "<<trials<<" accepted "<<accepted<<" legal "<<legalcount<<" best "<<best<<endl;
}
