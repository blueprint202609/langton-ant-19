#include<bits/stdc++.h>
using namespace std;
int mod(int x,int n){return (x%n+n)%n;}
const int Y=30,ROWS=2*Y+17,OFF=Y+8,M=ROWS*8;
using Bits=bitset<M>;
struct Gate{int w,x,y;Bits req,val,tog;array<Bits,2>has;};
struct State{Bits known,init,tog;vector<int> ids;};
int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
Gate gate(string w,int id,int X,int Y0){Gate g{id,X,Y0,{},{},{},{}};int x=0,y=0,d=0,j=0;map<int,vector<array<int,3>>>e;
 for(char ch:w){int c=ch=='L';int k=(y+Y0+OFF)*8+4*mod(y+Y0,2)+mod(x-y+X-Y0,4);assert(k>=0&&k<M);e[k].push_back({x,j++,c});d=mod(d+1-2*c,4);x+=dx[d];y+=dy[d];}
 assert(x==-4&&y==0&&d==0);
 for(auto &[k,a]:e){sort(a.begin(),a.end());for(int i=1;i<(int)a.size();i++)assert(a[i][2]!=a[i-1][2]);g.req.set(k);g.val[k]=a[0][2];g.tog[k]=a.size()%2;for(auto e:a)g.has[e[2]].set(k);}
 return g;
}
bool add(State const&s,Gate const&g,State &t){if(((s.init^s.tog^g.val)&s.known&g.req).any())return false;
 Bits fresh=g.req&~s.known;t.init=(s.init&~fresh)|(g.val&fresh);t.known=s.known|g.req;t.tog=s.tog^g.tog;return true;
}
int score(State const&s){int bad=0;for(int k=0;k<8;k++){bool c=0;for(int y=ROWS-1;y>=0;y--){int p=y*8+k;if(s.known[p]){bad+=c!=s.init[p];c^=s.tog[p];}}}return bad;}
bool legal(vector<int>const&ids,int m,vector<Gate>const&G){State s;for(int i=0;i<(int)ids.size();i++)if((m>>i)&1){State t;if(!add(s,G[ids[i]],t))return false;s=move(t);}return score(s)==0;}
bool primitive(State const&s,vector<Gate>const&G){int full=(1<<s.ids.size())-1;for(int k=1;k<full;k+=2)if(legal(s.ids,k,G)&&legal(s.ids,full^k,G))return false;return true;}

using Charge=array<int,8>;
Charge charge(string w,int X,int Y0){int x=0,y=0,d=0;Charge q{};for(char ch:w){int c=ch=='L';q[4*mod(y+Y0,2)+mod(x-y+X-Y0,4)]+=1-2*c;d=mod(d+1-2*c,4);x+=dx[d];y+=dy[d];}return q;}
bool closed(State const&s){Bits p=s.tog;for(int k=8;k<M;k*=2)p^=p>>k;return (((p>>8)^s.init)&s.known).none();}

struct GapMask{Bits target;int color;};
vector<GapMask> required_gaps(State const&s){vector<GapMask>out;for(int k=0;k<8;k++){int last=1,high=ROWS-1;for(int y=ROWS-1;y>=0;y--){int p=y*8+k;if(!s.known[p])continue;int c=s.init[p];if(c==last){GapMask g{{},1-c};for(int j=y+1;j<=high;j++)g.target.set(j*8+k);out.push_back(g);}last=c^(!s.tog[p]);high=y;}}sort(out.begin(),out.end(),[](auto&a,auto&b){return a.target.count()<b.target.count();});return out;}
int main(int argc,char**argv){
 int N=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]),span=N==20?26:30;
 vector<string>W;ifstream f("words"+to_string(N)+".txt");string w;while(f>>w)W.push_back(w);W.push_back("RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR");
 vector<Gate>G;vector<int>starts;map<Charge,vector<int>>groups;vector<Charge>q;
 for(int i=0;i<(int)W.size();i++)for(int y=-span;y<=span;y++)for(int x=0;x<4;x++){if(mod(x-y,2))continue;if(y==0&&x==0)starts.push_back(G.size());G.push_back(gate(W[i],i,x,y));q.push_back(charge(W[i],x,y));groups[q.back()].push_back(G.size()-1);}
 cerr<<"WORDS "<<W.size()<<" GATES "<<G.size()<<" profiles "<<groups.size()<<endl;
 long long nprofiles=0,pairs=0,trials=0,consistent=0,ok=0,hit=0;hi=min(hi,(int)W.size());
 for(int a=lo;a<hi;a++){State s0,s1;int id=starts[a];assert(add(s0,G[id],s1));s1.ids={id};auto qa=q[id];
 for(auto const&[qb,B]:groups){vector<vector<int>const*>C;for(int mask:{0,108,156,198,54,201,57,99,147,255}){Charge qc;for(int i=0;i<8;i++)qc[i]=((mask>>i)&1)-qa[i]-qb[i];auto it=groups.find(qc);if(it!=groups.end()){C.push_back(&it->second);++nprofiles;}}if(C.empty())continue;
  for(int b:B){State s2;++pairs;if(!add(s1,G[b],s2))continue;s2.ids={id,b};auto gaps=required_gaps(s2);
   for(auto cp:C)for(int c:*cp){if(N==24&&W[a].size()!=24&&W[G[b].w].size()!=24&&W[G[c].w].size()!=24)continue;int y=G[b].y,z=G[c].y;int mn=min({0,y,z}),mx=max({0,y,z}),md=y+z-mn-mx;if(md-mn>span/2||mx-md>span/2)continue;++trials;bool possible=true;for(auto &g:gaps)if((g.target&G[c].has[g.color]).none()){possible=false;break;}if(!possible)continue;State s3;if(!add(s2,G[c],s3))continue;++consistent;if(!closed(s3))continue;++ok;s3.ids={id,b,c};if(primitive(s3,G)){++hit;cout<<"PRIMITIVE ";for(int z:s3.ids){auto &g=G[z];cout<<W[g.w]<<":"<<g.x<<":"<<g.y<<" ";}cout<<endl;if(hit>=20)return 0;}}
  }
 }
 cerr<<"PART "<<a<<" profiles "<<nprofiles<<" pairs "<<pairs<<" trials "<<trials<<" rowok "<<consistent<<" legal "<<ok<<" primitive "<<hit<<endl;
 }
 cout<<"FINAL "<<nprofiles<<" "<<pairs<<" "<<trials<<" "<<consistent<<" "<<ok<<" "<<hit<<endl;
}
