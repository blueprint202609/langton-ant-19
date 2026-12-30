#include<bits/stdc++.h>
using namespace std;
int mod(int x,int n){return (x%n+n)%n;}
const int Y=22,ROWS=2*Y+9,OFF=Y+4,M=ROWS*8;
using Bits=bitset<M>;
struct Gate{int w,x,y;Bits req,val,tog;};
struct State{Bits known,init,tog;vector<int> ids;};
int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
Gate gate(string w,int id,int X,int Y0){Gate g{id,X,Y0,{},{},{}};int x=0,y=0,d=0,j=0;map<int,vector<array<int,3>>>e;
 for(char ch:w){int c=ch=='L';int k=(y+Y0+OFF)*8+4*mod(y+Y0,2)+mod(x-y+X-Y0,4);assert(k>=0&&k<M);e[k].push_back({x,j++,c});d=mod(d+1-2*c,4);x+=dx[d];y+=dy[d];}
 assert(x==-4&&y==0&&d==0);
 for(auto &[k,a]:e){sort(a.begin(),a.end());for(int i=1;i<(int)a.size();i++)assert(a[i][2]!=a[i-1][2]);g.req.set(k);g.val[k]=a[0][2];g.tog[k]=a.size()%2;}
 return g;
}
bool add(State const&s,Gate const&g,State &t){if(((s.init^s.tog^g.val)&s.known&g.req).any())return false;
 t=s;Bits fresh=g.req&~s.known;t.init=(s.init&~fresh)|(g.val&fresh);t.known|=g.req;t.tog^=g.tog;return true;
}
int score(State const&s){int bad=0;for(int k=0;k<8;k++){bool c=0;for(int y=ROWS-1;y>=0;y--){int p=y*8+k;if(s.known[p]){bad+=c!=s.init[p];c^=s.tog[p];}}}return bad;}
bool legal(vector<int>const&ids,int m,vector<Gate>const&G){State s;for(int i=0;i<(int)ids.size();i++)if((m>>i)&1){State t;if(!add(s,G[ids[i]],t))return false;s=move(t);}return score(s)==0;}
bool primitive(State const&s,vector<Gate>const&G){int full=(1<<s.ids.size())-1;for(int k=1;k<full;k+=2)if(legal(s.ids,k,G)&&legal(s.ids,full^k,G))return false;return true;}

int main(int argc,char**argv){
 int lo=atoi(argv[1]),hi=atoi(argv[2]);vector<string>W={"LRLRLRRRRLRLRLLL","LRLRRRRLRLRLLLLR","LRRRRLRLRLLLLRLR","RRRLRLRLLLLRLRLR","RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"};ifstream f("walls24.txt");string w;while(f>>w)W.push_back(w);
 vector<Gate>G;vector<int>starts;for(int i=0;i<(int)W.size();i++)for(int y=-Y;y<=Y;y++)for(int x=0;x<4;x++){if(y==0&&x==0)starts.push_back(G.size());G.push_back(gate(W[i],i,x,y));}
 long long total=0,consistent=0,ok=0,primitive_count=0,nonV=0;for(int a=lo;a<hi;a++){State s0,s1;int id=starts[a];assert(add(s0,G[id],s1));s1.ids={id};for(int b=0;b<(int)G.size();b++){State s2;if(!add(s1,G[b],s2)){total+=G.size();continue;}s2.ids.push_back(b);
 for(int c=0;c<(int)G.size();c++){++total;State s3;if(!add(s2,G[c],s3))continue;++consistent;if(score(s3))continue;++ok;if(a!=4||G[b].w!=4||G[c].w!=4)++nonV;s3.ids.push_back(c);if(primitive(s3,G)){++primitive_count;cout<<"COUNTER "<<a<<" "<<b<<" "<<c<<endl;}}
 }
 cerr<<"PART "<<a<<" total "<<total<<" consistent "<<consistent<<" legal "<<ok<<" primitive "<<primitive_count<<endl;}
 cout<<"FINAL "<<total<<" "<<ok<<" "<<nonV<<" "<<primitive_count<<endl;
}
