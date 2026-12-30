#include<bits/stdc++.h>
using namespace std;
int md(int x,int m){return(x%m+m)%m;}
int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
const int MAXY=22;using Ev=array<int,5>;using Sig=array<vector<Ev>,8>;
struct Wall{string w;vector<array<int,3>> p;};
Wall walk(string w){Wall W{w,{}};int x=0,y=0,d=0;for(char ch:w){int c=ch=='L';W.p.push_back({x,y,c});d=md(d+1-2*c,4);x+=dx[d];y+=dy[d];}assert(x==-4&&y==0&&d==0);return W;}
Sig signature(Wall const&W,int Y,int X,int layer){Sig s;int j=0;for(auto[x,y,c]:W.p){s[4*md(y+Y,2)+md(x-y+X-Y,4)].push_back({-y-Y,layer,x,j++,c});}for(auto &v:s)sort(v.begin(),v.end());return s;}
bool pass(Sig const&a,Sig const*b=nullptr,Sig const*c=nullptr){
 for(int k=0;k<8;++k){auto &A=a[k];static vector<Ev>e;
 auto B=b?&(*b)[k]:&e,C=c?&(*c)[k]:&e;
 int i=0,j=0,l=0,prev=1;
 while(i<(int)A.size()||j<(int)B->size()||l<(int)C->size()){
  Ev p={INT_MAX,0,0,0,0};int q=-1;
  if(i<(int)A.size()&&A[i]<p){p=A[i];q=0;}
  if(j<(int)B->size()&&(*B)[j]<p){p=(*B)[j];q=1;}
  if(l<(int)C->size()&&(*C)[l]<p){p=(*C)[l];q=2;}
  if(prev==p[4])return false;prev=p[4];if(q==0)i++;else if(q==1)j++;else l++;
 }
 }return true;
}

int components(Sig const&a,Sig const&b,Sig const&c){
 int p[3]={0,1,2};auto f=[&](int x){while(p[x]!=x)x=p[x];return x;};
 for(int k=0;k<8;++k){vector<Ev>e=a[k];e.insert(e.end(),b[k].begin(),b[k].end());e.insert(e.end(),c[k].begin(),c[k].end());sort(e.begin(),e.end());for(int i=0;i+1<(int)e.size();i+=2){assert(e[i][4]==0&&e[i+1][4]==1);p[f(e[i][1])]=f(e[i+1][1]);}}
 set<int>S;for(int i=0;i<3;i++)S.insert(f(i));return S.size();
}
int main(int argc,char**argv){
 vector<Wall>W;for(string w:{"LRLRLRRRRLRLRLLL","LRLRRRRLRLRLLLLR","LRRRRLRLRLLLLRLR","RRRLRLRLLLLRLRLR","RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"})W.push_back(walk(w));ifstream f("walls24.txt");string w;while(f>>w)W.push_back(walk(w));
 int lo=atoi(argv[1]),hi=atoi(argv[2]);struct Item{int w,y,x;Sig s1,s2;};vector<Item>P;for(int i=0;i<(int)W.size();i++)for(int y=-MAXY;y<=MAXY;y++)for(int x=0;x<4;x++)P.push_back({i,y,x,signature(W[i],y,x,1),signature(W[i],y,x,2)});
 vector<uint8_t> singles(W.size());for(int i=0;i<(int)W.size();i++)singles[i]=pass(signature(W[i],0,0,0));
 long long total=0,ok=0,primitive=0,nonV=0,conn=0;set<array<int,3>>typ;map<array<int,3>,int>tc;
 for(int a=lo;a<hi;a++){auto A=signature(W[a],0,0,0);
 for(auto &b:P)for(auto &c:P){
  ++total;if(!pass(A,&b.s1,&c.s2))continue;++ok;
  if(a!=4||b.w!=4||c.w!=4)++nonV;if(components(A,b.s1,c.s2)==1){++conn;if(conn==1)cout<<"CONNECTED "<<a<<" "<<b.w<<" "<<c.w<<" "<<b.x<<" "<<b.y<<" "<<c.x<<" "<<c.y<<endl;}
  bool split=(singles[a]&&pass(b.s1,&c.s2))||(singles[b.w]&&pass(A,&c.s2))||(singles[c.w]&&pass(A,&b.s1));
  if(split)continue;++primitive;array<int,3>r{a,b.w,c.w};sort(r.begin(),r.end());tc[r]++;if(typ.insert(r).second)cout<<"PRIMITIVE "<<a<<" "<<b.w<<" "<<c.w<<" shifts "<<b.x<<" "<<b.y<<" "<<c.x<<" "<<c.y<<endl;
 }
 cerr<<"PART "<<a<<" total "<<total<<" ok "<<ok<<" nonV "<<nonV<<" primitive "<<primitive<<endl;
 }
 for(auto [a,k]:tc)cout<<"TYPE "<<a[0]<<" "<<a[1]<<" "<<a[2]<<" "<<k<<"\n";
 cout<<"FINAL "<<total<<" "<<ok<<" "<<nonV<<" "<<primitive<<" connected "<<conn<<endl;
}
