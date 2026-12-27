// Independent exact checker of the compact double spiral.
// Word ingredients credited to Benjamin Gundersen (404RubberDuck), MIT.
// C++17, all calculations are exact signed integers.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
#include <stdexcept>
using namespace std;
using P=pair<int,int>;
using Board=set<P>;
struct Pose{int x=0,y=0,d=0;};
struct Block{string w;int a,k;};
const int dx[4]={0,1,0,-1},dy[4]={1,0,-1,0};
void require(bool p, const char* s){if(!p) throw runtime_error(s);}
P point(Pose p){return {p.x,p.y};}
void move(Pose &p,char c){require(c=='L'||c=='R',"turn");p.d=(p.d+(c=='R'?1:3))%4;p.x+=dx[p.d];p.y+=dy[p.d];}
string rep(const string& w,int n){string s;for(int i=0;i<n;++i)s+=w;return s;}
void play(Board& B,Pose& p,const string& w,Board* V,long long& steps){
 for(char c:w){P z=point(p);bool black=B.count(z);require(black==(c=='L'),"turn mismatch");if(black)B.erase(z);else B.insert(z);if(V)V->insert(z);move(p,c);++steps;}
}
int fold1(int lo,int hi,int x){return x<lo?x+4:x>=hi?x-4:x;}
P fold(P p){return {fold1(-5,-1,p.first),fold1(-200,-196,p.second)};}
bool low(int lo,int hi,int x,int d){return (d==-4&&x<lo+4)||(d==0&&lo+4<=x&&x<hi)||(d==4&&hi<=x);}
bool high(int lo,int hi,int x,int d){return (d==4&&hi-4<=x)||(d==0&&lo<=x&&x<hi-4)||(d==-4&&x<lo);}
bool axis(int lo,int hi,int l,int g,int u,int a,int k){
 return (u==0 && low(lo,hi,l,g)&&high(lo,hi,l,g)) ||
 (u==4 && low(lo,hi,l,g)&&high(lo,hi,l+4*(a-1),g+4*k)) ||
 (u==-4 && low(lo,hi,l-4*(a-1),g-4*k)&&high(lo,hi,l,g));}
int main(){
 map<char,string> words;ifstream wf("words.txt");char key;string s;while(wf>>key>>s)words[key]=s;
 for(char c:string("VOFTJK"))require(words.count(c)==1,"missing word");
 auto V=words['V'],O=words['O'],F=words['F'],T=words['T'],J=words['J'],K=words['K'];
 require(V=="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR","wall");
 string in=F+rep(T,13);vector<string> corners={O+rep(V,33)+J+F+rep(T,9),in,in,in,F+rep(T,10)+K+rep(V,2)+O,O,O,O};
 vector<int> counts={1,17,24,1,33,59,66,43};
 auto pairWord=[&](int n){string s;for(int i=0;i<8;i++)s+=corners[i]+rep(V,counts[i]+n);return s;};
 Board B;ifstream bf("board.txt");int x,y;while(bf>>x>>y)require(B.insert({x,y}).second,"duplicate black");
 require(B.size()==6654,"initial count");Pose p;long long steps=0;
 for(int n=0;n<25;++n){auto w=pairWord(n);require(w.size()==19192+256*n,"pair length");play(B,p,w,nullptr,steps);require(p.x==-2*(n+1)&&p.y==2*(n+1)&&p.d==0,"pair endpoint");}
 play(B,p,corners[0],nullptr,steps);
 require(steps==559499&&p.x==-154&&p.y==-195&&p.d==3,"prefix");
 const Pose p0=p;Board B0=B,vis;
 string base=pairWord(25).substr(corners[0].size())+pairWord(26)+corners[0];
 play(B,p,base,&vis,steps);
 require(steps==610939&&p.x==p0.x-4&&p.y==p0.y+4&&p.d==p0.d,"base close");
 Board pre;for(P z:B0)for(int a:{-4,0,4})for(int b:{-4,0,4}){
  P q={z.first+a,z.second+b};if(fold(q)==z)pre.insert(q);}
 Board diff;set_symmetric_difference(B.begin(),B.end(),pre.begin(),pre.end(),inserter(diff,diff.end()));
 Board safe;vector<P> todo(diff.begin(),diff.end());
 for(size_t i=0;i<todo.size();i++){
  P q=fold(todo[i]);if(!safe.insert(q).second)continue;
  require(!vis.count(q),"fold difference revisited");todo.push_back(q);}
 // Check every letter row for the 4-lap word with growing repetition count.
 vector<Block> blocks;for(int k:{25,26})for(int i=0;i<8;i++){
  blocks.push_back({corners[i],1,0});blocks.push_back({V,counts[i]+k,2});}
 rotate(blocks.begin(),blocks.begin()+1,blocks.end());
 Pose q=p0;int gx=-4,gy=4;long long events=0;
 for(const auto &b:blocks){
  require(b.a>=1,"positive count");
  Pose start=q;vector<P> r;
  for(char c:b.w){r.push_back(point(q));move(q,c);}
  int ux=q.x-start.x,uy=q.y-start.y;
  if(b.k){require(q.d==start.d && ((abs(ux)==4&&uy==0)||(abs(uy)==4&&ux==0)),"wall geometry");}
  else require(b.a==1,"fixed corner");
  for(auto z:r){require(axis(-5,-1,z.first,gx,b.k?ux:0,b.a,b.k),"x geometry");
   require(axis(-200,-196,z.second,gy,b.k?uy:0,b.a,b.k),"y geometry");++events;}
  q.x+=(b.a-1)*ux;q.y+=(b.a-1)*uy;gx+=b.k*ux;gy+=b.k*uy;
 }
 require(q.x==p.x&&q.y==p.y&&q.d==p.d&&gx==-4&&gy==4,"affine close");
 require(base.size()==51440&&events==23280&&diff.size()==3906&&safe.size()==23504,"certificate counts");
 cout<<"PASS initial "<<6654<<"; total base "<<steps<<"; B0 "<<B0.size()<<"; B1 "<<B.size()<<"; visited "<<vis.size()<<"; delta "<<diff.size()<<"; protected "<<safe.size()<<"; affine letters "<<events<<"\n";
}
