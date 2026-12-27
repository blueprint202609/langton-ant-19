// Independent exact verifier of both the folding certificate and a reduced seed.
// The wall and original double-spiral words are credited to Benjamin Gundersen (MIT).
#include <bits/stdc++.h>
using namespace std;using P=pair<int,int>;using Board=set<P>;
struct Pose{int x=0,y=0,d=0;bool operator==(const Pose& r)const{return x==r.x&&y==r.y&&d==r.d;}};
struct Block{string w;int a,k;};
const int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
void check(bool b,const char*s){if(!b)throw runtime_error(s);}
void move(Pose&p,char c){check(c=='L'||c=='R',"turn");p.d=(p.d+1+2*(c=='L'))%4;p.x+=dx[p.d];p.y+=dy[p.d];}
void play(Board&B,Pose&p,const string&w,Board*R=nullptr){for(char c:w){P q={p.x,p.y};bool black=B.count(q);check(black==(c=='L'),"color mismatch");if(black)B.erase(q);else B.insert(q);if(R)R->insert(q);move(p,c);}}
string rep(const string&w,int n){check(n>=0,"negative repetitions");string s;while(n--)s+=w;return s;}
int fold1(int lo,int hi,int x){return x<lo?x+4:x>=hi?x-4:x;}
bool low(int lo,int hi,int x,int d){return (d==-4&&x<lo+4)||(d==0&&lo+4<=x&&x<hi)||(d==4&&hi<=x);}
bool high(int lo,int hi,int x,int d){return (d==4&&hi-4<=x)||(d==0&&lo<=x&&x<hi-4)||(d==-4&&x<lo);}
bool axis(int lo,int hi,int l,int g,int u,int a,int k){return (u==0&&low(lo,hi,l,g)&&high(lo,hi,l,g))||(u==4&&low(lo,hi,l,g)&&high(lo,hi,l+4*(a-1),g+4*k))||(u==-4&&low(lo,hi,l-4*(a-1),g-4*k)&&high(lo,hi,l,g));}
Board load(string fn){ifstream f(fn);check(bool(f),"file");Board B;int x,y;while(f>>x>>y)check(B.insert({x,y}).second,"duplicate cell");return B;}
Board sym(const Board&A,const Board&B){Board C;set_symmetric_difference(A.begin(),A.end(),B.begin(),B.end(),inserter(C,C.end()));return C;}
P rot(P p,int n){while(n--){p={p.second,-p.first};}return p;}
int main(int argc,char**argv){
 check(argc==2,"usage: verify_connection directory");string path=string(argv[1])+"/";
 ifstream f(path+"config.txt");int K,l,h,L,H,initial,n;f>>K>>l>>h>>L>>H>>initial>>n;check(n==16&&h-l==4&&H-L==4,"config");
 vector<Block> seq(n);for(auto&b:seq)f>>b.w>>b.a>>b.k;check(bool(f),"sequence");
 auto word=[&](int k){string s;for(auto b:seq)s+=rep(b.w,b.a+k*b.k);return s;};
 auto fold=[&](P p){return P{fold1(l,h,p.first),fold1(L,H,p.second)};};
 Board B=load(path+"original-board.txt");check(int(B.size())==initial,"original count");
 Pose p;string prefix;
 for(int j=0;j<K;j++){string w=word(j);play(B,p,w);prefix+=w;check(p==(Pose{-2*(j+1),2*(j+1),0}),"pair endpoint");}
 string corner=seq[0].w;play(B,p,corner);prefix+=corner;Pose p0=p;Board B0=B,R;
 string base=word(K).substr(corner.size())+word(K+1)+corner;play(B,p,base,&R);check(p==(Pose{p0.x-4,p0.y+4,p0.d}),"base closure");
 Board pre;for(P z:B0)for(int a:{-4,0,4})for(int b:{-4,0,4}){P q={z.first+a,z.second+b};if(fold(q)==z)pre.insert(q);}
 Board delta=sym(B,pre),safe;
 vector<P> todo(delta.begin(),delta.end());
 for(size_t i=0;i<todo.size();i++){P q=fold(todo[i]);if(!safe.insert(q).second)continue;check(!R.count(q),"unsafe fold delta");todo.push_back(q);}
 vector<Block> blocks;
 for(int k:{K,K+1})for(auto b:seq)blocks.push_back({b.w,b.a+k*b.k,2*b.k});
 rotate(blocks.begin(),blocks.begin()+1,blocks.end());
 Pose q=p0;int gx=-4,gy=4,rows=0;
 for(const auto& b:blocks){
  check(b.a>=1,"positive count");Pose start=q;vector<P> coords;for(char c:b.w){coords.push_back({q.x,q.y});move(q,c);}
  int ux=q.x-start.x,uy=q.y-start.y;if(b.k)check(q.d==start.d&&((abs(ux)==4&&uy==0)||(abs(uy)==4&&ux==0)),"wall displacement");else check(b.a==1,"corner");
  for(P z:coords){check(axis(l,h,z.first,gx,b.k?ux:0,b.a,b.k),"x affine condition");check(axis(L,H,z.second,gy,b.k?uy:0,b.a,b.k),"y affine condition");rows++;}
  q.x+=(b.a-1)*ux;q.y+=(b.a-1)*uy;gx+=b.k*ux;gy+=b.k*uy;
 }
 check(q==p&&gx==-4&&gy==4,"affine closure");
 cout<<"FOLD PASS: initial "<<initial<<", prefix "<<prefix.size()<<", base "<<base.size()<<", rows "<<rows<<", delta "<<delta.size()<<", safe "<<safe.size()<<"\n";
 ifstream g(path+"reverse-witness.txt");if(!g)return 0;int phase,back,x,y,d,count;string rev;g>>phase>>back>>x>>y>>d>>count>>rev;
 check(bool(g)&&int(rev.size())==back&&phase>=0&&phase<=int(prefix.size())&&d>=0&&d<4,"reverse witness");
 auto norm=[&](P p){return rot({p.first-x,p.second-y},(4-d)%4);};
 auto denorm=[&](P p){p=rot(p,d);return P{p.first+x,p.second+y};};
 Board reduced;int a,b;while(g>>a>>b)check(reduced.insert(norm({a,b})).second,"witness duplicate");
 check(int(reduced.size())==count&&reduced==load(path+"reduced-board.txt"),"normalized board mismatch");
 reverse(rev.begin(),rev.end());Pose r;play(reduced,r,rev);Pose target;for(int i=0;i<phase;i++)move(target,prefix[i]);P z=norm({target.x,target.y});check(r==(Pose{z.first,z.second,(target.d-d+4)%4}),"phase pose");
 play(reduced,r,prefix.substr(phase));z=norm({p0.x,p0.y});check(r==(Pose{z.first,z.second,(p0.d-d+4)%4}),"fold anchor pose");
 Board expected;for(P z:B0)expected.insert(norm(z));Board diff=sym(reduced,expected);
 for(P z:diff){P q=denorm(z);while(true){check(!R.count(q),"bridge difference future read");P nq=fold(q);if(nq==q)break;q=nq;}}
 cout<<"REDUCED PASS: "<<count<<" black, bridge "<<back+prefix.size()-phase<<" moves, permanently unread differences "<<diff.size()<<"\n";
}
