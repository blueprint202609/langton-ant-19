#include <bits/stdc++.h>
using namespace std;
const int S=2048,O=S/2,N=S*S;
int idx(int x,int y){return (x+O)+(y+O)*S;}
int X(int p){return p%S-O;}int Y(int p){return p/S-O;}
int ds[]={S,1,-S,-1};
bool inside(int x,int y){return x>=-O&&x<O&&y>=-O&&y<O;}
uint64_t rng=0x13573567f00dd00dULL;
uint64_t rand64(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
int main(int argc,char**argv){
 int shard=atoi(argv[1]),trials=atoi(argv[2]),steps=atoi(argv[3]);rng+=shard*0x1337357ULL;
 ifstream in("support.txt"),bs(argc>4?argv[4]:"best-phase.txt");
 int l,h,L,H,n,m;in>>l>>h>>L>>H>>n>>m;
 auto fold=[](int z,int a,int b){return z<a?z+4:z>=b?z-4:z;};
 vector<uint8_t> support(N),B(N);vector<int> last(N,-1),q;q.reserve(N);
 int x,y,t,p,d,cost0; bs>>t>>x>>y>>d>>cost0; p=idx(x,y);int start=p,dir=d,phase=t;
 vector<int> init;
 for(int j=0;j<cost0;j++){bs>>x>>y;assert(inside(x,y));B[idx(x,y)]=1;init.push_back(idx(x,y));}
 for(int j=0;j<n;j++){in>>x>>y;assert(inside(x,y));int z=idx(x,y);if(!support[z])support[z]=1,q.push_back(z);}
 for(size_t j=0;j<q.size();j++){
  int a=X(q[j]),b=Y(q[j]);
  for(int u:{-4,0,4})for(int v:{-4,0,4}){
   int A=a+u,C=b+v;if(!inside(A,C)||fold(A,l,h)!=a||fold(C,L,H)!=b)continue;
   int z=idx(A,C);if(!support[z])support[z]=1,q.push_back(z);
  }
 }
 for(int j=0;j<m;j++){in>>x>>y>>t;assert(inside(x,y));last[idx(x,y)]=t;if(t>=phase)support[idx(x,y)]=1;}
 for(int z:init)assert(support[z]);
 cerr<<"support "<<count(support.begin(),support.end(),1)<<" initial "<<cost0<<" phase "<<phase<<"\n";
 vector<int> stamp(N,0);vector<uint8_t> val(N,0);vector<int> changes;changes.reserve(steps);string turns;turns.reserve(steps);
 int best=cost0;vector<vector<int>> elites; vector<int> escores; vector<int> bestpath;
 // Reconstruct free-choice chromosomes from verified earlier paths.
 if(argc>5){
  for(int a=5;a<argc;a++){
   ifstream f(argv[a]);int ph,len,xx,yy,dd,bc;string rev;f>>ph>>len>>xx>>yy>>dd>>bc>>rev;
   if(ph!=phase||int(rev.size())!=len)continue;
   vector<int> ch;int p0=start,d0=dir,cp=cost0;
   int id=-a;
   for(char c:rev){
    int v=p0-ds[d0];int b=c=='L';
    if(stamp[v]==id)assert(b==1-val[v]);
    else if(support[v])assert(b==1-B[v]);
    else ch.push_back(b);
    cp+=b-(stamp[v]==id?val[v]:(support[v]?B[v]:0));stamp[v]=id;val[v]=b;p0=v;d0=(d0-1+2*b+4)&3;
   }
   assert(cp==bc&&X(p0)==xx&&Y(p0)==yy&&d0==dd);
   elites.push_back(ch);escores.push_back(bc);
   cerr<<"seed "<<bc<<" len "<<len<<" free "<<ch.size()<<"\n";
  }
 }
 for(int tr=1;tr<=trials;tr++){
  int cost=cost0;d=dir;p=start;changes.clear();turns.clear();
  int nc=0,free=0;
  int localbest=cost0,localcut=0;
  vector<int> choices,pref;
  if(!elites.empty() && (tr%10)!=0){
   int j=rand64()%elites.size();
   if(tr%3==0){int a=rand64()%elites.size();if(escores[a]<escores[j])j=a;}
   pref=elites[j];
   int mut=1+rand64()%5;
   for(int z=0;z<mut && !pref.empty();z++)pref[rand64()%pref.size()]^=1;
   if(tr%4==0 && !pref.empty())pref.resize(rand64()%pref.size());
  }
  int bias=(tr%8==0?0:tr%8==1?2:tr%8==2?10:tr%8==3?20:tr%8==4?35:tr%8==5?50:tr%8==6?70:95);
  for(int k=0;k<steps;k++){
   int px=X(p),py=Y(p);if(px<=-O+1||px>=O-2||py<=-O+1||py>=O-2)break;
   int z=p-ds[d],before;
   if(stamp[z]==tr)before=1-val[z];
   else if(support[z])before=1-B[z];
   else{
    free++; before=(rand64()%100<bias);
    // a free white predecessor costs zero; choose a black predecessor if its
    // next backwards cell is currently black, with adjustable exploitation.
    if(tr%5!=0){
     auto value=[&](int r){return stamp[r]==tr?int(val[r]):support[r]?int(B[r]):-1;};
     int r0=z-ds[(d+3)&3],r1=z-ds[(d+1)&3];
     if(r0>=0&&r0<N&&r1>=0&&r1<N){
      int a=value(r0),b=value(r1);
      if(a==1&&b!=1)before=0;
      if(b==1&&a!=1&&rand64()%100<75)before=1;
     }
    }
   }
   if(stamp[z]!=tr&&!support[z]){
    if(free<=(int)pref.size())before=pref[free-1];
    choices.push_back(before);
   }
   bool touched=stamp[z]==tr;
   int current=touched?val[z]:(support[z]?B[z]:0);
   if(!touched){stamp[z]=tr;changes.push_back(z);}
   cost+=before-current;val[z]=before;p=z;d=(d-1+2*before+4)&3;turns.push_back(before?'L':'R');
   if(k>0&&cost<localbest){localbest=cost;localcut=(int)choices.size();}
   if(cost<best){
    best=cost;ofstream o("rev-best-"+to_string(shard)+".txt");o<<phase<<" "<<k+1<<" "<<X(p)<<" "<<Y(p)<<" "<<d<<" "<<cost<<"\n";
    o<<turns<<"\n";int cnt=0;
    for(int r:init)if(stamp[r]!=tr||val[r]){o<<X(r)<<" "<<Y(r)<<"\n";cnt++;}
    for(int r:changes)if(val[r]&&!B[r]){o<<X(r)<<" "<<Y(r)<<"\n";cnt++;}
    assert(cnt==cost);
    cout<<"BEST "<<tr<<" "<<k+1<<" "<<cost<<" "<<X(p)<<" "<<Y(p)<<" "<<d<<" free "<<free<<endl;
   }
  }
  choices.resize(localcut);
  if(!choices.empty()){
   if(elites.size()<48){elites.push_back(choices);escores.push_back(localbest);}
   else{
    int j=rand64()%elites.size();
    for(int k=0;k<3;k++){int a=rand64()%elites.size();if(escores[a]>escores[j])j=a;}
    if(localbest<escores[j] || tr%100==0){elites[j]=choices;escores[j]=localbest;}
   }
  }
  if(tr%100==0)cerr<<"progress "<<tr<<" best "<<best<<" final "<<cost<<" free "<<free<<endl;
 }
}
