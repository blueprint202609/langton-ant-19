// Boundary-sequence transfer. u=x-y, column u, ray r=y&1. Cell y of column; seq = crossings of boundary (left cell coord), lane goes right->left.
#include <bits/stdc++.h>
using namespace std;
typedef array<int8_t,32> St; // [0]=len, [1..len]=y normalised so first in {0,1}
struct H{size_t operator()(const St&s)const{uint64_t a=0,b=0;a*=0x9E3779B97F4A7C15ull;a^=a>>32;a+=b;a*=0xC2B2AE3D27D4EB4Full;return a^(a>>29);}};
static thread_local int LB=0; static int TVMX=getenv("TV")?atoi(getenv("TV")):999; static thread_local int TVB=TVMX;
static inline bool norm(const int*v,int n,int S,St&o){
  int mn=v[0],mx=v[0];for(int i=1;i<n;i++){mn=min(mn,v[i]);mx=max(mx,v[i]);} if(mx-mn>S)return false; {int t=0;for(int i=1;i<n;i++)t+=abs(v[i]-v[i-1]);if(t>TVB&&S<99)return false;}
  int b=v[0]-(v[0]&1);LB=b;o.fill(0);o[0]=n;for(int i=0;i<n;i++)o[i+1]=v[i]-b;return true;}
struct Ev{int y,t,k,q;}; // k=1 reflect
struct Nd{int hy,ht,ly,lt;bool hb,lb,opt;}; // between keys: prev(hy,ht) and next(ly,lt)
// g given seq in this column's coordinates. fwd: g=right seq, output left seq. col[r]=1 if black. typeA: R reflects.
template<class F> void gen(const int*g,int n,bool fwd,bool typeA,const int*col,int m,int S,F out){
  const int sh0=fwd?(typeA?0:1):0,sh1=fwd?(typeA?1:0):0;
  vector<int> el; // eligible pair starts
  for(int i=fwd?0:1;i+1<n;i+=2) if(g[i]==g[i+1]) el.push_back(i);
  for(int mask=0;mask<(1<<el.size());mask++){
    bool ab[32]={0};for(size_t j=0;j<el.size();j++)if(mask>>j&1)ab[el[j]]=1;
    int ps[32],np=0;Ev ev[32];int ne=0;
    for(int i=0;i<n;){ if(ab[i]){ev[ne]={g[i],2*np,1,ne};ne++;i+=2;} else {ps[np]=g[i];ev[ne]={g[i],2*np+1,0,ne};ne++;np++;i++;} }
    Nd nd[32];int nn=0,must=0;bool dead=false;
    for(int r=0;r<2&&!dead;r++){
      Ev e[32];int c=0;for(int i=0;i<ne;i++)if((ev[i].y&1)==r)e[c++]=ev[i];
      sort(e,e+c,[](const Ev&a,const Ev&b){return a.y!=b.y?a.y>b.y:a.q<b.q;});
      int ex=((col[r]==0)==typeA)?1:0;
      for(int i=0;i<c;i++){ if(e[i].k!=ex){ if(e[i].k){dead=true;break;} nd[nn++]={i?e[i-1].y:r,i?e[i-1].t:0,e[i].y,e[i].t,i>0,true,false};must++;ex=0;} ex^=1; }
      if(!dead&&ex==1) nd[nn++]={c?e[c-1].y:r,c?e[c-1].t:0,r,0,c>0,false,true};
    }
    if(dead||np+2*must>m)continue;
    int pmx=*max_element(ps,ps+np),pmn=*min_element(ps,ps+np);
    // enumerate bumps
    vector<pair<int,int>> b; // (slot,y) in insertion order list; permutations handled by position insertion
    vector<vector<int>> sl(np+1);
    auto tvok=[&](){int t=0,l=0,pv=0;auto ad=[&](int y){int v=y+((l&1)?sh1:sh0);if(l)t+=abs(v-pv);pv=v;l++;};for(int p=0;p<=np;p++){for(int y:sl[p]){ad(y);ad(y);}if(p<np)ad(ps[p]);}return t<=TVB;};
    if(!tvok())continue;
    function<void(int,int)> rec=[&](int i,int cnt){
      if(i==nn){ int h[64],l=0;for(int p=0;p<=np;p++){for(int y:sl[p]){h[l++]=y;h[l++]=y;} if(p<np)h[l++]=ps[p];} out(h,l);return;}
      const Nd&d=nd[i]; if(d.opt)rec(i+1,cnt);
      int rem=0;for(int j=i+1;j<nn;j++)rem+=!nd[j].opt;
      if(np+2*(cnt+1+rem)>m)return;
      int r=(d.hb?d.hy:d.lb?d.ly:d.hy)&1;
      int hi=d.hb?d.hy:pmn+S+1,lo=d.lb?d.ly:pmx-S-1; if((hi&1)!=r)hi--; 
      for(int y=hi;y>=lo;y-=2) for(int p=fwd?1:0;p<=np-(fwd?0:1);p+=2){
        if(d.hb&&y==d.hy&&2*p<=d.ht)continue; if(d.lb&&y==d.ly&&2*p>=d.lt)continue;
        for(size_t q=0;q<=sl[p].size();q++){sl[p].insert(sl[p].begin()+q,y);if(tvok())rec(i+1,cnt+1);sl[p].erase(sl[p].begin()+q);}
      }};
    rec(0,0);
  }}

// faster insertion enumeration for one lane (needs a finite TVB)
template<class F> struct G1{ F&out; int m; int sh[2]; int h[64]; int len; int pos[64]; int np; int T; int st,ed;
  struct N2{int hy,ht,ly,lt;bool hb,lb,opt;int r;}; N2 nd[64]; int nn; int rem[65];
  void rec(int i){ if(i==nn){out(h,len);return;} const N2&d=nd[i]; if(d.opt)rec(i+1); if(len+2*(1+rem[i+1])>m)return; int bud=TVB-T;
      for(int p=st;p<=np-ed;p+=2){ int f0=p?pos[p-1]+1:0,f1=p<np?pos[p]:len;
        for(int f=f0;f<=f1;f+=2){ int s0=sh[f&1],s1=sh[(f+1)&1]; bool hp=f>0,hn=f<len; int pv=hp?h[f-1]+sh[(f-1)&1]:0,nv=hn?h[f]+sh[f&1]:0; int base=(hp&&hn)?abs(pv-nv):0; int d01=abs(s0-s1);
          int lo=-1000,hi=1000; if(hp){lo=min(pv,hn?nv:pv)-bud-1;hi=max(pv,hn?nv:pv)+bud+1;} else {lo=nv-bud-1;hi=nv+bud+1;}
          if(d.hb)hi=min(hi,d.hy); if(d.lb)lo=max(lo,d.ly); if((hi&1)!=d.r)hi--;
          for(int y=hi;y>=lo;y-=2){ int dl=d01-base+(hp?abs(y+s0-pv):0)+(hn?abs(nv-y-s1):0); if(dl>bud)continue;
            if(d.hb&&y==d.hy&&2*p<=d.ht)continue; if(d.lb&&y==d.ly&&2*p>=d.lt)continue;
            for(int j=len-1;j>=f;j--)h[j+2]=h[j]; h[f]=h[f+1]=y; len+=2; for(int j=p;j<np;j++)pos[j]+=2; T+=dl;
            rec(i+1);
            T-=dl; for(int j=p;j<np;j++)pos[j]-=2; len-=2; for(int j=f;j<len;j++)h[j]=h[j+2]; } } } }
};
template<class F> void genf(const int*g,int n,bool fwd,bool typeA,const int*col,int m,int S,F out){ if(TVB>60){gen(g,n,fwd,typeA,col,m,S,out);return;}
  G1<F> Z{out}; Z.m=m; Z.sh[0]=fwd?(typeA?0:1):0; Z.sh[1]=fwd?(typeA?1:0):0; Z.st=fwd?1:0; Z.ed=fwd?0:1;
  int eli[40],nel=0; for(int i=fwd?0:1;i+1<n;i+=2)if(g[i]==g[i+1])eli[nel++]=i;
  struct E2{int y,t,k;}; auto less=[&](const E2&a,const E2&b){return a.y!=b.y?a.y>b.y:a.t<b.t;};
  for(int mask=0;mask<(1<<nel);mask++){ bool ab[64]={0};for(int j=0;j<nel;j++)if(mask>>j&1)ab[eli[j]]=1; int&np=Z.np;np=0;E2 ev[64];int ne=0;
    for(int i=0;i<n;){if(ab[i]){ev[ne++]={g[i],2*np,1};i+=2;}else{Z.h[np]=g[i];Z.pos[np]=np;ev[ne++]={g[i],2*np+1,0};np++;i++;}} if(!np)continue; Z.len=np;
    Z.nn=0;int must=0;bool dead=false;
    for(int r=0;r<2&&!dead;r++){E2 e[64];int c=0;for(int i=0;i<ne;i++)if((ev[i].y&1)==r){int j=c++;while(j>0&&less(ev[i],e[j-1])){e[j]=e[j-1];j--;}e[j]=ev[i];} int ex=((col[r]==0)==typeA)?1:0;
      for(int i=0;i<c;i++){if(e[i].k!=ex){if(e[i].k){dead=true;break;} Z.nd[Z.nn++]={i?e[i-1].y:0,i?e[i-1].t:0,e[i].y,e[i].t,i>0,true,false,r};must++;ex=0;}ex^=1;}
      if(!dead&&ex==1)Z.nd[Z.nn++]={c?e[c-1].y:0,c?e[c-1].t:0,0,0,c>0,false,true,r}; }
    if(dead||np+2*must>m)continue; Z.rem[Z.nn]=0;for(int i=Z.nn-1;i>=0;i--)Z.rem[i]=Z.rem[i+1]+!Z.nd[i].opt;
    int t=0;for(int i=1;i<np;i++)t+=abs(Z.h[i]+Z.sh[i&1]-Z.h[i-1]-Z.sh[(i-1)&1]);Z.T=t; if(t>TVB)continue; Z.rec(0); } }
// forward: state at boundary u|u+1 (coords col u) -> boundary u-1|u (coords col u-1)
template<class F> void fw(const St&s,bool A,const int*col,int m,int S,F f){int g[32];for(int i=0;i<s[0];i++)g[i]=s[i+1];
  gen(g,s[0],true,A,col,m,S,[&](int*h,int l){int v[64];for(int i=0;i<l;i++)v[i]=h[i]+((i%2==0)?(A?0:1):(A?1:0));St o;if(norm(v,l,S,o))f(o);});}
// backward: state at boundary u-1|u (coords col u-1) -> boundary u|u+1 (coords col u)
template<class F> void bw(const St&s,bool A,const int*col,int m,int S,F f){int g[32];for(int i=0;i<s[0];i++)g[i]=s[i+1]-((i%2==0)?(A?0:1):(A?1:0));
  gen(g,s[0],false,A,col,m,S,[&](int*h,int l){St o;if(norm(h,l,S,o))f(o);});}
static const char*VV="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
static const int DX[4]={0,1,0,-1},DY[4]={1,0,-1,0};
// boundary states of a path: word w from p
inline map<int,vector<int>> bounds(int x,int y,int h,const string&w){map<int,vector<int>> B;
  for(char c:w){h=(h+(c=='R'?1:3))&3;int X=x+DX[h],Y=y+DY[h];int u=x-y,v=X-Y;if(v<u)B[v].push_back(Y);else B[u].push_back(y);x=X;y=Y;}return B;}
