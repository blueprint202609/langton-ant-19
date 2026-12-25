// 定理12の仮定を、実際の渦の後半の周で確かめる。入力: name / x y h / n / 黒マス。V の極大な繰り返し(長さ>=MINB ブロック)を壁とし、間を角とする。
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
static const int DX[4]={0,1,0,-1},DY[4]={1,0,-1,0};
static const int S=4096; // 盤 [-2048,2048)
int main(int argc,char**argv){
  int T=atoi(argv[1]); const int MINB=atoi(argv[2]); string V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
  vector<int> last(S*S); vector<unsigned char> col(S*S),ini(S*S);
  string name; int sx,sy,sh,nb; 
  while(cin>>name>>sx>>sy>>sh>>nb){
    vector<pair<int,int>> B(nb); for(auto&b:B)cin>>b.first>>b.second;
    int ox=S/2-sx,oy=S/2-sy; fill(last.begin(),last.end(),-1); fill(col.begin(),col.end(),0); fill(ini.begin(),ini.end(),0);
    bool bad=false; for(auto&b:B){int x=b.first+ox,y=b.second+oy; if(x<0||y<0||x>=S||y>=S){bad=true;break;} col[x*S+y]=ini[x*S+y]=1;}
    if(bad){printf("%s SKIP far\n",name.c_str());continue;}
    vector<int> X(T+1),Y(T+1),prv(T); vector<char> c(T),H(T+1);
    int x=S/2,y=S/2,h=sh; int n=0;
    for(int t=0;t<T;t++){ if(x<1||y<1||x>=S-1||y>=S-1)break; int id=x*S+y; X[t]=x;Y[t]=y;H[t]=h;prv[t]=last[id];last[id]=t; c[t]=col[id]; h=(h+(c[t]?3:1))&3; col[id]^=1; x+=DX[h];y+=DY[h]; n=t+1;}
    X[n]=x;Y[n]=y;H[n]=h;
    // 周期32の極大区間
    struct P{int e,f; /*角の始まり=前の壁の終わり, 壁の始まり*/ int a; int hd,Dx,Dy; string u;};
    vector<array<int,3>> runs; // f, e, a
    int st=0; 
    auto isV=[&](int t){ if(t+32>n)return false; for(int j=0;j<32;j++) if((c[t+j]?'L':'R')!=V[j])return false; return true;};
    for(int t=0;t+32<n;){ if(!isV(t)){t++;continue;} int a=0,s=t; while(isV(t)){a++;t+=32;} if(a>=MINB)runs.push_back({s,t,a}); }
    if(runs.size()<40){printf("%s SKIP runs\n",name.c_str());continue;}
    runs.pop_back(); int R=runs.size();
    vector<string> u(R); for(int i=1;i<R;i++){u[i]="";for(int t=runs[i-1][1];t<runs[i][0];t++)u[i]+=c[t]?'L':'R';}
    // 1周の部分の数 m0: 向きが m0 で、角の語が 2*m0 で繰り返す最小
    int m0=0; for(int m=2;m<R/8;m++){bool ok=true; int need=6*m; for(int i=R-1;i>R-1-need&&ok;i--){ if(i-2*m<1||u[i]!=u[i-2*m]||H[runs[i][0]]!=H[runs[i-m][0]]) ok=false; if(ok&&hypot(X[runs[i][0]]-X[runs[i-m][0]],Y[runs[i][0]]-Y[runs[i-m][0]])>40) ok=false;} if(ok){m0=m;break;}}
    if(!m0){printf("%s SKIP nolap runs=%d\n",name.c_str(),R);continue;}
    // 周期的な部分の始まり
    int b=R-1; while(b-2*m0>=1&&u[b]==u[b-2*m0])b--; b++; // b から先は u[i]=u[i-2m0]
    // 壁の伸び e_i (2周)
    bool lin=true; vector<int> E(m0); for(int j=0;j<m0;j++){int i=R-1-j; E[i%m0]=runs[i][2]-runs[i-2*m0][2];} int bl=R; 
    for(int i=R-1;i-2*m0>=1;i--){ if(runs[i][2]-runs[i-2*m0][2]!=E[i%m0]) break; bl=i; }
    int L0=max({b,bl,1}); 
    // 有界な壁を角に含める
    vector<int> lng; for(int j=0;j<m0;j++) if(E[j]>0) lng.push_back(j); int mm=lng.size(); if(mm<3){printf("%s FEW long=%d m0=%d\n",name.c_str(),mm,m0);continue;}
    // 新しい部分番号: 走り i の直前の壁の終わりから。部分の境界 = 長い壁の終わり
    vector<int> endt,num,startw,A; for(int i=1;i<R;i++){int p=lower_bound(lng.begin(),lng.end(),i%m0)-lng.begin(); if(p<mm&&lng[p]==i%m0){endt.push_back(runs[i][1]);startw.push_back(runs[i][0]);num.push_back(p);A.push_back(runs[i][2]);}}
    int N=endt.size(); // 部分 n: [endt[n-1],endt[n]) 番号 num[n]
    if(argc>3){ // 状態の列を書き出す: 角の語と、1周前からの位置の差(壁の向きで回す)
      for(int k=mm+1;k<N;k++){ if(endt[k-1]<atoi(argv[3]))continue; int e=endt[k-1],e0=endt[k-1-mm]; int d=H[e]; int dx=X[e]-X[e0],dy=Y[e]-Y[e0]; for(int r=0;r<d;r++){int z=dx;dx=-dy;dy=z;} string w;for(int t=e;t<startw[k];t++)w+=c[t]?'L':'R'; printf("S %s %d %zu %d %d %d\n",name.c_str(),mm,hash<string>{}(w),dx,dy,A[k]); } continue; }
    // (iii)
    double C=0; int from=max(mm+1,N-6*mm); for(int k=from;k<N;k++) C=max(C,(double)max(abs(X[endt[k]]-X[endt[k-mm]]),abs(Y[endt[k]]-Y[endt[k-mm]])));
    // (v) 続く長い壁の向き
    bool opp=false; for(int k=from;k<N;k++){int d1x=X[endt[k-1]]-X[startw[k-1]],d1y=Y[endt[k-1]]-Y[startw[k-1]],d2x=X[endt[k]]-X[startw[k]],d2y=Y[endt[k]]-Y[startw[k]]; if((ll)d1x*d2y-(ll)d1y*d2x==0&&(ll)d1x*d2x+(ll)d1y*d2y<0)opp=true;}
    // (iv)
    auto part=[&](int t){return int(upper_bound(endt.begin(),endt.end(),t)-endt.begin());};
    ll reads=0,vis=0,wrong=0,black=0,pre=0; int lag=0; double K=0; 
    int f2=max(from,N-4*mm);
    for(int k=f2;k<N;k++) for(int t=endt[k-1];t<endt[k];t++){ reads++; if(ini[X[t]*S+Y[t]])black++; for(int q=prv[t];q>=0;q=prv[q]){vis++; int p=part(q); if(p==0){pre++;continue;} lag=max(lag,k-p); int d=((k-p)%mm+mm)%mm; if(d!=0&&d!=1&&d!=mm-1)wrong++; 
          if(d==1&&p%1==0){K=max(K,(double)max(abs(X[t]-X[endt[k-1]]),abs(Y[t]-Y[endt[k-1]])));}
          else if(d==mm-1){int e=endt[k]; K=max(K,(double)max(abs(X[t]-X[e]),abs(Y[t]-Y[e])));} } }
    printf("%s ok steps=%d m0=%d m=%d laps=%d linear_from_lap=%d C=%g opp=%d reads=%lld visits=%lld nonneighbour=%lld black=%lld pre=%lld lag_parts=%d q=%d K=%g minlong=%d\n",name.c_str(),n,m0,mm,R/m0,L0/m0,C,opp,reads,vis,wrong,black,pre,lag,(lag+mm-1)/mm,K,*min_element(A.begin()+f2,A.end()));
    fflush(stdout);
  }
}
