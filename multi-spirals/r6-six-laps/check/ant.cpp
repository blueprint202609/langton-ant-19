// bare Langton ant on a bitmap, written for the independent check. white: right, black: left.
// usage: ant cells.txt x0 y0 h0 steps out.bits      -> writes the turns (1 = R) packed, prints final pose and black count
//        ant cells.txt x0 y0 h0 0 - formula.txt G [black.i32]  -> compares every turn with the formula for G generations; then writes the black cells of the board (x y as int32)
// heading 0=+y,1=+x,2=-y,3=-x ; the ant turns on the cell it stands on, flips it, then moves
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <fstream>
#include <iostream>
using namespace std; typedef int64_t ll;
static const ll OFF=46000,W=92000; static vector<uint64_t> B; static ll blacks=0;
static inline bool flip(ll x,ll y){ ll a=(y+OFF)*W+(x+OFF); uint64_t m=1ull<<(a&63); uint64_t&w=B[a>>6]; bool b=w&m; w^=m; blacks+=b?-1:1; return b; }
int main(int c,char**v){ B.assign(W*W/64+1,0); {ifstream f(v[1]); ll n,x,y; f>>n; ll k=0; while(f>>x>>y){ ll a=(y+OFF)*W+(x+OFF); uint64_t m=1ull<<(a&63); if(B[a>>6]&m){puts("duplicate cell");return 1;} B[a>>6]|=m; k++; } if(k!=n){printf("count differs %lld %lld\n",(long long)n,(long long)k);return 1;} blacks=k; printf("black cells %lld\n",(long long)k);}
  ll x=atoll(v[2]),y=atoll(v[3]); int h=atoi(v[4]); ll N=atoll(v[5]); const ll D[4]={W,1,-W,-1}; ll a=(y+OFF)*W+x+OFF;
  auto step=[&]()->bool{ uint64_t m=1ull<<(a&63); uint64_t&w=B[a>>6]; bool b=w&m; w^=m; blacks+=b?-1:1; h=(h+(b?3:1))&3; a+=D[h]; return !b; };
  if(N){ vector<uint8_t> o(N/8+1,0); for(ll t=0;t<N;t++) if(step()) o[t>>3]|=1<<(t&7); FILE*f=fopen(v[6],"wb"); fwrite(o.data(),1,o.size(),f); fclose(f); printf("end %lld %lld %d black %lld\n",(long long)(a%W-OFF),(long long)(a/W-OFF),h,(long long)blacks); return 0; }
  // formula: number of parts; each part: text word, then a, b meaning V^(a+b*n) after it (n = 0,1,2..)
  ifstream f(v[7]); int P; f>>P; vector<string> w(P); vector<ll> A(P),C(P); for(int i=0;i<P;i++){f>>w[i]>>A[i]>>C[i]; if(w[i]=="-")w[i]="";} string V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; ll G=atoll(v[8]),T=0;
  for(ll g=0;g<G;g++){ for(int i=0;i<P;i++){ for(char q:w[i]){ if(step()!=(q=='R')){printf("DIFFERENT at generation %lld part %d step %lld\n",(long long)g,i,(long long)T);return 2;} T++; } for(ll k=A[i]+C[i]*g;k>0;k--)for(char q:V){ if(step()!=(q=='R')){printf("DIFFERENT (wall) at generation %lld part %d step %lld\n",(long long)g,i,(long long)T);return 2;} T++; } }
    ll X=a%W,Y=a/W; if(X<50||Y<50||X>W-50||Y>W-50){printf("edge of the map at generation %lld\n",(long long)g);return 3;}
    if(g<3||g%200==199||g==G-1){printf("generation %lld ok: steps so far %lld, ant %lld %lld heading %d, black %lld\n",(long long)(g+1),(long long)T,(long long)(X-OFF),(long long)(Y-OFF),h,(long long)blacks);fflush(stdout);} }
  if(c>9){ FILE*o=fopen(v[9],"wb"); for(size_t i=0;i<B.size();i++) for(uint64_t m=B[i];m;m&=m-1){ ll k=(ll)i*64+__builtin_ctzll(m); int32_t q[2]={(int32_t)(k%W-OFF),(int32_t)(k/W-OFF)}; fwrite(q,4,2,o); } fclose(o); }
}
