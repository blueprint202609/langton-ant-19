#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
struct HV { size_t operator()(const vector<int>&v)const noexcept{
 size_t h=0x9e3779b97f4a7c15ULL;
 for(int x:v) h=(h^(uint64_t(x)+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2)));
 return h;}};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int n; if(!(cin>>n))return 1;
 vector<int> orig(n),own(n),next(n); int k=0;
 for(int i=0;i<n;i++){cin>>orig[i];own[i]=orig[i];k=max(k,own[i]+1);}
 vector<array<vector<int>,4>> G(n);
 for(int i=0;i<n;i++)for(int c=0;c<4;c++){
  int m;cin>>m;G[i][c].resize(m);for(int&j:G[i][c]){cin>>j;if(j<0||j>=n)return 2;}}
 int passes=0;
 for(;;){
  unordered_map<vector<int>,int,HV> map;map.reserve(n*2);
  vector<int> sig,tmp;sig.reserve(32);tmp.reserve(16);
  for(int i=0;i<n;i++){
   sig.clear();sig.push_back(own[i]);
   for(int c=0;c<4;c++){tmp.clear();for(int j:G[i][c])tmp.push_back(own[j]);sort(tmp.begin(),tmp.end());tmp.erase(unique(tmp.begin(),tmp.end()),tmp.end());sig.push_back(-1-c);sig.insert(sig.end(),tmp.begin(),tmp.end());}
   auto [j,b]=map.emplace(sig,int(map.size()));next[i]=j->second;
  }
  int nk=map.size();passes++;own.swap(next);
  if(nk<k)return 3; // partition refinement
  if(passes%10==0||nk==k)cerr<<"PARTITION PASS "<<passes<<" "<<nk<<"/"<<n<<"\n";
  if(nk==k)break;k=nk;
 }
 cout<<passes<<"\n";
 for(int a:own)cout<<a<<"\n";
}
