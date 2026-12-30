#include<bits/stdc++.h>
using namespace std;int dx[]={0,1,0,-1},dy[]={1,0,-1,0},seen[100][100],N;string w;vector<array<int,3>>P;
int mod(int x,int m){return (x%m+m)%m;}
void f(int x,int y,int d){int n=w.size();if(abs(x+4)+abs(y)>N-n)return;if(x==-4&&y==0&&d==0){
 map<pair<int,int>,vector<array<int,3>>>e;for(int j=0;j<n;j++){auto [x,y,c]=P[j];e[{y,mod(x,4)}].push_back({x,j,c});}bool ok=true;for(auto &[k,v]:e){sort(v.begin(),v.end());for(int i=1;i<(int)v.size();i++)if(v[i][2]==v[i-1][2])ok=false;}if(ok)cout<<w<<"\n";
 }if(n==N)return;int &r=seen[x+50][y+50],old=r;for(int c=0;c<2;c++)if(old!=c){r=c;w+=c?'L':'R';P.push_back({x,y,c});int e=mod(d+1-2*c,4);f(x+dx[e],y+dy[e],e);P.pop_back();w.pop_back();}r=old;}
int main(int argc,char**argv){N=atoi(argv[1]);memset(seen,-1,sizeof(seen));f(0,0,0);}
