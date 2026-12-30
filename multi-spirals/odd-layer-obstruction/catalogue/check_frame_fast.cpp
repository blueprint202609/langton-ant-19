#define main triple_main
#include "new_wall_triples_fast.cpp"
#undef main
int main(){vector<string>W;ifstream f("words20.txt");string w;while(f>>w)W.push_back(w);W.push_back("RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR");vector<Gate>G;for(int i=0;i<(int)W.size();i++)for(int y=-26;y<=26;y++)for(int x=0;x<4;x++)G.push_back(gate(W[i],i,x,y));mt19937 rng(1234);int checked=0,ok=0;for(int t=0;t<200000;t++){State s;bool pass=true;for(int j=0;j<3;j++){State z;if(!add(s,G[rng()%G.size()],z)){pass=false;break;}s=move(z);}if(!pass)continue;++checked;assert(closed(s)==(score(s)==0));ok+=closed(s);}cout<<"checked "<<checked<<" legal "<<ok<<endl;}
