#define main turn_main
#include "turn_slots.cpp"
#undef main
int main(){string w,z,v;cin>>w>>z>>v;auto a=walk(w),b=walk(z),V=walk(v);Row A{0,0,V,V,a.x,a.y},B{-11,9,V,V,b.x,b.y};Events E;wall(E,A,0);wall(E,B,1);int np=0,ng=0;initdist(303);int r=solve(E,A,B,303,np,ng);cout<<r<<" gaps "<<ng<<" pair incompat "<<np<<endl;assert(r==3);}
