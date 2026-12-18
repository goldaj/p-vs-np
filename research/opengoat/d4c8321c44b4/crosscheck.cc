#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using P=array<int,16>;
P m;
array<P,16> loc;
unordered_map<uint32_t,P> sig;
long long matched=0;
constexpr uint32_t L=0x55555555u;
uint32_t add(uint32_t a,uint32_t b){
 uint32_t a1=a&L,a2=(a>>1)&L,b1=b&L,b2=(b>>1)&L;
 uint32_t a0=L^(a1|a2),b0=L^(b1|b2);
 return ((a0&b1)|(a1&b0)|(a2&b2))|(((a0&b2)|(a2&b0)|(a1&b1))<<1);
}
uint32_t neg(uint32_t a){return ((a&L)<<1)|((a>>1)&L);}
int loops(const P& p,const P& n){
 uint32_t seen=0;int t=0;
 for(int u=0;u<16;u++) if(!(seen&(1u<<u))){
  t++;int v=u;
  do{seen|=(1u<<v)|(1u<<n[v]);v=p[n[v]];}while(v!=u);
 }
 return t;
}

constexpr int MAXMOD=9;
unordered_map<uint64_t,P> exact;
void gen(uint32_t free){
 if(!free){
  matched++;const int a=loops(m,loc[0]);uint64_t key=0;
  for(int x=1;x<16;x++){int d=loops(m,loc[x])-a;key|=uint64_t(d+7)<<(4*x);}
  exact.try_emplace(key,m);return;
 }
 int u=__builtin_ctz(free);free^=1u<<u;
 for(uint32_t rem=free;rem;rem&=rem-1){int v=__builtin_ctz(rem);m[u]=v;m[v]=u;gen(free^(1u<<v));}
}
int direct(const P& p,int x){
 vector<pair<int,int>> n,m;
 for(int u=0;u<16;u++) if(u<p[u])m.emplace_back(u,p[u]);
 for(int site=0;site<4;site++)for(int b=0;b<2;b++){
  int o=4*site;if(x&(1<<site))n.emplace_back(o+b,o+2+b);else n.emplace_back(o+2*b,o+2*b+1);
 }
 int sum=0;
 for(int y=0;y<256;y++){
  array<int,16>a;int z=1;
  for(int i=0;i<8;i++){auto [u,v]=n[i];a[u]=(y>>i)&1;a[v]=1-a[u];z*=a[u]-a[v];}
  for(auto [u,v]:m) { z*=a[u]-a[v]; }
  sum+=z;
 }
 return sum;
}
int ip(int x){return ((((x>>0)&1)*((x>>2)&1)+((x>>1)&1)*((x>>3)&1))&1)?-1:1;}
int mod(int x,int n){return (x%n+n)%n;}
vector<array<int,16>> d;
array<int,16> goal;
long long survive[3]={};
bool lift(int i,int j,int k,int a,int b,int mod0,int depth){
 ++survive[depth];
 if(mod0==MAXMOD){
  cout<<"survivor indices "<<i<<" "<<j<<" "<<k<<" coeffs "<<a<<" "<<b<<" "<<3-a-b<<"\n";
  return true;
 }
 int mod1=3*mod0;
 for(int u=0;u<3;u++)for(int v=0;v<3;v++){
  int x1=a+u*mod0,x2=b+v*mod0;
  bool ok=true;
  for(int x=1;x<16;x++){
   if(mod(x1*(d[i][x]-d[k][x])+x2*(d[j][x]-d[k][x])+3*d[k][x]-goal[x],mod1)!=0){ok=false;break;}
  }
  if(ok&&lift(i,j,k,x1,x2,mod1,depth+1))return true;
 }
 return false;
}
int main(){
 uint32_t t=0;
 for(int x=0;x<16;x++){
  for(int u=0;u<16;u++)loc[x][u]=u^(((x>>(u/4))&1)?2:1);
  int b=__builtin_popcount((unsigned)x)&1;
  goal[x]=(b?-1:1)*ip(x)-1;
  t|=uint32_t(mod(goal[x],3))<<(2*x);
 }
 gen((1u<<16)-1);
 vector<uint64_t> all;for(auto& x:exact)all.push_back(x.first);sort(all.begin(),all.end());
 unordered_map<uint32_t,vector<int>> groups;
 int pow[15];pow[7]=1;
 const int ring=3*MAXMOD;
 int inv=0;for(int u=1;u<ring;u++)if(mod(-2*u,ring)==1){inv=u;break;} assert(inv);
 for(int j=8;j<15;j++)pow[j]=mod(-2*pow[j-1],ring);
 for(int j=6;j>=0;j--)pow[j]=mod(inv*pow[j+1],ring);
 for(auto key:all){
  const P& p=exact.at(key); int w0=direct(p,0);
  array<int,16> a{};uint32_t sig=0;
  for(int x=1;x<16;x++){int n=(key>>(4*x))&15;assert(pow[n]%3==1);
   int w=direct(p,x); int chi=(__builtin_popcount((unsigned)x)&1)?-1:1;
   assert(mod(chi*w-pow[n]*w0,ring)==0);
   a[x]=(pow[n]-1)/3;sig|=uint32_t(a[x]%3)<<(2*x);}
  groups[sig].push_back(d.size());d.push_back(a);
 }
 vector<uint32_t> v;for(auto& x:groups)v.push_back(x.first);sort(v.begin(),v.end());
 cout<<"All normalized tables cross-checked from the signed product.\n";
 cout<<matched<<" perfect matchings, "<<d.size()<<" exact difference vectors, "<<v.size()<<" signatures\n";
 bool found=false;
 // A zero-residue third term also represents all genuine two-term cases.
 for(auto a:v){auto it=groups.find(add(a,neg(t)));if(it!=groups.end())
  for(int i:groups.at(a))for(int j:it->second)for(int k=0;k<(int)d.size();k++)
   found=lift(i,j,k,1,2,3,1)||found;
 }
 cout<<"pair plus zero:";for(int h=1;h<=2;h++)cout<<" "<<survive[h];cout<<"\n";
 for(int sign: {1,2}){
  fill(begin(survive),end(survive),0);
  auto target=sign==1?t:neg(t);
  for(unsigned i=0;i<v.size();i++)for(unsigned j=i;j<v.size();j++){
   auto c=add(target,neg(add(v[i],v[j])));if(c<v[j])continue;
   auto it=groups.find(c);if(it==groups.end())continue;
   for(int a:groups.at(v[i]))for(int b:groups.at(v[j]))for(int z:it->second)
    found=lift(a,b,z,sign,sign,3,1)||found;
  }
  cout<<"three residues of "<<sign<<":";for(int h=1;h<=2;h++)cout<<" "<<survive[h];cout<<"\n";
 }
 cout<<"lift survives mod "<<ring<<" = "<<found<<"\n";
}
