#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <functional>
using namespace std;
using U=uint64_t;
struct E{int i,j;};
int main(){
 vector<E> E2;for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)E2.push_back({a,b});
 int Q[64][15];
 for(int x=0;x<64;x++)for(int e=0;e<15;e++)
  Q[x][e]=(__builtin_popcount(x)+((x>>E2[e].i)&1)+((x>>E2[e].j)&1))%2?-1:1;
 set<U> indicators[65];long long polynomials[65]={0};
 int limit=1;for(int j=0;j<15;j++)limit*=3;
 for(int k=1;k<limit;k++){
  int z=k,nz=0,c[15];for(int j=0;j<15;j++){int a=z%3;z/=3;c[j]=(a==2?-1:a);nz+=a!=0;}
  if(nz%3)continue;
  U mask=0;bool valid=true;
  for(int x=0;x<64;x++){
   int sum=30;for(int e=0;e<15;e++)sum+=Q[x][e]*c[e];
   if(sum%3==2){valid=false;break;}if(sum%3==1)mask|=U(1)<<x;
  }
  if(valid&&mask){int k=__builtin_popcountll(mask);polynomials[k]++;indicators[k].insert(mask);}
 }
 for(int i=1;i<=64;i++)if(polynomials[i])cout<<i<<" "<<polynomials[i]<<" "<<indicators[i].size()<<"\n";
 assert(polynomials[24]==192 && polynomials[36]==160 && polynomials[48]==60);
 for(int i=1;i<=64;i++)assert(i==24||i==36||i==48||!polynomials[i]);

 set<U> matching,triplet;
 function<void(int,vector<int>)> rec=[&](int rem,vector<int> chosen){
   if(!rem){
    for(int t=0;t<8;t++){
     U mask=0;bool valid=true;
     for(int x=0;x<64;x++){
      int val=9;for(int j=0;j<3;j++)val+=Q[x][chosen[j]]*((t>>j&1)?-1:1);
      if(val%3==2){valid=false;break;}if(val%3==1)mask|=U(1)<<x;
     }
     if(valid&&__builtin_popcountll(mask)==48)matching.insert(mask);
    }
    return;
   }
   int i=__builtin_ctz(rem);
   for(int e=0;e<15;e++)if(E2[e].i==i&&(rem>>E2[e].j&1)){
    auto v=chosen;v.push_back(e);rec(rem^(1<<i)^(1<<E2[e].j),v);
   }
 };
 rec(63,{});
 for(int mask=1;mask<64;mask+=2)if(__builtin_popcount(mask)==3){
  vector<int> a,b;
  for(int i=0;i<6;i++)((mask>>i&1)?a:b).push_back(i);
  auto code=[](int x,const vector<int>& t){return ((x>>t[0]^x>>t[1])&1)|(((x>>t[0]^x>>t[2])&1)<<1);};
  for(int u=0;u<4;u++)for(int v=0;v<4;v++){
   U y=0;for(int x=0;x<64;x++)if(code(x,a)!=u&&code(x,b)!=v)y|=U(1)<<x;
   triplet.insert(y);
  }
 }
 assert(matching==indicators[48]&&triplet==indicators[36]);
 assert(matching.size()==60&&triplet.size()==160);
 int overlap=64;
 for(auto i=triplet.begin();i!=triplet.end();i++)for(auto j=next(i);j!=triplet.end();j++)overlap=min(overlap,__builtin_popcountll(*i&*j));
 assert(overlap==16);
 cout<<"matching "<<matching.size()<<", product "<<triplet.size()<<", least pair overlap "<<overlap<<endl;
}
