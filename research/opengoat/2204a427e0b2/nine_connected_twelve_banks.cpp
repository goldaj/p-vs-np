#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
void run(int n){
 vector<pair<int,int>> E;
 for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)E.emplace_back(u,v);
 set<vector<int>> bank;
 const int all=(1<<n)-1;
 auto add=[&](vector<int> s){sort(s.begin(),s.end());if(s.size()!=11)abort();bank.insert(s);};
 vector<int> chosen;
 auto test=[&](){
  array<unsigned,8> adj{};
  for(int id:chosen){auto [u,v]=E[id];adj[u]|=1U<<v;adj[v]|=1U<<u;}
  unsigned reach=1, queue=1;
  while(queue){int u=__builtin_ctz(queue);queue&=queue-1;unsigned more=adj[u]&~reach;reach|=more;queue|=more;}
  if(reach!=unsigned(all))return;
  for(int i=0;i<n;i++)if(__builtin_popcount(adj[i])==int(chosen.size()))return;
  vector<int> must,maybe;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){
   auto e=[&](int i,int j){return (adj[i]>>j)&1U;};
   int ways=e(a,b)*e(c,d)+e(a,c)*e(b,d)+e(a,d)*e(b,c);
   if(ways==1){must.push_back((1<<a)|(1<<b)|(1<<c)|(1<<d));if(must.size()+chosen.size()>11)return;}
  }
  must.clear();
  array<unsigned char,256> dp{};dp[0]=1;
  for(unsigned s=1;s<=unsigned(all);s++){
   if(__builtin_parity(s))continue;
   const int a=__builtin_ctz(s);
   const unsigned r=s&(s-1);
   unsigned value=0;
   for(unsigned q=adj[a]&r;q&&value<2;q&=q-1)value+=dp[r^(q&-q)];
   dp[s]=min(2U,value);
   if(value==1){must.push_back(s);if(must.size()>11)return;}
   else if(value>1)maybe.push_back(s);
  }
  const int k=11-int(must.size());
  if(k>int(maybe.size()))return;
  auto opt=[&](auto&&self,int at,int left)->void{
   if(!left){add(must);return;}
   for(int i=at;i+left<=int(maybe.size());i++){must.push_back(maybe[i]);self(self,i+1,left-1);must.pop_back();}
  };
  opt(opt,0,k);
 };
 auto rec=[&](auto&& self,int start,int remaining)->void{
  if(!remaining){test();return;}
  for(int j=start;j+remaining<=int(E.size());j++){chosen.push_back(j);self(self,j+1,remaining-1);chosen.pop_back();}
 };
 for(int m=n-1;m<=min(9,int(E.size()));m++)rec(rec,0,m);
 // Complete multipartite eleven-edge exceptional bank.
 vector<int> kind;
 if(n==6)kind={0,1,1,2,2,2};
 if(n==7)kind={0,1,2,2,2,2,2};
 if(!kind.empty())do{
  vector<int> a;for(auto [u,v]:E)if(kind[u]!=kind[v])a.push_back((1<<u)|(1<<v));
  add(a);
 }while(next_permutation(kind.begin(),kind.end()));
 cout<<n<<" "<<bank.size()<<endl;
 ofstream out("C"+to_string(n)+".txt");out<<bank.size()<<"\n";
 for(auto &a:bank){for(int v:a)out<<v<<" ";out<<"\n";}
}
int main(){for(int n=5;n<=8;n++)run(n);}
