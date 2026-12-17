#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
const int n=6;
vector<int> P,T,Q;
U cvr[35],it[7],opt[35];
int pidx[128],deg[7];
long long nodes=0,reps=0;
U full,all;
int pop(U x){return __builtin_popcountll(x);}
void writeTriples(U x){
 for(int i=0;i<(int)T.size();i++)if(x>>i&1){
  for(int j=0;j<n;j++)if(T[i]>>j&1)cout<<j;
  cout<<" ";
 }cout<<endl;
}
bool dfs(U sel,U avail,U cov,int left){
 ++nodes;
 for(int v=0;v<n;v++){
  if(deg[v]<0||deg[v]>left||(deg[v]>pop(it[v]&avail)))return false;
  if(deg[v]==0)avail&=~it[v];
 }
 if(left==0) {if(cov!=full)return false;writeTriples(sel);return true;}
 if(pop(avail)<left)return false;
 U best=0;int b=36;
 for(int j=0;j<(int)Q.size();j++)if(!(cov>>j&1)){
  U z=opt[j]&avail;int m=pop(z);if(m<b){b=m;best=z;}if(b==0)return false;
 }
 if(!best) best=avail;
 while(best){
  U bit=best&-best;best^=bit;avail^=bit;
  int i=__builtin_ctzll(bit);
  for(int v=0;v<n;v++)deg[v]-=(T[i]>>v&1);
  if(dfs(sel|bit,avail,cov|cvr[i],left-1))return true;
  for(int v=0;v<n;v++)deg[v]+=(T[i]>>v&1);
 }
 return false;
}
#include <map>
map<int,vector<pair<int,U>>> cache;
vector<pair<int,U>> gen;int residual[7];
int edgeID[7][7];
void genlink(int v,int mask){
 if(v==n){
  U indep=0;
  for(int j=0;j<(int)T.size();j++){
   bool ok=true;for(int e=0;e<(int)P.size();e++)if((mask>>e&1)&&(P[e]&T[j])==P[e]){ok=false;break;}
   if(ok)indep|=U(1)<<j;
  }
  gen.push_back({mask,indep});return;
 }
 vector<int> w;for(int l=v+1;l<n;l++)if(residual[l]>0)w.push_back(l);
 for(int m=0;m<(1<<w.size());m++)if(pop(m)==residual[v]){
  int next=mask;for(int j=0;j<(int)w.size();j++)if(m>>j&1){residual[w[j]]--;next|=1<<edgeID[v][w[j]];}
  genlink(v+1,next);
  for(int j=0;j<(int)w.size();j++)if(m>>j&1)residual[w[j]]++;
 }
}
const vector<pair<int,U>>& links(array<int,6> d){
 int key=0;for(int v=0;v<n;v++)key=key*4+d[v];
 auto f=cache.find(key);if(f!=cache.end())return f->second;
 copy(d.begin(),d.end(),residual);gen.clear();genlink(0,0);
 return cache.emplace(key,gen).first->second;
}
int main(){
 for(int a=0;a<64;a++){int k=pop(a);if(k==2){pidx[a]=P.size();P.push_back(a);}if(k==3)T.push_back(a);if(k==4)Q.push_back(a);}
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)edgeID[i][j]=pidx[(1<<i)|(1<<j)];
 full=(U(1)<<Q.size())-1;all=(U(1)<<T.size())-1;
 for(int i=0;i<(int)T.size();i++){for(int j=0;j<(int)Q.size();j++)if((T[i]&Q[j])==T[i]){cvr[i]|=U(1)<<j;opt[j]|=U(1)<<i;}for(int v=0;v<n;v++)if(T[i]>>v&1)it[v]|=U(1)<<i;}
 vector<pair<int,int>> he;for(int u=0;u<4;u++)for(int v=u+1;v<4;v++)he.push_back({u,v});
 int cap[6]={2,2,3,3,3,3};
 for(int A=0;A<=4;A++){
  int D=12-A,availHHH=(1<<A)-1; // triples identified by missing high vertex
  vector<int> opts[6];int limits[6],s[6],incs[4][6]={0};
  for(int e=0;e<6;e++){
   auto[u,v]=he[e];int k=4;
   for(int a=0;a<4;a++)if((availHHH>>a&1)&&a!=u&&a!=v)k--;
   limits[e]=k;
   for(int mask=0;mask<64;mask++)if(pop(mask)==k){
    if(e==0){
      int d=pop(mask&3);
      if(mask!=(((1<<d)-1)|(((1<<(k-d))-1)<<2)))continue;
    }
    opts[e].push_back(mask);
   }
  }
  long long choices=0,tries=0;
  auto finish=[&]()->bool{
   ++choices;
   int reqs[6]={};for(int e=0;e<6;e++)for(int j=0;j<(int)P.size();j++)if((s[e]&P[j])==0)reqs[e]|=1<<j;
   array<int,6> d[4];for(int h=0;h<4;h++)for(int v=0;v<n;v++)d[h][v]=cap[v]-incs[h][v];
   const auto &G=links(d[0]),&J=links(d[1]),&K=links(d[2]),&L=links(d[3]);
   for(auto[g,ig]:G)for(auto[j,ij]:J)if(((g|j)&reqs[0])==reqs[0]&&pop(ig|ij)<=D)
   for(auto[k,ik]:K)if(((g|k)&reqs[1])==reqs[1]&&((j|k)&reqs[3])==reqs[3]&&pop(ig|ij|ik)<=D)
   for(auto[l,il]:L)if(((g|l)&reqs[2])==reqs[2]&&((j|l)&reqs[4])==reqs[4]&&((k|l)&reqs[5])==reqs[5]&&pop(ig|ij|ik|il)<=D){
    tries++;U req=ig|ij|ik|il,cov=0;
    for(int v=0;v<n;v++){deg[v]=10-3*cap[v];for(int e=0;e<6;e++)deg[v]+=s[e]>>v&1;}
    for(int i=0;i<(int)T.size();i++)if(req>>i&1){cov|=cvr[i];for(int v=0;v<n;v++)deg[v]-=(T[i]>>v&1);}
    if(dfs(req,all^req,cov,D-pop(req))){cout<<"WITNESS A="<<A<<" labels";for(int e:s)cout<<" "<<e;cout<<" links "<<g<<" "<<j<<" "<<k<<" "<<l<<endl;return true;}
   }return false;
  };
  auto scan=[&](auto &&self,int e)->bool{
   if(e==6)return finish();
   auto[u,w]=he[e];
   for(int m:opts[e]){
    for(int v=0;v<n;v++)if(m>>v&1){++incs[u][v];++incs[w][v];}
    s[e]=m;bool ok=true;
    for(int h=0;h<4;h++)for(int v=0;v<n;v++)if(incs[h][v]>cap[v])ok=false;
    for(int f=0;f<=e&&ok;f++){
     auto[a,b]=he[f];
     for(int v=0;v<n;v++)if(!(s[f]>>v&1)&&2*cap[v]-incs[a][v]-incs[b][v]<n-limits[f]-1)ok=false;
    }
    for(int a=0;a<4&&ok;a++)if(!(availHHH>>a&1)){
     int covered=0,remaining=0;
     for(int f=0;f<6;f++)if(he[f].first!=a&&he[f].second!=a){if(f<=e)covered|=s[f];else remaining+=limits[f];}
     if(pop(covered)+remaining<n)ok=false;
    }
    if(ok&&self(self,e+1))return true;
    for(int v=0;v<n;v++)if(m>>v&1){--incs[u][v];--incs[w][v];}
   }return false;
  };
  if(scan(scan,0))return 0;
  cout<<"NO at A="<<A<<", "<<choices<<" labelings, "<<tries<<" HLL triples and "<<nodes<<" cumulative low states"<<endl;
 }
}
