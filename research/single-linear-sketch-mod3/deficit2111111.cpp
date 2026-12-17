#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
const int n=7;
vector<int> P,T,Q;
U cvr[35],it[7],opt[35];
int pidx[128],deg[7];
long long nodes=0,reps=0;
U full,all;
int pop(U x){return __builtin_popcountll(x);}
void writeTriples(U x){
 for(int i=0;i<35;i++)if(x>>i&1){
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
 for(int j=0;j<35;j++)if(!(cov>>j&1)){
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
 if(v==7){
  U indep=0;
  for(int j=0;j<35;j++){
   bool ok=true;for(int e=0;e<21;e++)if((mask>>e&1)&&(P[e]&T[j])==P[e]){ok=false;break;}
   if(ok)indep|=U(1)<<j;
  }
  gen.push_back({mask,indep});return;
 }
 vector<int> w;for(int l=v+1;l<7;l++)if(residual[l]>0)w.push_back(l);
 for(int m=0;m<(1<<w.size());m++)if(pop(m)==residual[v]){
  int next=mask;for(int j=0;j<(int)w.size();j++)if(m>>j&1){residual[w[j]]--;next|=1<<edgeID[v][w[j]];}
  genlink(v+1,next);
  for(int j=0;j<(int)w.size();j++)if(m>>j&1)residual[w[j]]++;
 }
}
const vector<pair<int,U>>& links(array<int,7> d){
 int key=0;for(int v=0;v<7;v++)key=key*4+d[v];
 auto f=cache.find(key);if(f!=cache.end())return f->second;
 copy(d.begin(),d.end(),residual);gen.clear();genlink(0,0);
 return cache.emplace(key,gen).first->second;
}
int main(){
 for(int a=0;a<128;a++){int k=pop(a);if(k==2){pidx[a]=P.size();P.push_back(a);}if(k==3)T.push_back(a);if(k==4)Q.push_back(a);}
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)edgeID[i][j]=pidx[(1<<i)|(1<<j)];
 full=(U(1)<<35)-1;all=full;
 for(int i=0;i<35;i++){for(int j=0;j<35;j++)if((T[i]&Q[j])==T[i]){cvr[i]|=U(1)<<j;opt[j]|=U(1)<<i;}for(int v=0;v<n;v++)if(T[i]>>v&1)it[v]|=U(1)<<i;}
 for(int A=0;A<=1;A++){
  int D=14-A, labelsize=4-A;
  vector<int> sets;for(int m=0;m<128;m++)if(pop(m)==labelsize)sets.push_back(m);
  long long tries=0,completions=0;
  for(int s0:sets){
   int canonical_label=( (1<<labelsize)-1 ) << (s0&1?0:1);
   if(s0!=canonical_label)continue;
   for(int s1:sets)for(int s2:sets){
    if(A==0&&(s0|s1|s2)!=127)continue;
    int S[3]={s0,s1,s2},need[3]={0,0,0};array<int,7> d[3];
    for(int v=0;v<7;v++){
     int cap=v?3:2;
     int b0=(s0>>v)&1,b1=(s1>>v)&1,b2=(s2>>v)&1;
     d[0][v]=cap-b0-b1;d[1][v]=cap-b0-b2;d[2][v]=cap-b1-b2;
     for(int e=0;e<3;e++)for(int j=0;j<21;j++)if((S[e]&P[j])==0)need[e]|=1<<j;
    }
    const auto &G=links(d[0]),&J=links(d[1]),&K=links(d[2]);
    for(auto[g,ig]:G)for(auto[j,ij]:J)if(((g|j)&need[0])==need[0]&&pop(ig|ij)<=D)
    for(auto[k,ik]:K)if(((g|k)&need[1])==need[1]&&((j|k)&need[2])==need[2]&&pop(ig|ij|ik)<=D){
      tries++;
      U req=ig|ij|ik,cov=0;
      for(int v=0;v<7;v++)deg[v]=(v?4:6)+((s0>>v)&1)+((s1>>v)&1)+((s2>>v)&1);
      for(int i=0;i<35;i++)if(req>>i&1){cov|=cvr[i];for(int v=0;v<7;v++)deg[v]-=(T[i]>>v&1);}
      if(dfs(req,all^req,cov,D-pop(req))){cout<<"WITNESS "<<A<<" labels "<<s0<<" "<<s1<<" "<<s2<<" links "<<g<<" "<<j<<" "<<k<<endl;return 0;}
    }
   }
  }
  cout<<"NO at A="<<A<<", "<<tries<<" HLL triples and "<<nodes<<" cumulative low states"<<endl;
 }
}
