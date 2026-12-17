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
vector<pair<U,U>> graphs;
vector<int> p8,t8;
int rem8[8]={2,2,2,3,3,3,3,2},idx8[256],gcur;
long long lowCovers=0,liftableLinks=0;
U allUU;
void enumGraph(int v,U mask){
 if(v==8){
  U ind=0;
  for(int j=0;j<56;j++){
   bool independent=true;for(int e=0;e<28;e++)if((mask>>e&1)&&(p8[e]&t8[j])==p8[e]){independent=false;break;}
   if(independent)ind|=U(1)<<j;
  }
  graphs.push_back({ind,mask});return;
 }
 vector<int> w;for(int l=v+1;l<8;l++)if(rem8[l]>0)w.push_back(l);
 for(int m=0;m<(1<<w.size());m++)if(pop(m)==rem8[v]){
  U next=mask;for(int i=0;i<(int)w.size();i++)if(m>>i&1){rem8[w[i]]--;next|=U(1)<<idx8[(1<<v)|(1<<w[i])];}
  enumGraph(v+1,next);
  for(int i=0;i<(int)w.size();i++)if(m>>i&1)rem8[w[i]]++;
 }
}
bool lift(U sel){
 ++lowCovers;
 U cover=0;
 for(int i=0;i<56;i++){
  int x=t8[i];
  if(x&128){if(gcur>>pidx[x^128]&1)cover|=U(1)<<i;}
  else{auto w=lower_bound(T.begin(),T.end(),x);if(sel>>(w-T.begin())&1)cover|=U(1)<<i;}
 }
 vector<U> avail;
 for(auto [ind,mask]:graphs)if(!(ind&~cover)){avail.push_back(mask);++liftableLinks;}
 for(U a:avail)for(U b:avail)if(((a|b)&allUU)==allUU){
  writeTriples(sel);cout<<"HIGH links "<<a<<" "<<b<<endl;return true;
 }
 return false;
}
bool dfs(U sel,U avail,U cov,int left){
 ++nodes;
 for(int v=0;v<n;v++){
  if(deg[v]<0||deg[v]>left||(deg[v]>pop(it[v]&avail)))return false;
  if(deg[v]==0)avail&=~it[v];
 }
 if(left==0) {if(cov!=full)return false;return lift(sel);}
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
int main(){
 for(int a=0;a<128;a++){int k=pop(a);if(k==2){pidx[a]=P.size();P.push_back(a);}if(k==3)T.push_back(a);if(k==4)Q.push_back(a);}
 for(int a=0;a<256;a++){int k=pop(a);if(k==2){idx8[a]=p8.size();p8.push_back(a);if(((a>>3)&15)==a>>3 && (a&7)==0)allUU|=U(1)<<(p8.size()-1);}if(k==3)t8.push_back(a);}
 enumGraph(0,0);cout<<"HIGH candidates "<<graphs.size()<<" UU "<<pop(allUU)<<endl;
 full=(U(1)<<35)-1;all=full;
 for(int i=0;i<35;i++){for(int j=0;j<35;j++)if((T[i]&Q[j])==T[i]){cvr[i]|=U(1)<<j;opt[j]|=U(1)<<i;}for(int v=0;v<n;v++)if(T[i]>>v&1)it[v]|=U(1)<<i;}
 vector<array<int,21>> act;array<int,7> p{0,1,2,3,4,5,6};
 do{if(p[0]>=3||p[1]>=3||p[2]>=3)continue;
 array<int,21> a;for(int i=0;i<21;i++){int m=0;for(int j=0;j<n;j++)if(P[i]>>j&1)m|=1<<p[j];a[i]=pidx[m];}act.push_back(a);
 }while(next_permutation(p.begin(),p.end()));
 for(int g=0;g<(1<<21);g++)if(pop(g)==8){
  bool canon=true;for(auto a:act){int y=0;for(int i=0;i<21;i++)if(g>>i&1)y|=1<<a[i];if(y<g){canon=false;break;}}
  if(!canon)continue;
  ++reps;gcur=g;
  for(int v=0;v<n;v++)deg[v]=v<3?8:7;
  for(int j=0;j<21;j++)if(g>>j&1)for(int v=0;v<n;v++)deg[v]-=(P[j]>>v&1);
  U req=0,cov=0;
  for(int i=0;i<35;i++){
    bool free=true;for(int j=0;j<21;j++)if((g>>j&1)&&((P[j]&T[i])==P[j])){free=false;break;}
    if(free){req|=U(1)<<i;cov|=cvr[i];for(int v=0;v<n;v++)deg[v]-=(T[i]>>v&1);}
  }
  if(pop(req)<=12&&dfs(req,all^req,cov,12-pop(req))){
    cout<<"LINK ";for(int j=0;j<21;j++)if(g>>j&1){for(int v=0;v<n;v++)if(P[j]>>v&1)cout<<v;cout<<" ";}cout<<endl;
    cout<<"WITNESS after "<<reps<<" orbits, "<<nodes<<" states"<<endl;return 0;
  }
 }
 cout<<"NO "<<reps<<" orbits, "<<nodes<<" states, "<<lowCovers<<" low covers, "<<liftableLinks<<" one-side liftable links"<<endl;
}
