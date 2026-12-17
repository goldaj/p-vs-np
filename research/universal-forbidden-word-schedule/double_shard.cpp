#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
constexpr uint16_t one[4]={0xaaaa,0xcccc,0xf0f0,0xff00};
uint16_t wire[12]={0,65535};
uint8_t orbit[65536],label[8];
uint64_t seen=0,total=0;
void rec(int i,int n) {
 if(i<0||std::popcount(seen)==35)return;
 ++total;
 uint16_t pos=one[label[i]],neg=uint16_t(~pos);
 uint16_t lo[12],hi[12];int m=0,k=0;
 for(int a=0;a<n;a++){
  uint16_t x=wire[a]&pos,y=wire[a]&neg;
  if(find(hi,hi+k,x)==hi+k)hi[k++]=x;
  if(find(lo,lo+m,y)==lo+m)lo[m++]=y;
 }
 for(int a=0;a<m;a++)for(int b=0;b<k;b++){
  uint16_t w=lo[a]|hi[b];
  uint8_t c=orbit[w];
  if(c!=255)seen|=uint64_t(1)<<c;
  if(i==0||find(wire,wire+n,w)!=wire+n)continue;
  wire[n]=w;rec(i-1,n+1);
 }
 if(i>0)rec(i-1,n);
}
vector<vector<int>> sched(int m){
 vector<vector<int>> all;vector<int>a,c(m);
 auto go=[&](auto &go,int introduced)->void{
  if(int(a.size())==2*m){all.push_back(a);return;}
  for(int j=0;j<m&&j<=introduced;j++)if(c[j]<2){
   ++c[j];a.push_back(j);go(go,max(introduced,j+1));a.pop_back();--c[j];
  }
 };
 go(go,0);return all;
}
vector<int> restrict_label(vector<int>a,int c){
 vector<int>s;int k[5]={-1,-1,-1,-1,-1},n=0;
 for(int x:a)if(x!=c){if(k[x]<0)k[x]=n++;s.push_back(k[x]);}
 return s;
}
int main(int argc,char** argv){
 fill(orbit,orbit+65536,255);int c=0;
 for(uint32_t v=1;v<65536;v++)if(std::popcount(v)==3&&orbit[v]==255){
  for(int s=0;s<16;s++){uint32_t t=0;for(int x=0;x<16;x++)if(v>>x&1)t|=1<<(x^s);orbit[t]=c;}
  c++;
 }
 assert(c==35);
 auto q4=sched(4),q5=sched(5);assert(q4.size()==105&&q5.size()==945);
 int begin=argc>1?stoi(argv[1]):0,end=argc>2?stoi(argv[2]):105;
 set<vector<int>> need;
 int surviving_first=0;
 for(auto a:q5){
  bool ok=true;
  for(int j=0;j<5;j++){auto b=restrict_label(a,j);if(b[0]==b[1])ok=false;}
  if(ok){surviving_first++;for(int j=0;j<5;j++)need.insert(restrict_label(a,j));}
 }
 cerr<<"candidates_after_leading_pair "<<surviving_first<<" required_four "<<need.size()<<endl;
 for(int k=begin;k<end;k++){
  auto a=q4.at(k);
  if(!need.count(a)){cout<<k<<" skipped"<<endl;continue;}
  copy(a.begin(),a.end(),label);seen=0;uint64_t before=total;rec(7,2);
  cout<<k<<" "<<popcount(seen)<<" "<<total-before<<endl;
 }
}
