#include <algorithm>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
int main(int argc, char **argv){
 uint32_t L=1u<<26,M=L-1;
 auto rot=[M](uint32_t x){return ((x<<1)&M)|(x>>25);};
 std::ifstream in(argc>1 ? argv[1] : "n26_survivors.txt");
 std::ofstream out(argc>2 ? argv[2] : "n26_counterexamples.txt");
 size_t n, count=0;uint32_t largest=0;
 while(in>>n){
  std::vector<std::pair<uint32_t,uint32_t>> cov;
  for(size_t j=0;j<n;j++){
   uint32_t a,b;int p;in>>a>>b>>p;
   while(p--){cov.emplace_back(a,b);a=rot(a);b=rot(b);}
  }
  uint32_t gap=0;
  for(uint32_t w=1;w<L;w++){
   bool missing=true;
   for(auto [s,p]:cov)if((w&s)==p){missing=false;break;}
   if(missing){gap=w;break;}
  }
  if(!gap){std::cout<<"CAP WITNESS "<<count<<'\n';return 2;}
  largest=std::max(largest,gap); count++;out<<gap<<'\n';
 }
 std::cout<<"verified "<<count<<" residual candidates; largest missed word "<<largest<<"\n";
 return count==26?0:3;
}
