#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
int main(){
 uint32_t L=1u<<24,M=L-1;
 auto rot=[M](uint32_t x){return ((x<<1)&M)|(x>>23);};
 std::ifstream in("pnp-private/cyclic/n24_survivors.txt");
 std::ofstream out("pnp-private/cyclic/n24_counterexamples.txt");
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
 return count==1553?0:3;
}
