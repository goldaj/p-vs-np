// Build: g++ -O3 -std=c++20 audit_six_five.cpp -o audit_six_five
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=uint64_t;
constexpr int N=6, R=64, G=44, Q=11, DEPTH=5;
constexpr U FULL=(1ull<<G)-1;
U bit[R], selectRows[R];
int choose[65][6];
std::vector<U> successor;
std::vector<int> setrows;
std::array<int,5> prefix;
std::unordered_map<U,bool> memo;
U bad=0,good=0,visited=0,nontrivial=0;int maxSize=0;
int rank4(int a,int b,int c,int d){return a+choose[b][2]+choose[c][3]+choose[d][4];}
void enumerate5(int at,int next,std::vector<U> blocks) {
 if(at==5){
  if(blocks.empty()) {good++;return;}
  auto a=prefix;
  successor[rank4(a[0],a[1],a[2],a[3])] |= selectRows[a[4]];bad++;return;
 }
 if(blocks.empty()){good+=choose[R-next][5-at];return;}
 for(int j=next;j<=R-(5-at);j++){
  prefix[at]=j;std::vector<U> after;
  for(U b:blocks){
   U x=b&bit[j],y=b^x;
   if(std::popcount(x)>Q)after.push_back(x);
   if(std::popcount(y)>Q)after.push_back(y);
  }
  enumerate5(at+1,j+1,std::move(after));
 }
}
bool pass(U p,int steps){
 if(std::popcount(p)<=Q+steps)return true;
 if(steps==0)return false;
 U key=(p<<3)|steps;
 if(auto i=memo.find(key);i!=memo.end())return i->second;
 for(int row:setrows){
  U x=p&bit[row];
  if(x&&x!=p&&pass(x,steps-1)&&pass(p^x,steps-1))return memo[key]=true;
 }
 return memo[key]=false;
}
void check(){
 U reps=0;std::array<U,G> patterns{};int n=0;
 for(int f=0;f<G;f++){
  U pattern=0;
  for(int row:setrows)if((bit[row]>>f)&1)pattern|=selectRows[row];
  bool found=false;for(int i=0;i<n;i++)if(patterns[i]==pattern){found=true;break;}
  if(!found){patterns[n++]=pattern;reps|=1ull<<f;}
 }
 if(n<=Q+DEPTH)return;
 nontrivial++;
 memo.clear();
 if(!pass(reps,DEPTH)) {
  std::cerr<<"counterexample:";for(int a:setrows)std::cerr<<" "<<a;
  std::cerr<<" projected "<<n<<"\n";std::exit(2);
 }
}
void visit(U available) {
 visited++;maxSize=std::max(maxSize,(int)setrows.size());
 if(setrows.size()>DEPTH)check();
 while(available){
  int e=std::countr_zero(available);available&=available-1;
  U left=available;int t=(int)setrows.size();
  for(int a=0;a<t;a++)for(int b=a+1;b<t;b++)for(int c=b+1;c<t;c++)
    left&=successor[rank4(setrows[a],setrows[b],setrows[c],e)];
  setrows.push_back(e);visit(left);setrows.pop_back();
 }
}
int main(){
 choose[0][0]=1;
 for(int i=1;i<=R;i++){choose[i][0]=1;for(int j=1;j<=5;j++)choose[i][j]=choose[i-1][j-1]+choose[i-1][j];}
 successor.resize(choose[R][4]);
 for(int z=0;z<R;z++){
  selectRows[z]=1ull<<z;bit[z]=2ull;int f=2;
  for(int i=0;i<N;i++)bit[z]|=U((z>>i)&1)<<f++;
  for(int i=0;i<N;i++)bit[z]|=U(1^((z>>i)&1))<<f++;
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
   int a=(z>>i)&1,b=(z>>j)&1;bit[z]|=U(a&b)<<f++;bit[z]|=U(a|b)<<f++;
  }
  if(f!=G)std::abort();
 }
 enumerate5(0,0,{FULL});
 if(good+bad!=(U)choose[R][5])return 3;
 std::cerr<<"good "<<good<<" bad "<<bad<<"\n";
 visit(~0ull);
 std::cout<<"good "<<good<<" bad "<<bad<<" visited "<<visited<<" maxSize "<<maxSize<<" nontrivial "<<nontrivial<<"\n";
}
