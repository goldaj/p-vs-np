#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using namespace std;
using Row=vector<unsigned>;
using Matrix=array<int,100>;
using i64=long long;
constexpr int countL=10,countR=10;
inline void fill_mat(Matrix &a,const Row& l,const Row& r) {
 for(int i=0;i<countL;i++)for(int j=0;j<countR;j++) a[i*countR+j]=__builtin_parity(l[i]&r[j]);
}
inline pair<int,int> minor_rank(const Row& l,const Row& r) {
 Matrix a;fill_mat(a,l,r);int row=0,prev=1;
 for(int col=0;col<countR && row<countL;col++){
  int x=row;while(x<countL && !a[x*countR+col])++x;if(x==countL)continue;
  if(x!=row)for(int j=col;j<countR;j++)swap(a[x*countR+j],a[row*countR+j]);
  const int p=a[row*countR+col];
  for(int i=row+1;i<countL;i++){
   const int q=a[i*countR+col];
   for(int j=col+1;j<countR;j++){
    const i64 num=(i64)p*a[i*countR+j]-(i64)q*a[row*countR+j];
    a[i*countR+j]=int(num/prev);
   }
   a[i*countR+col]=0;
  }
  prev=p;++row;
 }
 return {row,abs(prev)};
}
inline int mod_rank(const Row& l,const Row& r,int prime) {
 Matrix a;fill_mat(a,l,r);int row=0;
 for(int col=0;col<countR && row<countL;col++){
  int x=row;while(x<countL&&!a[x*countR+col])++x;if(x==countL)continue;
  if(x!=row)for(int j=col;j<countR;j++)swap(a[x*countR+j],a[row*countR+j]);
  int inv=1;while((i64)a[row*countR+col]*inv%prime!=1)++inv;
  for(int i=row+1;i<countL;i++){
   int q=(i64)a[i*countR+col]*inv%prime;
   for(int j=col+1;j<countR;j++)a[i*countR+j]=int(((i64)a[i*countR+j]-(i64)q*a[row*countR+j]+(i64)prime*prime)%prime);
   a[i*countR+col]=0;
  }
  ++row;
 }
 return row;
}
vector<Row> read_bank(const char *file,unsigned size,unsigned n) {
 ifstream in(file);int nrows=0;if(!(in>>nrows)||nrows<1)throw runtime_error("invalid bank");
 vector<Row> a(nrows,Row(size));for(auto& x:a)for(auto& y:x)if(!(in>>y)||y==0||y>=(1U<<n))throw runtime_error("bad mask");
 return a;
}
int main(int argc,char **argv){
 if(argc!=5)return 2;
 const unsigned n=atoi(argv[1]),m=atoi(argv[2]);
 if(n!=5||m!=5)return 2;
 auto left=read_bank(argv[3],countL,n),right=read_bank(argv[4],countR,m);
 const unsigned total=n+m;
 map<int,i64> hist, primes;
 i64 orders=0,cases=0,checks=0,failures=0;
 for(unsigned w=1;w<(1U<<total);w+=2)if(__builtin_popcount(w)==n){
  unsigned rev=1;for(unsigned i=1;i<total;i++)if(w>>i&1)rev|=1U<<(total-i);
  if(rev<w)continue;++orders;
  array<unsigned,7> px{};unsigned iL=0,iR=0;
  for(unsigned i=0;i<total;i++){if(w>>i&1)px[iL++]=(1U<<iR)-1;else ++iR;}
  array<unsigned,128> phase{};for(unsigned i=1;i<(1U<<n);i++)phase[i]=phase[i&(i-1)]^px[__builtin_ctz(i)];
  Row l(countL);
  for(unsigned il=0;il<left.size();il++){
   for(int i=0;i<countL;i++)l[i]=phase[left[il][i]];
   for(unsigned ir=0;ir<right.size();ir++){
    const auto& r=right[ir];auto [k,h]=minor_rank(l,r);++cases;++hist[h];
    int a=h;while(a&&a%2==0)a/=2;
    for(int q=3;q<=a;q+=2)if(a%q==0){
     ++checks;if(mod_rank(l,r,q)!=k){++failures;++primes[q];if(failures<=8)cout<<"WITNESS "<<w<<" "<<il<<" "<<ir<<" "<<q<<" "<<k<<" "<<h<<"\n";}
     while(a%q==0)a/=q;
    }
   }
  }
 }
 cout<<"widths "<<n<<" "<<m<<" orders "<<orders<<" cases "<<cases<<" checks "<<checks<<" failures "<<failures<<"\n";
 for(auto [h,c]:hist)cout<<h<<":"<<c<<" ";cout<<"\n"; for(auto [q,c]:primes)cout<<"DROP "<<q<<" "<<c<<"\n";
}
