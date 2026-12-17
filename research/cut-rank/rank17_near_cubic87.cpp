#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <functional>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;
int pc(U x){return __builtin_popcount(x);}
int main(int argc,char**argv){
 int p=argc>1?atoi(argv[1]):9,d=argc>2?atoi(argv[2]):1,q=17-p,h=p-9-d,m=39+d-2*p,H=(1<<h)-1,D=1<<h,X=2<<h,Y=4<<h; 
 vector<pair<int,int>> pairs;int ix[8][8]{};
 for(int i=0;i<q;i++)for(int j=i+1;j<q;j++){ix[i][j]=ix[j][i]=pairs.size();pairs.emplace_back(i,j);}
 vector<U> tr;
 for(U x=1;x<(1u<<17);x++)if(pc(x)==3&&pc(x&((1u<<q)-1))<=3*q-m+d)tr.push_back(x);
 set<vector<int>> heavy;vector<U> sub;
 function<void(int,int)> gen=[&](int at,int qh){
  if((int)sub.size()==h){
   vector<int> perm(h),best; iota(perm.begin(),perm.end(),0);
   do{
    vector<int> t(17);
    for(int i=0;i<17;i++)for(int j=0;j<h;j++)if((sub[perm[j]]>>i)&1)t[i]|=1<<j;
    sort(t.begin(),t.begin()+q);sort(t.begin()+q,t.end());
    if(any_of(t.begin()+q,t.end(),[](int m){return pc(m)>2;}))return;
    if(best.empty()||t<best)best=t;
   }while(next_permutation(perm.begin(),perm.end()));
   heavy.insert(best);return;
  }
  for(int j=at;j<(int)tr.size();j++){
   int z=qh+pc(tr[j]&((1u<<q)-1));if(z>3*q-m+d)continue;
   bool ok=true;for(U x:sub)if(pc(x&tr[j])>1){ok=false;break;}if(!ok)continue;
   sub.push_back(tr[j]);gen(j+1,z);sub.pop_back();
  }
 };
 gen(0,0);
 uint64_t bare=0,total=0,ranks=0,large=0;int maxValid=0;
 vector<int> core,caps(q),atts(15),qs(q);
 array<U,17> M{};array<U,30> R{};array<U,256> out{};array<int,17> nbr{};
 set<vector<int>> mark;
 vector<pair<int,int>> exc;for(int i=q;i<17;i++)for(int j=i+1;j<17;j++)exc.emplace_back(i,j);
 for(const auto&t:heavy)for(int i=0;i<17;i++)for(int j=(d==1?i:i+1);j<(d==1?i+1:15);j++){
  U def=(U(1)<<i)|(U(1)<<j);if(d==2&&(t[i]&t[j]))continue;
  for(int e=0;e<=d;e++){
   int z=3*q-m+e-pc(def&((1u<<q)-1));for(int a=0;a<q;a++)z-=pc(t[a]);
   if(z<0||z>(int)pairs.size())continue;
   for(int a=(e==0?-1:0);a<(e==0?0:(int)exc.size());a++)for(int b=(e<2?a:a+1);b<(e<2?a+1:(int)exc.size());b++){
    vector<int> w=t;for(int u=0;u<17;u++)if((def>>u)&1)w[u]|=D;
    if(e>0){auto[x,y]=exc[a];if(w[x]&w[y]&(H|D))continue;w[x]|=X;w[y]|=X;}
    if(e>1){auto[x,y]=exc[b];if(w[x]&w[y]&(H|D))continue;w[x]|=Y;w[y]|=Y;}
    bool ok=true;for(int i=0;i<17;i++)if(pc(w[i])>(i<q?3:2)){ok=false;break;}if(!ok)continue;
    sort(w.begin(),w.begin()+q);sort(w.begin()+q,w.end());mark.insert(w);
   }
  }
 }
 for(const auto&t:mark){
  int excCount=(find_if(t.begin(),t.end(),[&](int a){return a&X;})!=t.end())+(find_if(t.begin(),t.end(),[&](int a){return a&Y;})!=t.end());
  int z=3*q-m+excCount;for(int i=0;i<q;i++)z-=pc(t[i]&(H|D));
  iota(qs.begin(),qs.end(),0);vector<vector<int>> perms;
  do{bool ok=true;for(int i=0;i<q;i++)if(t[i]!=t[qs[i]]){ok=false;break;}if(ok)perms.push_back(qs);}while(next_permutation(qs.begin(),qs.end()));
  function<void(int,U)> cores=[&](int start,U bm){
   if((int)core.size()!=z){
    for(int k=start;k<(int)pairs.size();k++){
     auto [a,b]=pairs[k];if(t[a]&t[b]&(H|D))continue;
     core.push_back(k);cores(k+1,bm|(U(1)<<k));core.pop_back();
    }
    return;
   }
   for(const auto&perm:perms){U m2=0;for(int c:core){auto [a,b]=pairs[c];m2|=U(1)<<ix[perm[a]][perm[b]];}if(m2<bm)return;}
   for(int i=0;i<q;i++)caps[i]=3-pc(t[i]);
   for(int k:core){auto[a,b]=pairs[k];caps[a]--;caps[b]--;}
   if(*min_element(caps.begin(),caps.end())<0)return;
   bare++;U sat=0;for(int i=0;i<q;i++)if(caps[i]==3)sat|=U(1)<<i;
   function<void(int,int)> fill=[&](int i,int last){
    if(i<17){
     int d=2-pc(t[i]);
     const int b=(i==q||t[i]!=t[i-1])?0:last;
     for(int k=b;k<(d==2?int(pairs.size()):d==1?q:1);k++){
      auto [u,v]=d==2?pairs[k]:d==1?make_pair(k,-1):make_pair(-1,-1);
      if(u>=0&&(!caps[u]||(t[i]&t[u]&(H|D))))continue;
      if(v>=0&&(!caps[v]||(t[i]&t[v]&(H|D))))continue;
      if(u>=0)caps[u]--;if(v>=0)caps[v]--;
      atts[i]=k;fill(i+1,k);
      if(u>=0)caps[u]++;if(v>=0)caps[v]++;
     }
     return;
    }
    if(any_of(caps.begin(),caps.end(),[](int c){return c!=0;}))abort();
    total++;M.fill(0);nbr.fill(0);R.fill(0);
    for(int j=q;j<17;j++)M[j]|=U(1)<<(j-q);
    for(int j=0;j<17;j++)for(int k=0;k<h;k++)if((t[j]>>k)&1)M[j]|=U(1)<<(p+k);
    int col=p+h;U excMask=0;
    for(int bit : {X,Y}){bool on=false;for(int j=q;j<17;j++)if(t[j]&bit){M[j]|=U(1)<<col;on=true;}if(on)excMask|=U(1)<<col++;}
    for(int e:core){auto [a,b]=pairs[e];M[a]|=U(1)<<col;M[b]|=U(1)<<col;col++;}
    for(int j=q;j<17;j++){
     int d=2-pc(t[j]), k=atts[j];auto[u,v]=d==2?pairs[k]:d==1?make_pair(k,-1):make_pair(-1,-1);
     if(u>=0){M[u]|=U(1)<<col;M[j]|=U(1)<<col++;nbr[j]|=1<<u;}
     if(v>=0){M[v]|=U(1)<<col;M[j]|=U(1)<<col++;nbr[j]|=1<<v;}
    }
    if(col!=30)abort();
    for(U x:M){while(x){int k=31-__builtin_clz(x);if(R[k])x^=R[k];else{R[k]=x;break;}}if(!x)return;}
    ranks++;
    int good=0;
    auto chk=[&](U x){if((x&excMask)||pc(x)!=3)return;for(U y:M)if(pc(x&y)>1)return;good++;};
    for(int s=0;s<(1<<q);s++){
     if(s){int b=__builtin_ctz(s);out[s]=out[s^(1<<b)]^M[b];}
     chk(out[s]);
     for(int i=q;i<17;i++)if(!(nbr[i]&~s)){
      U x=out[s]^M[i];chk(x);
      for(int j=i+1;j<17;j++)if(!(nbr[j]&~s)){
       U y=x^M[j];chk(y);
       for(int k=j+1;k<17;k++)if(!(nbr[k]&~s))chk(y^M[k]);
      }
     }
    }
    maxValid=max(maxValid,good);if(good>=13)large++;
   };
   fill(q,0);
  };
  cores(0,0);
 }
 cout<<"p "<<p<<" heavy "<<heavy.size()<<" marked "<<mark.size()<<" bare "<<bare<<" supports "<<total<<" rank17 "<<ranks<<" max "<<maxValid<<" candidates "<<large<<endl;
}
