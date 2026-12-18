#include <array>
#include <vector>
#include <iostream>
#include <fstream>
#include <random>
#include <algorithm>
using namespace std;
struct B{unsigned r,c;int a,h;};
vector<B> bank[4];
int main(){
 ifstream in("candidates.tsv");B t;
 while(in>>t.r>>t.c>>t.a>>t.h)bank[t.a==49?3:t.a==48?2:t.h?0:1].push_back(t);
 mt19937 gen(121843);
 int best=100000;
 unsigned ar=0,br=0,ac=0,bc=0;for(int u:{0,1,5,6,13,23})ar|=1u<<u;
 for(int u:{7,8,9,13})br|=1u<<u;
 for(int u:{2,4,7,8,12,19,23,24,28})ac|=1u<<u;
 for(int u:{0,1,5,9,13,18,21,22,25,28,29})bc|=1u<<u;
 const unsigned M[]={34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688};
 auto obj=[&](const array<B,10>& boxes){
  unsigned cols[25]={};
  for(int i=0;i<25;i++)cols[i]=((ar>>i&1)?ac:0)|((br>>i&1)?bc:0);
  int rv[25]={},cv[30]={};
  for(auto b:boxes){
   for(unsigned u=b.r;u;u&=u-1){int i=__builtin_ctz(u);cols[i]|=b.c;++rv[i];}
   for(unsigned u=b.c;u;u&=u-1)++cv[__builtin_ctz(u)];
  }
  int badcells=0,badrows=0,def=0,total=0;
  for(int i=0;i<25;i++){
   int c=30-__builtin_popcount(M[i]|cols[i]);total+=c;
   if(i>=15&&i<=19){badcells+=c;badrows+=max(0,3-rv[i]);}
   else def+=(rv[i]+(ar>>i&1)+(br>>i&1)==0);
  }
  for(int j=0;j<30;j++)def+=max(0,(j==28?2:1)-cv[j]-int(ac>>j&1)-int(bc>>j&1));
  return array<int,5>{30*(badcells+badrows+def)+total,badcells,badrows,def,total};
 };
 for(int trial=0;trial<100;trial++){
  int profile=trial%6;array<int,10> kind{};int k=0;
  kind[k++]=0;
  if(profile==5)kind[k++]=trial%2?0:1; 
  else for(int i=0;i<profile;i++)kind[k++]=2;
  for(;k<10;k++)kind[k]=3;
  array<B,10> cur;auto draw=[&](int j){auto &v=bank[kind[j]];return v[gen()%v.size()];};
  for(int j=0;j<10;j++)cur[j]=draw(j);
  auto s=obj(cur);int stale=0;
  for(int it=0;it<10000;it++){
   int j=gen()%10;auto old=cur[j];cur[j]=draw(j);auto q=obj(cur);
   if(q<s || (stale>80 && q[0]<=s[0]+30 && gen()%23==0)){s=q;stale=0;}else{cur[j]=old;++stale;}
   if(s[0]<best){
    best=s[0];cout<<profile<<" "<<s[0]<<" "<<s[1]<<" "<<s[2]<<" "<<s[3]<<" "<<s[4]<<endl;
    ofstream out("best.tsv");for(auto b:cur)out<<b.r<<" "<<b.c<<" "<<b.a<<" "<<b.h<<"\n";
   }
  }
 }
}
