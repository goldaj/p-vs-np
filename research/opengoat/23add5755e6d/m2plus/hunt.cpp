#include <array>
#include <vector>
#include <iostream>
#include <fstream>
#include <random>
#include <algorithm>
using namespace std;
struct B{unsigned r,c;int a,h;};
vector<B> bank[4];
int main(int argc,char** argv){
 ifstream in("candidates.tsv");B t;
 while(in>>t.r>>t.c>>t.a>>t.h)bank[t.a==49?3:t.a==48?2:t.h?0:1].push_back(t);
 mt19937 gen(argc>1?atoi(argv[1]):121843);
 array<B,10> warm{};bool useWarm=false; ifstream saved("lazy_best.tsv");for(int i=0;i<10;i++){B b;if(!(saved>>b.r>>b.c>>b.a>>b.h))break;warm[i]=b;if(i==9)useWarm=true;}
 vector<vector<array<int,3>>> cuts; ifstream cut("cuts.txt");int m;while(cut>>m){vector<array<int,3>> s(m);for(auto &a:s)cut>>a[0]>>a[1]>>a[2];cuts.push_back(s);}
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
  int badcells=0,badrows=0,def=max(0,2-cv[28]),total=0;
  for(int i=0;i<25;i++){
   int c=30-__builtin_popcount(M[i]|cols[i]);total+=c;
   if(false){badcells+=c;badrows+=max(0,3-rv[i]);}
   else def+=(rv[i]+(ar>>i&1)+(br>>i&1)==0);
  }
  for(int j=0;j<30;j++)def+=max(0,(j==28?2:1)-cv[j]-int(ac>>j&1)-int(bc>>j&1));
  
  int unsat=0;
  for(const auto& cycle:cuts){
   bool keep=true;
   for(auto [i,j,t]:cycle){
    if(i>=0&&j>=0)keep&=!(cols[i]>>j&1);
    else if(i>=0)keep&=rv[i]+int(ar>>i&1)+int(br>>i&1)+t<3;
    else keep&=cv[j]+int(ac>>j&1)+int(bc>>j&1)+t<(j==28?4:3);
   }
   unsat+=keep;
  }
  return array<int,6>{90*(badcells+badrows+def)+65*unsat+total,badcells,badrows,def,total,unsat};
 };
 for(int trial=0;trial<18;trial++){
  int profile=trial%6;array<int,10> kind{};int k=0;
  kind[k++]=0;
  if(profile==5)kind[k++]=trial%2?0:1; 
  else for(int i=0;i<profile;i++)kind[k++]=2;
  for(;k<10;k++)kind[k]=3;
  array<B,10> cur;auto draw=[&](int j){auto &v=bank[kind[j]];return v[gen()%v.size()];};
  for(int j=0;j<10;j++)cur[j]=draw(j);
  if(useWarm && trial==0){
   cur=warm;
   for(int a=0;a<10;a++){const B b=cur[a];kind[a]=b.a==49?3:b.a==48?2:b.h?0:1;}
  }
  auto s=obj(cur);int stale=0;
  for(int it=0;it<5000;it++){
   int j=gen()%10;auto old=cur[j];cur[j]=draw(j);auto q=obj(cur);
   if(q<s || (stale>80 && q[0]<=s[0]+30 && gen()%23==0)){s=q;stale=0;}else{cur[j]=old;++stale;}
   if(s[0]<best){
    best=s[0];cout<<profile<<" "<<s[0]<<" "<<s[1]<<" "<<s[2]<<" "<<s[3]<<" "<<s[4]<<" "<<s[5]<<endl;
    ofstream out("lazy_best.tsv");for(auto b:cur)out<<b.r<<" "<<b.c<<" "<<b.a<<" "<<b.h<<"\n";
   }
  }
 }
}
