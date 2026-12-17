#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Points=bitset<216>;
using Choices=bitset<128>;
vector<Points> masks;
vector<Choices> incidence;
vector<array<int,3>> params;
vector<int> chosen;
long long visits=0;
bool cover(Points U, Choices avail,int remaining){
 ++visits;
 if(U.none())return true;
 if(remaining==0)return false;
 int nopts=129; Choices branch;
 for(int j=0;j<(int)incidence.size();j++)if(U[j]){
  Choices c=avail&incidence[j];
  if(c.none())return false;
  if((int)c.count()<nopts){nopts=c.count();branch=c;}
 }
 vector<pair<int,int>> ranked;
 array<int,10> top{};
 for(int i=1;i<(int)masks.size();i++)if(avail[i]){
  int gain=(U&masks[i]).count();
  if(branch[i])ranked.emplace_back(gain,i);
  for(int j=0;j<remaining;j++)if(gain>top[j])swap(gain,top[j]);
 }
 if(accumulate(top.begin(),top.end(),0)<(int)U.count())return false;
 sort(ranked.rbegin(),ranked.rend());
 for(auto [gain,i]:ranked){
  avail.reset(i); // siblings exclude earlier candidates for the selected uncovered point
  chosen.push_back(i);
  if(cover(U&~masks[i],avail,remaining-1))return true;
  chosen.pop_back();
 }
 return false;
}
int main(){
 for(int q:{3,5,7}){
  int d=q-1,a=0;
  for(int x=1;x<q;x++){bool sq=false;for(int y=0;y<q;y++)if(y*y%q==x)sq=true;if(!sq){a=x;break;}}
  vector<array<int,3>> pts; for(int z=1;z<q;z++)for(int y=1;y<q;y++)for(int x=1;x<q;x++)pts.push_back({x,y,z});
  Points full;for(int i=0;i<(int)pts.size();i++)full.set(i);
  params.clear();masks.clear();
  for(auto t:pts){
   Points s;
   for(int i=0;i<(int)pts.size();i++){
    int x=t[0]*pts[i][0]%q,y=t[1]*pts[i][1]%q,z=t[2]*pts[i][2]%q;
    if(((x+y+z)*(x+y+z)-4*y*z-a)%q==0)s.set(i);
   }
   assert((int)s.count()==q*d);
   if(find(masks.begin(),masks.end(),s)==masks.end()){masks.push_back(s);params.push_back(t);}
  }
  incidence.assign(pts.size(),{});
  Choices avail;
  for(int i=0;i<(int)masks.size();i++)for(int j=0;j<(int)pts.size();j++)if(masks[i][j])incidence[j].set(i);
  for(int i=1;i<(int)masks.size();i++)avail.set(i);
  cout<<"q="<<q<<" pieces="<<masks.size()<<endl;
  for(int k=((int)pts.size()+q*d-1)/(q*d);k<=9;k++){
   visits=0;chosen={0};
   bool yes=cover(full&~masks[0],avail,k-1);
   cout<<k<<" "<<visits<<" "<<(yes?"YES":"NO")<<endl;
   if(yes){ for(int i:chosen){auto t=params[i];cout<<"("<<t[0]<<","<<t[1]<<","<<t[2]<<") ";}cout<<endl;break;}
  }
 }
}
