#include <bits/stdc++.h>
using namespace std;using U=uint32_t;
int main(int argc,char**argv){
U m[]={34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688};
const U full=(1u<<30)-1;U ac=full,bc=full, ar=0,br=525346;
for(int i:{0,1,5,6,13,23}){ac&=full^m[i];ar|=1u<<i;}
for(int i:{1,5,10,19})bc&=full^m[i];
vector<pair<int,int>> v;
for(int i=0;i<25;i++)for(int j=0;j<30;j++)if(!(m[i]>>j&1)&&!((ar>>i&1)&&(ac>>j&1))&&!((br>>i&1)&&(bc>>j&1)))v.emplace_back(i,j);
int n=v.size();assert(n==508);
vector<vector<int>> E(n);
for(int x=0;x<n;x++)for(int y=0;y<x;y++)if((m[v[x].first]>>v[y].second&1)||(m[v[y].first]>>v[x].second&1)){E[x].push_back(y);E[y].push_back(x);}
mt19937 rng(746711);if(argc<2)return 2;
ifstream in("weighted-witness.json");
string tx((istreambuf_iterator<char>(in)),{});regex d("[0-9]+");vector<U> vals;
for(sregex_iterator z(tx.begin(),tx.end(),d),e;z!=e;++z)vals.push_back(stoul(z->str()));
int old=vals.size()/2;
vector<int> seed(n,-1);
for(int x=0;x<n;x++)for(int k=0;k<old;k++)if((vals[2*k]>>v[x].first&1)&&(vals[2*k+1]>>v[x].second&1)){seed[x]=k;break;}
assert(find(seed.begin(),seed.end(),-1)==seed.end());
int max_iter=stoi(argv[1]);
for(int K=old-1;K>=12;--K){
 bool win=false;int levelbest=INT_MAX;
 for(int trial=0;trial<8&&!win;trial++){
  vector<int> col=seed;vector<vector<int>> conf(n,vector<int>(K)),tabu(n,vector<int>(K,0));
  int b=old-1; if(trial)b=rng()%old;
  for(int x=0;x<n;x++){if(col[x]==b)col[x]=rng()%K;else if(col[x]>b)col[x]--;}
  int total=0;for(int x=0;x<n;x++){for(int y:E[x])conf[x][col[y]]++;total+=conf[x][col[x]];}
  total/=2;
  for(int it=0;it<max_iter;it++){
   if(total<levelbest){levelbest=total;if(total<12||it==0)cout<<"colors "<<K<<" trial "<<trial<<" step "<<it<<" conflicts "<<total<<endl;}
   if(!total){
    ofstream out("tabu-witness.json");out<<"[";for(int j=0;j<K;j++){
     U rm=0,cm=full;for(int x=0;x<n;x++)if(col[x]==j)rm|=1u<<v[x].first;
     for(int i=0;i<25;i++)if(rm>>i&1)cm&=full^m[i];
     rm=0;for(int i=0;i<25;i++)if(!(m[i]&cm))rm|=1u<<i;
     if(j)out<<",";out<<"["<<rm<<","<<cm<<"]";
    }out<<"]\n";seed=col;old=K;win=true;break;
   }
   int x=-1,k=-1,delta=INT_MAX,ties=0;
   for(int i=0;i<n;i++)if(conf[i][col[i]])for(int j=0;j<K;j++)if(j!=col[i]){
    int h=conf[i][j]-conf[i][col[i]];if(h>delta)continue;
    if(tabu[i][j]>it && total+h>=levelbest)continue;
    if(h<delta){x=i;k=j;delta=h;ties=1;}
    else if(rng()%++ties==0){x=i;k=j;}
   }
   if(x<0)break;
   int oldc=col[x];tabu[x][oldc]=it+5+int(rng()%11)+int(.65*total);
   for(int y:E[x]){conf[y][oldc]--;conf[y][k]++;}
   col[x]=k;total+=delta;
  }
 }
 if(!win)break;
}
}
