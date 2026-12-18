#include <array>
#include <vector>
#include <iostream>
#include <cstdlib>
#include <functional>
using namespace std;
struct ChartPair{ int even[2],odd[2],ec[8],oc[8],out[4],rest[16]; };
ChartPair cuts[6][6];
using Partition = array<array<int,2>,3>;
constexpr Partition partitions[4]={
 {{{0,2},{1,4},{3,5}}}, {{{0,3},{1,4},{2,5}}},
 {{{0,3},{1,5},{2,4}}}, {{{0,4},{1,3},{2,5}}}
};
int parity(int x){return __builtin_parity(unsigned(x));}
int embed(int x,int a,int b){return ((x&1)<<a)|((x>>1)<<b);}
constexpr int P=MODULUS;
int mod(int x){int a=x%P;return a<0?a+P:a;}
int inverse(int x){for(int y=1;y<P;y++)if(mod(x*y)==1)return y;abort();}
void setup(){
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){
  auto &z=cuts[a][b]; int e=0,o=0;
  z.even[0]=0; z.even[1]=(1<<a)|(1<<b); z.odd[0]=1<<a; z.odd[1]=1<<b;
  for(int m=0;m<64;m++)if(!(m&z.even[1])){if(parity(m))z.oc[o++]=m;else z.ec[e++]=m;}
  for(int i=0;i<4;i++)z.out[i]=embed(i,a,b);
 }
}
int rowrank(const int *f,const int *m,const int *c){
 int j=0;while(j<8&&!f[m[0]|c[j]]&&!f[m[1]|c[j]])j++;
 if(j==8)return 0;
 int a=f[m[0]|c[j]],b=f[m[1]|c[j]];
 while(++j<8)if(mod(a*f[m[1]|c[j]]-b*f[m[0]|c[j]]))return 2;
 return 1;
}
bool rank_one(int *x){
 int j=0;while(j<16&&!x[j])j++;if(j==16)return false;
 int a=j/4,b=j%4;
 for(int u=0;u<4;u++)for(int v=0;v<4;v++)if(mod(x[j]*x[4*u+v]-x[4*a+v]*x[4*u+b]))return false;
 return true;
}
bool axis_test(const int *f,const Partition &ps,int d){
 int q[4][16], k=0, ii=(d+1)%3,jj=(d+2)%3;
 int A=ps[d][0],B=ps[d][1];
 for(int s=0;s<4;s++)for(int a=0;a<4;a++)for(int b=0;b<4;b++)
  q[s][4*a+b]=f[embed(s,A,B)|embed(a,ps[ii][0],ps[ii][1])|embed(b,ps[jj][0],ps[jj][1])];
 for(int j=0;j<16&&k<4;j++){
  int i=k;while(i<4&&!q[i][j])i++;if(i==4)continue;
  for(int h=0;h<16;h++)swap(q[i][h],q[k][h]);
  int inv=inverse(q[k][j]);
  for(int h=j;h<16;h++)q[k][h]=mod(inv*q[k][h]);
  for(int u=k+1;u<4;u++){int v=q[u][j];for(int h=j;h<16;h++)q[u][h]=mod(q[u][h]-v*q[k][h]);}
  k++;
 }
 if(k!=3)abort();
 int v[4][3],count=0;
 for(int a=0;a<P;a++)for(int b=0;b<P;b++)for(int c=0;c<P;c++){
  int first=(a?a:(b?b:c));if(first!=1)continue;
  int row[16];for(int j=0;j<16;j++)row[j]=mod(a*q[0][j]+b*q[1][j]+c*q[2][j]);
  if(rank_one(row)){if(count==3)return false;v[count][0]=a;v[count][1]=b;v[count++][2]=c;}
 }
 if(count!=3)return false;
 const auto &a=v[0]; const auto &b=v[1]; const auto &c=v[2];
 return mod(a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))!=0;
}
int main(){
 setup(); int masks[15], e=0;for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)masks[e++]=(1<<a)|(1<<b);
 int quartic[15], ci=0;
 for(int s=0;s<64;s++)if(__builtin_popcount(unsigned(s))==4)quartic[ci++]=s;
 unsigned long long ranks[4]={}, passes[4]={};
 int f[64]={}, d[15]={}; f[0]=1;
 unsigned long long count=0;
 auto pass_chart=[&](){++count;
  for(int j=0;j<15;j++)f[masks[j]]=d[j];
  for(int mask:quartic){
   int v=mask,a=v&-v; v^=a;int b=v&-v;v^=b;int c=v&-v; int d0=v^c;
   f[mask]=mod(f[a|b]*f[c|d0]-f[a|c]*f[b|d0]+f[a|d0]*f[b|c]);
  }
  f[63]=mod(f[3]*f[60]-f[5]*f[58]+f[9]*f[54]-f[17]*f[46]+f[33]*f[30]);
  int r[6][6]={};
  for(int z=0;z<4;z++){
   bool ok=true;
   for(auto ab:partitions[z]){
    int a=ab[0],b=ab[1]; if(!r[a][b]){auto &c=cuts[a][b]; r[a][b]=1+rowrank(f,c.even,c.ec)+rowrank(f,c.odd,c.oc);}
    if(r[a][b]!=4){ok=false;break;}
   }
   if(!ok)continue;
   ranks[z]++;
   bool pass=true;for(int port=0;port<3;port++)if(!axis_test(f,partitions[z],port)){pass=false;break;}
   if(pass){passes[z]++;if(passes[z]==1){cerr<<"first survivor "<<z<<" at chart "<<count<<" digits ";for(int x:d)cerr<<x;cerr<<"\n";}}
  }
 };
 for(int support=0;support<(1<<15);support++){
   int parent[6]={0,1,2,3,4,5}; bool tree[6][6]={};
   auto root=[&](int i){while(i!=parent[i])i=parent[i];return i;};
   vector<int> freeEdges;
   for(int j=0;j<15;j++){
     d[j]=0;if(!(support>>j&1))continue;
     int a=__builtin_ctz(unsigned(masks[j]));
     int b=__builtin_ctz(unsigned(masks[j]^(1<<a)));
     int u=root(a),v=root(b);
     if(u!=v){parent[u]=v;d[j]=1;tree[a][b]=tree[b][a]=true;}
     else freeEdges.push_back(j);
   }
   int side[6]={-1,-1,-1,-1,-1,-1},sparseClass[15]={};
   bool chosen[6]={};
   for(int a=0;a<6;a++)if(side[a]<0){
     side[a]=0;
     int q[6]={a}, n=1;
     for(int j=0;j<n;j++)for(int b=0;b<6;b++)if(tree[q[j]][b]&&side[b]<0){side[b]=1-side[q[j]];q[n++]=b;}
   }
   for(int j:freeEdges){int a=__builtin_ctz(unsigned(masks[j]));int b=__builtin_ctz(unsigned(masks[j]^(1<<a)));int r=root(a);
      if(side[a]==side[b]&&!chosen[r]){sparseClass[j]=1;chosen[r]=true;}}
   int nonsquare=2;
   for(;nonsquare<P;nonsquare++){bool square=false;for(int g=1;g<P;g++)if(mod(g*g)==nonsquare)square=true;if(!square)break;}
   function<void(unsigned)> visit=[&](unsigned at){
     if(at==freeEdges.size()){pass_chart();return;}
     const int edge=freeEdges[at];
     if(sparseClass[edge]){d[edge]=1;visit(at+1);d[edge]=nonsquare;visit(at+1);}
     else for(int x=1;x<P;x++){d[edge]=x;visit(at+1);}
   };
   visit(0);
 }
 cout<<"charts "<<count<<"\n";for(int z=0;z<4;z++)cout<<z<<" cut-rank-3 "<<ranks[z]<<" three-independent-axis-passes "<<passes[z]<<"\n";
}
