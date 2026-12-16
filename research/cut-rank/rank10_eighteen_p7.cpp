#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <vector>
using namespace std;
int pp[1<<18],cs[1024],bas[10],d[10],C[18];
int len,h,best,qmax; long long graphs,steps;
void eval(){
 ++graphs;
 for(int i=0;i<10;i++){bas[i]=0;for(int j=0;j<18;j++)bas[i]|=((C[j]>>i)&1)<<j;}
 int total=0,q=0;for(int i=0;i<10;i++)total+=pp[bas[i]];
 for(int s=1;s<1024;s++){int low=s&-s;int v=cs[s]=cs[s^low]^bas[__builtin_ctz(low)];
 if(pp[s]<=1||pp[v]<2||pp[v]>3)continue;
 int u=v&-v,w=(v^u)&-(v^u),z=v^u^w; int a=C[__builtin_ctz(u)], b=C[__builtin_ctz(w)], c=z?C[__builtin_ctz(z)]:0;
 if((a&b)||(a&c)||(b&c))continue; total+=pp[v];q++;
 }best=max(best,total);qmax=max(qmax,q);
}
void dfs();
void choose(const int *N,int n,int j,int k,int v){
 if(!k){dfs();return;}
 for(;j<=n-k;j++){int u=N[j];--d[u];C[len++]=(1<<u)|(1<<v);choose(N,n,j+1,k-1,v);--len;++d[u];}
}
void dfs(){
 ++steps;
 int v=max_element(d,d+10)-d,n=d[v];
 if(!n){if(len!=18)abort();eval();return;}
 int N[10],k=0;d[v]=0;
 for(int i=0;i<10;i++)if(d[i]&& !((h>>i&1)&&(h>>v&1)))N[k++]=i;
 choose(N,k,0,n,v);d[v]=n;
}
int main(){
 for(int i=1;i<(1<<18);i++)pp[i]=pp[i>>1]+(i&1);
 const int H[]={0,0,7,11,25,56},def[]={0,3,-1,-1,-1,-1};
 for(int k=0;k<6;k++){
  h=H[k];len=0;best=0;qmax=0;graphs=steps=0;
  for(int j=3;j<10;j++)C[len++]=1<<j;if(h)C[len++]=h;
  for(int j=0;j<10;j++)d[j]=(j<3?3:2)-(j==def[k])-((h>>j)&1);
  dfs();cout<<k<<" "<<graphs<<" "<<steps<<" "<<best<<" "<<qmax<<endl;
 }
}

