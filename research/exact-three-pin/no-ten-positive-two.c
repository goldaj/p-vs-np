#include <stdio.h>
#include <stdint.h>
static int out[7]={6}, indeg[7]={0,1,1}, bits[128], trip[35], nt;
static long nodes,graphs,pruned_digons,checked_pairs,failed_capacity,final_digons;
static int passed=0;
static void check(void){
 graphs++;
 int need[128],nn=0,room[7];
 for(int i=0;i<7;i++) room[i]=4-indeg[i];
 for(int mask=3;mask<128;mask++){
  if(bits[mask]<2)continue;
  int ok=1;
  for(int i=0;i<7&&ok;i++) if (mask>>i&1)ok=(out[i]&mask)!=0;
  if(ok)need[nn++]=mask;
 }
 for(int a=0;a<nt;a++)for(int b=a+1;b<nt;b++){
  int A=trip[a],B=trip[b],I=A&B;
  if(bits[I]>1)continue;
  int left[7],available=0,ok=1;
  for(int i=0;i<7;i++){left[i]=room[i]-(A>>i&1)-(B>>i&1);if(left[i]<0){ok=0;break;}if(left[i]>0)available|=1<<i;}
  if(!ok||bits[available]<3){failed_capacity++;continue;}
  checked_pairs++;
  int ones=available,zeros=available,seen=0; 
  for(int j=0;j<nn;j++){
   int T=need[j];
   if((T&A)==A||(T&B)==B)continue;
   seen++;ones&=T;zeros&=127^T;
   if(!ones||!zeros||bits[ones|zeros]<3){ok=0;break;}
  }
  if(!ok)continue;
  for(int z=0;z<nt;z++){
   int E=trip[z];if((E&(ones|zeros))!=E)continue;
   int J=seen?(E&ones):(E&-E);
   if(J==0||J==E)continue;
   passed=1;printf("witness outlets: ");for(int i=0;i<7;i++)printf("%d ",out[i]);
   printf(" extras %d %d %d:%d\n",A,B,E,J);return;
  }
 }
}
static void go(int i,int acc,int central){
 if(passed)return;
 nodes++;
 if(i==7){final_digons+=acc;check();return;}
 for(int j=0;j<7;j++)for(int k=j+1;k<7;k++){
  if(j==i||k==i||indeg[j]>=4||indeg[k]>=4)continue;
  int rj=j<i&&(out[j]>>i&1), rk=k<i&&(out[k]>>i&1);
  int d=acc+rj+rk;
  if(d>2){pruned_digons++;continue;}
  int center=-1;
  if(d==1){center=acc?central:((1<<i)|(1<<(rj?j:k)));}
  if(d==2){
    center=acc==2?central:((rj&&rk)?(1<<i): (central&((1<<i)|(1<<(rj?j:k)))));
    if(!center){pruned_digons++;continue;}
  }
  out[i]=(1<<j)|(1<<k);indeg[j]++;indeg[k]++;
  go(i+1,d,center);
  indeg[j]--;indeg[k]--;if(passed)return;
 }
}
int main(void){
 for(int i=0;i<128;i++){bits[i]=__builtin_popcount(i);if(bits[i]==3)trip[nt++]=i;}
 go(1,0,0);
 printf("nodes=%ld graphs=%ld checked_pairs=%ld failed_capacity=%ld pruned_digons=%ld active_digons_sum=%ld verdict=%s\n",nodes,graphs,checked_pairs,failed_capacity,pruned_digons,final_digons,passed?"witness":"no-cover");
}