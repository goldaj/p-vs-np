#include <stdio.h>
#include <stdint.h>
#include <string.h>
static int eliminated[9], in[8], out[8], done;
static long nodes,pruned,full;
static int add_arc(unsigned char reach[9][8],int i,int j){
 for(int s=0;s<9;s++){
  if(eliminated[s]&((1<<i)|(1<<j)))continue;
  if(reach[s][j]&(1<<i))return 0;
  unsigned after=reach[s][j]|(1<<j);
  for(int h=0;h<8;h++)if(h==i||(reach[s][h]&(1<<i)))reach[s][h]|=after;
 }
 return 1;
}
static void search(int i,unsigned char reach[9][8]){
 if(done)return;
 nodes++;
 if(i==8){
  full++;done=1;for(int u=0;u<8;u++)printf("%d ",out[u]);puts("");return;
 }
 for(int j=0;j<8;j++)for(int k=j+1;k<8;k++){
  if(i==j||i==k||in[j]>=(j<6?3:4)||in[k]>=(k<6?3:4))continue;
  unsigned char copy[9][8];memcpy(copy,reach,sizeof(copy));
  if(!add_arc(copy,i,j)||!add_arc(copy,i,k)){pruned++;continue;}
  in[j]++;in[k]++;out[i]=(1<<j)|(1<<k);
  search(i+1,copy);in[j]--;in[k]--;if(done)return;
 }
}
int main(void){
 int n=0;
 for(int a=0;a<3;a++)for(int b=3;b<6;b++)eliminated[n++]=(1<<a)|(1<<b);
 unsigned char reach[9][8]={{0}};search(0,reach);
 printf("nodes=%ld cycle_pruned=%ld full=%ld verdict=%s\n",nodes,pruned,full,done?"witness":"no-cover");
}