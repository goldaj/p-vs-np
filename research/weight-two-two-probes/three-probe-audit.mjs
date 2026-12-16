import assert from 'node:assert/strict';
function count(z,k,s){
 const mask=(1<<k)-1,n=z.length;
 let r=+(s===0)+ +(s===mask);
 for(let i=0;i<n;i++){
  if(i===s)r+=z[i];
  if((mask^i)===s)r+=z[i];
  for(let j=i;j<n;j++){
   const v=i===j?z[i]*(z[i]-1)/2:z[i]*z[j];
   if((i&j)===s)r+=v;
   if((i|j)===s)r+=v;
  }
 }
 return r;
}
function solve(n,d){
 function dfs(z,k,s,remain){
  const cur=count(z,k,s);
  if(cur<=1||remain===0)return cur;
  let best=cur;const len=z.length,nz=z.concat(z);
  function split(i,pop){
   if(Math.ceil(cur/(2**remain))>=best)return;
   if(i===len){
     if(pop===2)return;
     // A constant-answer probe conveys no information.
     const u=count(nz,k+1,s);
     if(u===0||u===cur)return;
     const a=dfs(nz,k+1,s,remain-1);
     if(a>=best)return;
     const b=dfs(nz,k+1,s+len,remain-1);
     best=Math.min(best,Math.max(a,b));return;
   }
   for(let p=0;p<=z[i];p++){
    nz[i]=z[i]-p;nz[i+len]=p;
    split(i+1,pop+p);
   }
  }
  split(0,0);return best;
 }
 return dfs([n],0,0,d);
}
const expected=[6,6,9,10,13,14,19,20,25,27,33,35,41,43,51,53,61,64,73,76,85,88,99,102];
const maxN=Number(process.argv[2]??14);
for(let n=5;n<=maxN;n++){
 const v=solve(n,3);
 if(n<=28)assert.equal(v,expected[n-5]);
 console.log(n,v);
}
