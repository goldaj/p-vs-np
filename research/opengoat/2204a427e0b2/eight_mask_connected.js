"use strict";
const stats={};
for(let n=6;n<=8;n++){
 const edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j,1<<i|1<<j]);
 for(let m=n-1;m<=7;m++){
  const z={admissible:0,stars:0,bad:0};
  function run(g){
   const p=Array.from({length:n},(_,i)=>i),F=x=>p[x]===x?x:F(p[x]);
   let common=(1<<n)-1;
   for(const [i,j,b] of g){p[F(i)]=F(j);common&=b;}
   if(new Set(p.map((_,i)=>F(i))).size!==1)return;
   const h=new Uint8Array(1<<n);
   for(let i=0;i<g.length;i++)for(let j=0;j<i;j++)if(!(g[i][2]&g[j][2]))h[g[i][2]|g[j][2]]++;
   let forced=0;for(const k of h)if(k===1)forced++;
   if(1+m+forced<=8){z.admissible++;if(common)z.stars++;else z.bad++;}
  }
  function rec(a,i,k){if(!k){run(a);return;}for(let j=i;j<=edges.length-k;j++){a.push(edges[j]);rec(a,j+1,k-1);a.pop();}}
  rec([],0,m);stats[n+"/"+m]=z;
 }
}
console.log(JSON.stringify(stats));
if(Object.values(stats).some(x=>x.bad))throw Error("unexpected connected nonstar");
