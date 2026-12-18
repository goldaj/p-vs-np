"use strict";
const pc=x=>{let r=0;for(;x;x&=x-1)r++;return r;};
for(let n=2;n<=4;n++){
 const c=[];
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j)c.push([i,j,false]);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)c.push([i,j,true]);
 const masks=[];
 for(let s=1;s<(1<<n);s++){
  let mask=0;
  for(let i=0;i<c.length;i++){
   const [u,v,neg]=c[i];
   if((s>>u&1)&&Boolean(s>>v&1)===neg)mask|=1<<i;
  }
  masks.push(mask);
 }
 const min=Array(n).fill(Infinity);
 for(let m=0;m<1<<c.length;m++){
  const d=Math.min(...masks.map(s=>pc(s&m)));
  for(let k=1;k<=d;k++)min[k]=Math.min(min[k],pc(m));
 }
 if(min.slice(1).some((j,i)=>j!==(i+1)*(n+1)))throw Error("wrong minimum");
 console.log(JSON.stringify({n,formulas:1<<c.length,min:min.slice(1)}));
}