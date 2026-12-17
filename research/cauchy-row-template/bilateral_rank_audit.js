"use strict";
function enumerate(m,n,check){
 const total=m*n;
 for(let mask=0;mask<2**total;mask++){
  const par=Array.from({length:m+n},(_,i)=>i),degree=new Array(m).fill(0);
  let rows=0,edges=0;
  function root(i){while(par[i]!==i)i=par[i];return i;}
  for(let i=0;i<m;i++)for(let j=0;j<n;j++)if(mask&(1<<(i*n+j))){
   degree[i]++;edges++;
   const a=root(i),b=root(m+j);
   if(a!==b){rows++;par[a]=b;}
  }
  check(rows,edges,degree);
 }
}
let frontier=0, threshold=0;
for(let m=1;m<=4;m++)for(let n=1;n<=4;n++){
 const e=m*n,d=m+n-1;
 const ranks=new Array(5).fill(e);
 enumerate(m,n,(rank,used,degree)=>{
  for(let f=0;f<=4;f++){
   ranks[f]=Math.min(ranks[f],e-used+f*rank);
   frontier++;
  }
  if(m>=2&&n>=2)for(let u=0;u<=n;u++){
   const limit=Math.ceil(m*Math.max(0,n-u)/d);
   const demand=degree.reduce((a,b)=>a+Math.max(0,b-u),0);
   if(demand>limit*rank)throw Error("rank inequality");
   if(used===e&&limit>0&&demand<=(limit-1)*rank)throw Error("nonminimal threshold");
   threshold++;
  }
 });
 for(let f=0;f<=4;f++) if(ranks[f]!==Math.min(e,f*d))throw Error("union rank");
}
console.log(JSON.stringify({frontier,threshold}));
