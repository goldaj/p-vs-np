"use strict";
let stages=0, transitions=0, tails=0;
function choose(n,k){let x=1n;for(let i=1;i<=k;i++)x=x*BigInt(n+1-i)/BigInt(i);return x;}
for(let n=0;n<=9;n++)for(let j=0;j<n;j++){
 const counts=new Map();
 for(let w=0;w<3**n;w++){
  let a=[],x=w,k=0;for(let i=0;i<n;i++){a.push(x%3);k+=x%3===2;x=Math.floor(x/3);}
  if(k!==j+1)continue;
  for(let i=0;i<n;i++)if(a[i]===2)for(let b=0;b<=1;b++){
   const v=w-(2-b)*3**i;counts.set(v,(counts.get(v)??0)+1);transitions++;
  }
 }
 if(BigInt(counts.size)!==choose(n,j)*2n**BigInt(n-j)||new Set(counts.values()).size!==1||counts.values().next().value!==n-j)throw Error([n,j]);
 stages++;
}
for(let n=1;n<=60;n++)for(let b=1;b<=12;b++)for(let a=0;a<=b;a++){
 const j=Math.floor(n*a/b);let v=0n;
 for(let l=j;l<=n;l++)v+=choose(n,l)*BigInt(a)**BigInt(l)*BigInt(b-a)**BigInt(n-l);
 if(2n*v<BigInt(b)**BigInt(n))throw Error([n,a,b,j]);tails++;
}
console.log(JSON.stringify({stages,transitions,tails}));
