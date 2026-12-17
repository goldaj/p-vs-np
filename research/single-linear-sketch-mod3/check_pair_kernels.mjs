let counts=0;
for(let n=1;n<=6;n++){
 const E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push([i,j]);
 const best=Array(n+1).fill(Infinity);
 for(let m=0;m<(1<<E.length);m++){
  let a=0,e=0;
  for(let i=0;i<E.length;i++)e+=(m>>i)&1;
  for(let s=1;s<(1<<n);s++){
   const k=s.toString(2).replaceAll("0","").length;if(k<=a)continue;
   if(E.every(([i,j],z)=>!(m&(1<<z))||!(s&(1<<i))||!(s&(1<<j))))a=k;
  }
  for(let r=a;r<=n;r++)best[r]=Math.min(best[r],e);counts++;
 }
 for(let r=1;r<=n;r++){
  const q=Math.floor(n/r),b=n%r,C=x=>x*(x-1)/2;
  if(best[r]!== (r-b)*C(q)+b*C(q+1))throw Error([n,r]);
 }
}
if(counts!==33867)throw Error(counts);
console.log(counts);
