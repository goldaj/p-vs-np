// Node.js, no dependencies. Enumerate Sylvester Walsh minors up to size eight.
'use strict';
const bits=(x,n)=>Array.from({length:n},(_,i)=>i).filter(i=>(x>>i)&1);
const gens=[];
for(let i=0;i<4;i++){
 gens.push(Array.from({length:16},(_,x)=>x^(1<<i)));
 for(let j=0;j<4;j++)if(i!==j)
  gens.push(Array.from({length:16},(_,x)=>x^(((x>>j)&1)<<i)));
}
const seen=new Uint8Array(65536),
      reps=Array.from({length:9},()=>[]), col=Array.from({length:9},()=>[]);
for(let mask=0;mask<65536;mask++){
 const r=bits(mask,16),k=r.length;if(k>8)continue;
 col[k].push(r);
 if(seen[mask])continue;
 reps[k].push(r);seen[mask]=1;const queue=[mask];
 for(let i=0;i<queue.length;i++){
  const m=bits(queue[i],16);
  for(const g of gens){
   let b=0;for(const x of m)b|=1<<g[x];
   if(!seen[b]){seen[b]=1;queue.push(b)}
  }
 }
}
function det(A){
 const n=A.length;if(!n)return 1;
 let d=1,sign=1;
 for(let j=0;j<n-1;j++){
  const i=A.findIndex((r,k)=>k>=j&&r[j]!==0);if(i<0)return 0;
  if(i!==j){[A[i],A[j]]=[A[j],A[i]];sign=-sign}
  const p=A[j][j];
  for(let k=j+1;k<n;k++){
   for(let l=j+1;l<n;l++){
    const u=A[k][l]*p-A[k][j]*A[j][l];
    if(!Number.isSafeInteger(u)||u%d)throw Error('nonexact Bareiss step');
    A[k][l]=u/d;
   }
   A[k][j]=0;
  }
  d=p;
 }
 return sign*A[n-1][n-1];
}
const M=Array.from({length:16},(_,x)=>Array.from({length:16},(_,y)=>bits(x&y,4).length%2?-1:1));
const spectrum=[];
for(let k=0;k<=8;k++){
 const values=new Set;
 for(const r of reps[k])for(const c of col[k])values.add(Math.abs(det(r.map(x=>c.map(y=>M[x][y])))));
 spectrum.push({k,rowOrbits:reps[k].length,colSubsets:col[k].length,det:[...values].sort((a,b)=>a-b)});
}
console.log(JSON.stringify(spectrum,null,2));
