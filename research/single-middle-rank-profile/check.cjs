// Exact rank over the rationals by fraction-free row elimination.
function rank(a){
 a=a.map(r=>r.map(BigInt));
 let p=0;
 for(let j=0;j<a[0].length&&p<a.length;j++){
  const i=a.findIndex((r,k)=>k>=p&&r[j]!==0n);
  if(i<0)continue;
  [a[i],a[p]]=[a[p],a[i]];
  for(let k=p+1;k<a.length;k++){
   let c=a[k][j]; if(!c)continue;
   for(let h=j+1;h<a[k].length;h++)a[k][h]=a[p][j]*a[k][h]-c*a[p][h];
   a[k][j]=0n;
  }
  p++;
 }
 return p;
}
function trial(blocks){
 let q=blocks.reduce((a,b)=>a+b[1],0),M=Array.from({length:q},()=>Array(q).fill(0));
 let o=0;
 for(let [lambda,n] of blocks){
  for(let i=0;i<n;i++){M[o+i][o+i]=lambda;if(i+1<n)M[o+i][o+i+1]=1;}
  o+=n;
 }
 const I=Array.from({length:q*q},(_,i)=>Array.from({length:q*q},(_,j)=>Number(i===j)));
 for(let i=0;i<q;i++)for(let j=0;j<q;j++)for(let k=0;k<q;k++)I[j*q+k][i*q+j]-=M[k][i];
 const d=blocks.reduce((v,[l,n],i)=>v+(l===1?Math.ceil(n/2):l===-1?Math.floor(n/2):0)+blocks.slice(i+1).reduce((c,[k,m])=>c+(l*k===1?Math.min(m,n):0),0),0);
 if(q*q-rank(I)!==d)throw Error(JSON.stringify({blocks,d}));
}
let checked=0;
function gen(s,k,max=6){
 if(s.length){trial(s);checked++;}
 for(let n=1;n<=Math.min(max,k);n++)for(let x of [-2,-1,0,1,2])gen([...s,[x,n]],k-n,n);
}
gen([],5);
console.log(JSON.stringify({checked}));
