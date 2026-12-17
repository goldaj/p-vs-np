// Run with Node.js. The finite-field elimination is independent of the basis proof.
let seed=2941;
const random=(modulus)=>{seed=(Math.imul(seed,1664525)+1013904223)|0;return(seed>>>0)%modulus;};
function rank(matrix,p){
 const a=matrix.map(r=>r.slice()); let i=0;
 for(let j=0;j<a[0].length&&i<a.length;j++){
  let pivot=i; while(pivot<a.length&&!a[pivot][j])pivot++;
  if(pivot===a.length)continue;
  [a[i],a[pivot]]=[a[pivot],a[i]];
  for(let k=i+1;k<a.length;k++){
   const u=a[k][j],v=a[i][j];
   for(let z=j;z<a[k].length;z++)a[k][z]=(a[k][z]*v-u*a[i][z]+p*p)%p;
  }
  i++;
 }
 return i;
}
let cases=0;
for(const p of [2,3,5])for(let a=1;a<=3;a++)for(let b=1;b<=3;b++)
for(let c=1;c<=3;c++)for(let d=1;d<=3;d++)for(let t=0;t<10;t++){
 const f=Array.from({length:a},()=>Array.from({length:d},()=>random(p)));
 const g=Array.from({length:b},()=>Array.from({length:c},()=>random(p)));
 // Original column ordering is (c,d), not the one already arranged as F tensor G.
 const m=Array.from({length:a*b},(_,i)=>Array.from({length:c*d},(_,j)=>
  f[Math.floor(i/b)][j%d]*g[i%b][Math.floor(j/d)]%p));
 if(rank(m,p)!==rank(f,p)*rank(g,p))throw Error("rank mismatch");
 cases++;
}
console.log(cases);
