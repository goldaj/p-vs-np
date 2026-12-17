import assert from "node:assert/strict";
const cases=[
 [7,[[1,14],[23,0],[9,18]],100,35],
 [11,[[1,14],[39,0],[9,1028]],3600,132],
 [13,[[1,14],[39,0],[65,130]],12100,299],
];
const pop=x=>x.toString(2).replaceAll("0","").length;
for(const [n,seeds,expected,expectedMiss] of cases){
 const N=1<<n,M=N-1,FULL=(1n<<BigInt(N))-2n;
 const rot=x=>((x<<1)&M)|(x>>(n-1));
 function orbit(r,z){const a=[];for(let i=0;i<n;i++,r=rot(r),z=rot(z))a.push([r,z]);return a;}
 function cover(a){
  const b=new Uint8Array(N/8);
  for(const [r,z] of a){const f=M^(r|z);for(let t=f;;t=(t-1)&f){const a=t|r;b[a>>3]|=1<<(a&7);if(t===0)break;}}
  return BigInt("0x"+Array.from(b).reverse().map(x=>x.toString(16).padStart(2,"0")).join(""));
 }
 const A=[], B=[];
 for(let m=1;m<N;m++)if(pop(m)===4){
  if(m&1)A.push(cover(orbit(1,m^1)));
  const o=orbit(m,0);if(m===Math.min(...o.map(([r])=>r))) B.push(cover(o));
 }
 let tested=0,best=Infinity;
 for(const a of A)for(const b of B){tested++;best=Math.min(best,(FULL&~(a|b)).toString(2).replaceAll("0","").length);}
 assert.equal(tested,expected);assert.equal(best,expectedMiss);
 const cubes=seeds.flatMap(([r,z])=>orbit(r,z));
 assert.equal(new Set(cubes.map(p=>p.join(":"))).size,3*n);
 assert(cubes.every(([r,z])=>r>0&&(r&z)===0&&pop(r|z)===4));
 const uncovered=[];
 for(let a=0;a<N;a++)if(!cubes.some(([r,z])=>(a&r)===r&&(a&z)===0))uncovered.push(a);
 assert.deepEqual(uncovered,[0]);
 const d=Array.from({length:n},(_,i)=>cubes.filter(([r,z])=>(r|z)&(1<<i)).length);
 assert.deepEqual(d,Array(n).fill(12));
 console.log({n,tested,best,clauses:cubes.length,uncovered,degree:d});
}
