"use strict";
const edges=[];
for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)edges.push([i,j]);
function parity(x){let b=0;while(x){b^=1;x&=x-1;}return b;}
const supports=new Set();
for(let g=0;g<1024;g++){
 const f=[1],options=[];let must=1;
 for(let m=1;m<32;m++){
  let i=0;while(!((m>>i)&1))i++;
  const rem=m^(1<<i);let s=0;
  for(let j=i+1;j<5;j++)if(((rem>>j)&1)&&((g>>edges.findIndex(([a,b])=>a===i&&b===j))&1))
   s+=f[rem^(1<<j)];
  f[m]=s;
  if(s===1)must|=1<<(m>>1); if(s>1)options.push(m>>1);
 }
 const sets=[must];for(const x of options)sets.push(...sets.map(y=>y|(1<<x)));
 for(const m of sets)if(m.toString(2).replaceAll("0","").length===8)supports.add(m);
}
const perms=[];
function perm(a){if(a.length===5){perms.push(a);return;}for(let i=0;i<5;i++)if(!a.includes(i))perm([...a,i]);}
perm([]);
const suffix=[15,14,12,8,0], reps=new Set();
for(const m of supports){
 const chars=Array.from({length:16},(_,i)=>i).filter(i=>(m>>i)&1).map(l=>suffix.map(g=>parity(g&l)));
 let best=65536;
 for(const p of perms){
  let z=0;
  for(const w of chars){
   let x=0;for(let i=0;i<4;i++)x|=(w[p[i]]^w[p[i+1]])<<i;
   z|=1<<x;
  }
  best=Math.min(best,z);
 }
 reps.add(best);
}
console.log(JSON.stringify({supports:supports.size,reps:[...reps].sort((a,b)=>a-b)}));
