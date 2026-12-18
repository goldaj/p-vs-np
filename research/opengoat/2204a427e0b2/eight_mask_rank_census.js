"use strict";
const pairs=[];
for(let i=0;i<5;i++) for(let j=i+1;j<5;j++) pairs.push([i,j]);
function parity(x){let b=0;while(x){b^=1;x&=x-1;}return b;}
function rank(cols,rows,q){
 const basis=Array(rows.length).fill(null);let n=0;
 for(const x of cols){
  const a=rows.map(i=>parity(i&x));
  for(let i=0;i<a.length;i++) if(a[i]){
   if(basis[i]){const k=a[i];for(let j=i;j<a.length;j++)a[j]=(a[j]-k*basis[i][j]+q*q)%q;}
   else {let inv=1;while(a[i]*inv%q!==1)inv++;basis[i]=a.map(v=>v*inv%q);n++;break;}
  }
 }
 return n;
}
const edges=pairs.map(([i,j])=>((1<<(j-i))-1)<<i), all=new Set();
for(let g=0;g<1024;g++){
 let required=1;const span=new Set([0]);
 for(let i=0;i<10;i++) if((g>>i)&1){
  const x=edges[i];required|=1<<x;for(const y of [...span])span.add(x^y);
 }
 const subsets=[required];
 for(const x of span) if(!((required>>x)&1)) subsets.push(...subsets.map(m=>m|(1<<x)));
 for(const m of subsets) all.add(m);
}
const choices=[...all].map(m=>Array.from({length:16},(_,i)=>i).filter(i=>(m>>i)&1));
let bad=[],badrows=new Map(),num=0;
for(let m of [255,831,879,893,927,957,1375,1403,1515,1525,1599,1751,1767,1959,2735,2997,4527,5037,6053,9117,9901,9909,23205]){
 const rows=Array.from({length:15},(_,i)=>i+1).filter(i=>(m>>i)&1);
 for(const cols of choices) {num++;let a=rank(cols,rows,3),b=rank(cols,rows,5);
 if(a!==b){badrows.set(m,(badrows.get(m)??0)+1);if(bad.length<8)bad.push({rows,cols,a,b,m});}}
}

console.log(JSON.stringify({fiveWireSupports:all.size,reps:23,comparisons:num,changed:badrows.size}));
if(all.size!==24077||num!==553771||badrows.size)throw Error("unexpected five-wire census");
const gapPairs=[];
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)gapPairs.push([i,j]);
const disjointRows=[1,2,4,8,9,10,12], union=new Set();
let diff=0;
for(let u=1;u<6;u++)for(let v=u+1;v<6;v++){
 const leaves=[1,2,3,4,5].filter(x=>x!==u&&x!==v);
 const basis=[...leaves.map(x=>1<<(x-1)),(1<<(u-1))|(1<<(v-1))];
 const labels=gapPairs.map(([i,j])=>{
  const interval=((1<<(j-i))-1)<<i;
  return basis.reduce((m,l,k)=>m|(parity(l&interval)<<k),0);
 });
 const mandatory=new Set();
 // Every graph on the six gaps projects to some set of mandatory labels.
 for(let g=0;g<32768;g++){
  let m=1;for(let i=0;i<15;i++)if((g>>i)&1)m|=1<<labels[i];
  mandatory.add(m);
 }
 for(const m of mandatory){
  const span=new Set([0]);
  for(let x=1;x<16;x++)if((m>>x)&1)for(const y of [...span])span.add(x^y);
  const variants=[m];
  for(const x of span)if(!((m>>x)&1))variants.push(...variants.map(y=>y|(1<<x)));
  for(const v of variants)if(!union.has(v)){
   union.add(v);
   const cols=Array.from({length:16},(_,i)=>i).filter(i=>(v>>i)&1);
   if(rank(cols,disjointRows,3)!==rank(cols,disjointRows,5))diff++;
  }
 }
}
console.log(JSON.stringify({disjointProjected:union.size,changed:diff}));
if(union.size!==30726||diff)throw Error("unexpected disconnected census");
