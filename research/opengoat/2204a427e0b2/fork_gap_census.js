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
let changed=0,comparisons=0;
// The center is position zero; u is the degree-two vertex and v the tip.
for(let u=1;u<5;u++)for(let v=1;v<5;v++)if(u!==v){
 const [a,b]=[1,2,3,4].filter(i=>i!==u&&i!==v);
 const aEdge=1|(1<<a), bEdge=1|(1<<b), tipEdge=(1<<u)|(1<<v);
 const rows=[1|(1<<u),aEdge,bEdge,tipEdge,tipEdge|aEdge,tipEdge|bEdge].map(m=>m>>1);
 for(const cols of choices) {
  comparisons++;
  if(rank(cols,rows,3)!==rank(cols,rows,5))changed++;
 }
}
console.log(JSON.stringify({sets:all.size,comparisons,changed}));
if(all.size!==24077||comparisons!==288924||changed!==0)throw Error("Unexpected census");
