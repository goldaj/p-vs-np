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
for(let reps of [[959,1407,1775,1911,1915,1975,2007,2023,2027,2999,3051,4543,4959,5039,5053,6055,6069,9119,9149,9903,9911,9965,9973],[1023,1535,1791,1919,2039,2043,2045,2815,3007,3067,4083,4085,4991,5055,5087,5103,5117,6071,6077,6107,6119,9151,9967,9975,11197,13263,13277,23215,23223,23477,24245]]){
 let num=0,badrows=new Map(),sample=[];
 for(let m of reps){
  const rows=Array.from({length:15},(_,i)=>i+1).filter(i=>(m>>i)&1);
  for(const cols of choices) {num++;let a=rank(cols,rows,3),b=rank(cols,rows,5);
   if(a!==b){badrows.set(m,(badrows.get(m)??0)+1);if(sample.length<4)sample.push({rows,cols,a,b,m});}}
 }
 console.log(JSON.stringify({sets:all.size,reps:reps.length,comparisons:num,sample,badrows:[...badrows]}));
 if(all.size!==24077||num!==reps.length*24077||badrows.size)throw Error('unexpected rank result');
}