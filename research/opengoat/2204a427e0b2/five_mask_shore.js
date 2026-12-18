"use strict";
const edges=[];
for(let i=0;i<5;i++) for(let j=i+1;j<5;j++) edges.push([i,j]);
function parity(x){let p=0;while(x){p^=1;x&=x-1;}return p;}
function rank(cols,q){
 const basis=Array(4).fill(null);let n=0;
 for(const c of cols){
  const a=Array.from({length:4},(_,i)=>(c>>i)&1);
  for(let i=0;i<4;i++) if(a[i]){
   if(basis[i]){const k=a[i];for(let j=i;j<4;j++) a[j]=(a[j]-k*basis[i][j]+q*q)%q;}
   else {let inv=1;while(a[i]*inv%q!==1) inv++;basis[i]=a.map(x=>x*inv%q);n++;break;}
  }
 }
 return n;
}
const supports=[];
for(let g=0;g<1024;g++){
 const f=[1], force=[0], optional=[];
 for(let m=1;m<32;m++){
  let i=0;while(!((m>>i)&1)) i++;
  const rem=m^(1<<i);let s=0;
  for(let j=i+1;j<5;j++) if(((rem>>j)&1)&&((g>>edges.findIndex(([a,b])=>a===i&&b===j))&1))
    s+=f[rem^(1<<j)];
  f[m]=s;if(s===1)force.push(m);if(s>1)optional.push(m);
 }
 supports.push([force,optional]);
}
const seen=new Set();let changed=0;
for(let w=0;w<1024;w++){
 const L=[],R=[];for(let i=0;i<10;i++) ((w>>i)&1?L:R).push(i);
 if(L.length!==5)continue;
 for(let c=0;c<5;c++){
  const shifts=L.filter((_,i)=>i!==c).map(v=>R.reduce((m,r,j)=>m|(((r<v)!==(r<L[c]))?1<<j:0),0));
  const map=Array.from({length:32},(_,m)=>shifts.reduce((z,s,k)=>z|(parity(s&m)<<k),0));
  for(const [force,optional] of supports){
   const initial=force.reduce((z,m)=>z|(1<<map[m]),0);
   const extras=new Set(optional.map(m=>map[m]).filter(x=>!((initial>>x)&1)));
   const cases=[initial];for(const x of extras) cases.push(...cases.map(m=>m|(1<<x)));
   for(const mask of cases) if(!seen.has(mask)){
    seen.add(mask);
    const cols=Array.from({length:16},(_,i)=>i).filter(i=>(mask>>i)&1);
    if(rank(cols,3)!==rank(cols,5)) changed++;
   }
  }
 }
}
console.log(JSON.stringify({distinct:seen.size,changed}));
if(seen.size!==6587||changed!==0) throw new Error("Unexpected census");
