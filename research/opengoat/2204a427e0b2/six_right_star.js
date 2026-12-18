"use strict";
const edges=[];
for(let i=0;i<6;i++) for(let j=i+1;j<6;j++) edges.push([i,j]);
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
for(let g=0;g<32768;g++){
 const f=[1], force=[0], optional=[];
 for(let m=1;m<64;m++){
  let i=0;while(!((m>>i)&1)) i++;
  const rem=m^(1<<i);let s=0;
  for(let j=i+1;j<6;j++) if(((rem>>j)&1)&&((g>>edges.findIndex(([a,b])=>a===i&&b===j))&1))
    s+=f[rem^(1<<j)];
  f[m]=s;if(s===1)force.push(m);if(s>1)optional.push(m);
 }
 supports.push([force,optional]);
}
const seen=new Set(), pairSeen=new Set();let changed=0,reps=0;
for(let w=0;w<2048;w++){
 const L=[],R=[];for(let i=0;i<11;i++) ((w>>i)&1?L:R).push(i);
 if(L.length!==5 || L[0]!==0)continue; const rev=L.reduce((a,i)=>a|(1<<((11-i)%11)),0); if(rev<w)continue; reps++;
 for(let c=0;c<1;c++){
  const shifts=L.filter((_,i)=>i!==c).map(v=>R.reduce((m,r,j)=>m|(((r<v)!==(r<L[c]))?1<<j:0),0));
  const map=Array.from({length:64},(_,m)=>shifts.reduce((z,s,k)=>z|(parity(s&m)<<k),0));
  for(const [force,optional] of supports){
   const initial=force.reduce((z,m)=>z|(1<<map[m]),0);
   const extras=new Set(optional.map(m=>map[m]).filter(x=>!((initial>>x)&1)));
   const opt=[...extras].reduce((z,x)=>z|(1<<x),0);const key=initial*65536+opt;if(pairSeen.has(key))continue;pairSeen.add(key);const cases=[initial];for(const x of extras) cases.push(...cases.map(m=>m|(1<<x)));
   for(const mask of cases) if(!seen.has(mask)){
    seen.add(mask);
    const cols=Array.from({length:16},(_,i)=>i).filter(i=>(mask>>i)&1);
    if(rank(cols,3)!==rank(cols,5)) changed++;
   }
  }
 }
}
console.log(JSON.stringify({distinct:seen.size,changed,reps,pairs:pairSeen.size}));
if(seen.size!==7084 || changed!==0 || reps!==110 || pairSeen.size!==5545) throw Error("Unexpected census");

